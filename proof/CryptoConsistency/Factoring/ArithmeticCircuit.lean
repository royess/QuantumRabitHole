module

public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Expr
public import CryptoConsistency.Factoring.ReversibleAIG

/-! # Coherent evaluation of bit-vector expressions on one packed register -/

namespace Crypto.Complexity.Factoring.ArithmeticCircuit

open Std.Sat Std.Tactic.BVDecide Formulas Matrix
variable {n w : ℕ}

private def graph (e : BVExpr w) :=
  (BVExpr.bitblast (AIG.empty : AIG BVBit) ⟨e, .empty⟩).result.val

private def refs (e : BVExpr w) : List (AIG.Ref (graph e).aig) :=
  List.ofFn fun i : Fin w => (graph e).vec.get i i.isLt

private def atom (n : ℕ) (b : BVBit) : Fin (n+1) :=
  ⟨min b.idx.val n, by omega⟩

public def circuit (n : ℕ) (e : BVExpr w) : QCirc :=
  ReversibleAIG.circuit (atom n) (graph e).aig (refs e)

public def outputStart (n : ℕ) (e : BVExpr w) : ℕ :=
  ReversibleAIG.slot (n+1) (graph e).aig.decls.size

public def assignment (x : BitVec n) : BVExpr.Assignment := .leaf ⟨x⟩

/-- The input bits occupy the lowest wires and the sentinel at index n is zero.
All expression variables refer to the same packed input register. -/
public theorem basis (e : BVExpr w) (x : BitVec n) :
    let V := x.getLsbD
    let C := circuit n e
    let dst := outputStart n e
    ∃ W : ℕ → Bool, Confined dst C.width V W ∧
      (∀ i : Fin w, W (dst+i) = (e.eval (assignment x)).getLsbD i) ∧
      QCirc.operator C.gates *ᵥ Pi.single (Controlled.word C.width V) 1 =
        Pi.single (Controlled.word C.width W) 1 := by
  have zero : ZeroFrom (n+1) x.getLsbD :=
    fun i hi => BitVec.getLsbD_of_ge x i (by omega)
  have ha : (fun b => x.getLsbD (atom n b)) = (assignment x).toAIGAssignment := by
    funext b
    change x.getLsbD (min b.idx.val n) = x.getLsbD b.idx.val
    by_cases h : b.idx.val ≤ n
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega), BitVec.getLsbD_of_ge x n le_rfl,
        BitVec.getLsbD_of_ge x _ (by omega)]
  obtain ⟨W, frame, bits, op⟩ := ReversibleAIG.circuit_basis (atom n) (graph e).aig
    (refs e) x.getLsbD zero
  refine ⟨W, frame, fun i => ?_, op⟩
  have hi : i.val < (refs e).length := by simp [refs]
  have bit := bits ⟨i.val, hi⟩
  rw [ha] at bit
  change W (_ + i.val) = _ at bit
  unfold outputStart
  rw [bit]
  change AIG.denote _ ⟨_, (refs e)[i.val]'hi⟩ = _
  simpa [refs, graph] using BVExpr.denote_bitblast (AIG.empty : AIG BVBit)
    ⟨e, .empty⟩ (assignment x) (BVExpr.Cache.Inv_empty _) i i.isLt

private def widen (e : BVExpr w) : BVExpr (w+w) :=
  .append (.const (0 : BitVec w)) e rfl

/-- Multiplication at double width prevents overflow before reduction. -/
public def mulMod (N : BitVec w) (a b : BVExpr w) : BVExpr w :=
  .extract 0 w (.bin (.bin (widen a) .mul (widen b)) .umod (widen (.const N)))

private theorem widen_nat (e : BVExpr w) (σ : BVExpr.Assignment) :
    ((widen e).eval σ).toNat = (e.eval σ).toNat := by
  simp [widen, BVExpr.eval, BitVec.toNat_append]

public theorem mulMod_nat (N : BitVec w) (hN : 0 < N.toNat) (a b : BVExpr w)
    (σ : BVExpr.Assignment) :
    ((mulMod N a b).eval σ).toNat = (a.eval σ).toNat * (b.eval σ).toNat % N.toNat := by
  have small : (a.eval σ).toNat * (b.eval σ).toNat < 2^(w+w) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (a.eval σ).isLt (b.eval σ).isLt
  have rem := (Nat.mod_lt ((a.eval σ).toNat * (b.eval σ).toNat) hN).trans N.isLt
  simp [mulMod, BVExpr.eval, BitVec.toNat_umod, BitVec.toNat_mul, widen_nat,
    Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt rem]

private def selected (n k : ℕ) (a : BitVec w) : BVExpr w :=
  let bit : BVExpr w := .extract 0 w (.extract k 1 (.var (w := n) 0))
  .bin (.const 1) .add (.bin bit .mul (.const (a - 1)))

private theorem selected_eval (x : BitVec n) (a : BitVec w) (k : ℕ) :
    (selected n k a).eval (assignment x) =
      if x.toNat / 2^k % 2 = 1 then a else 1 := by
  have v : BVExpr.eval (assignment x) (.var (w := n) 0) = x := by
    simp [BVExpr.eval, assignment, BVExpr.Assignment.get, Lean.RArray.get]
  let b := (x.extractLsb' k 1).extractLsb' 0 w
  have hb : b = BitVec.ofNat w (x.toNat / 2^k % 2) := by
    apply BitVec.eq_of_toNat_eq
    simp [b, Nat.shiftRight_eq_div_pow]
  simp only [selected, BVExpr.eval_bin, BVExpr.eval_const, BVBinOp.eval_add, BVBinOp.eval_mul]
  change 1 + (((BVExpr.eval (assignment x) (.var (w := n) 0)).extractLsb' k 1).extractLsb' 0 w) * (a-1) = _
  rw [v, show ((x.extractLsb' k 1).extractLsb' 0 w) = _ from hb]
  split <;> rename_i h
  · simp [h]
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  · simp [show x.toNat / 2^k % 2 = 0 by omega]

private def powers (n : ℕ) (N : BitVec w) : ℕ → ℕ → BitVec w → BVExpr w
  | 0, _, _ => .const 1
  | t+1, k, a =>
    let sq := BitVec.ofNat w (a.toNat ^ 2 % N.toNat)
    mulMod N (selected n k a) (powers n N t (k+1) sq)

private theorem powers_nat (N : BitVec w) (hN : 1 < N.toNat) (x : BitVec n)
    (t k : ℕ) (a : BitVec w) (len : t+k = n) :
    ((powers n N t k a).eval (assignment x)).toNat = a.toNat ^ (x.toNat / 2^k) % N.toNat := by
  have hw : 1 < 2^w := hN.trans N.isLt
  induction t generalizing k a with
  | zero =>
    have hk : k = n := by omega
    simp [powers, hk, Nat.div_eq_of_lt x.isLt, Nat.mod_eq_of_lt hN,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  | succ t ih =>
    let q := x.toNat / 2^k
    have hs : x.toNat / 2^(k+1) = q / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
    have small := (Nat.mod_lt (a.toNat ^ 2) (by omega : 0 < N.toNat)).trans N.isLt
    rw [powers, mulMod_nat N (by omega), ih _ _ (by omega), selected_eval, hs]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    rw [← Nat.pow_mod (a.toNat ^ 2) (q/2) N.toNat]
    change _ = a.toNat ^ q % N.toNat
    have decomp : q = q % 2 + 2 * (q/2) := by omega
    conv_rhs => rw [decomp, pow_add, pow_mul]
    rw [Nat.mul_mod_mod]
    by_cases h : q % 2 = 1
    · simp [show x.toNat / 2^k % 2 = 1 from h, h]
    · have h0 : q % 2 = 0 := by omega
      simp [show ¬ x.toNat / 2^k % 2 = 1 from h, h0, Nat.mod_eq_of_lt hw]

/-- Modular exponentiation with the exponent in the quantum input register. -/
public def modExp (n : ℕ) (N a : BitVec w) := powers n N n 0 a

public theorem modExp_nat (N a : BitVec w) (hN : 1 < N.toNat) (x : BitVec n) :
    ((modExp n N a).eval (assignment x)).toNat = a.toNat ^ x.toNat % N.toNat := by
  simpa [modExp] using powers_nat N hN x n 0 a (Nat.add_zero _)

/-- Exact basis action of the modular exponentiation circuit. The input
exponent survives and every ancillary wire outside the output returns to zero. -/
public theorem modExp_basis (N a : BitVec w) (hN : 1 < N.toNat) (x : BitVec n) :
    let e := modExp n N a
    let C := circuit n e
    let dst := outputStart n e
    ∃ W : ℕ → Bool, Confined dst C.width x.getLsbD W ∧
      (∀ i : Fin w, W (dst+i) = (a.toNat ^ x.toNat % N.toNat).testBit i) ∧
      QCirc.operator C.gates *ᵥ Pi.single (Controlled.word C.width x.getLsbD) 1 =
        Pi.single (Controlled.word C.width W) 1 := by
  obtain ⟨W, frame, bits, op⟩ := basis (modExp n N a) x
  refine ⟨W, frame, fun i => ?_, op⟩
  simpa only [BitVec.getLsbD, modExp_nat N a hN x] using bits i

end Crypto.Complexity.Factoring.ArithmeticCircuit
