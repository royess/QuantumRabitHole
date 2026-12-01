module

public import Crypto.Lang.Lib.BitArray
public import Crypto.Lang.Program.Poly

/-! # Bounded-width binary arithmetic in the word RAM language

Each digit uses the low bit of a word. The loop length comes from the vector
shape, so the input integer may contain more than 64 bits. -/

namespace Crypto.Complexity.Factoring.WordArithmetic
open Crypto.Lang

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {n : ℕ}

/-- Add the low bits of y to x with carry. Setting inv to one complements
the addend; starting with carry one then performs binary subtraction. -/
@[expose] public proc addCarry {n : ℕ} (size n) (in y : vec n) (in inv : word)
    (var x : vec n) (var carry : word) :=
  for a in x, b in y do
    let s := ((a &&& 1) + ((b &&& 1) ^^^ inv)) + carry
    a := s &&& 1
    carry := s >>> 1

public theorem poly_addCarry {sig : ℕ → QSig Ω Ξ} {width : ℕ → ℕ} (bound : PolyBd width) :
    Stmt.Poly fun i => addCarry (Θ := sig i) (n := width i) := by poly_stmt

public theorem value_cons {n : ℕ} (x : Fin (n+1) → Word) :
    natOfBits x = ((x 0).getLsbD 0).toNat + 2*natOfBits (fun i => x i.succ) := by
  unfold natOfBits
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp [pow_succ, Nat.mul_assoc, Nat.mul_comm]

public theorem value_bit (x : Fin n → Word) (i : Fin n) :
    (natOfBits x).testBit i = (x i).getLsbD 0 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [value_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · cases h : (x 0).getLsbD 0 <;> simp [Nat.testBit_eq_decide_div_mod_eq]
    · rw [Fin.val_succ, Nat.testBit_succ]
      have h : (((x 0).getLsbD 0).toNat + 2 * natOfBits (fun i => x i.succ))/2 =
          natOfBits (fun i => x i.succ) := by have := Bool.toNat_le ((x 0).getLsbD 0); omega
      rw [h]
      exact ih (fun i => x i.succ) j

public theorem value_of_bits (x : ℕ) (fits : x < 2^n) :
    natOfBits (fun i : Fin n => bitW (x.testBit i)) = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j<n
  · let i : Fin n := ⟨j,h⟩
    rw [show j=i.val from rfl,value_bit]
    cases x.testBit i <;> decide
  · have hi : 2^n ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((natOfBits_lt _).trans_le hi),Nat.testBit_lt_two_pow (fits.trans_le hi)]

private def prefixValue {n : ℕ} (y : Fin n → Word) (inv : Bool) (k : ℕ) :=
  ∑ i ∈ Finset.range k, if h : i < n then 2^i * ((y ⟨i,h⟩).getLsbD 0 ^^ inv).toNat else 0

private theorem total_prefixValue (y : Fin n → Word) (k : Bool) :
    prefixValue y k n = ∑ i : Fin n, 2^i.val * ((y i).getLsbD 0 ^^ k).toNat := by
  rw [prefixValue, ← Fin.sum_univ_eq_sum_range]
  simp

private def sumWord (x y : Word) (comp c : Bool) : Word :=
  ((x &&& 1) + ((y &&& 1) ^^^ bitW comp)) + bitW c

private theorem sumWord_spec (x y : Word) (comp c : Bool) :
    ∃ b d, sumWord x y comp c &&& 1 = bitW b ∧ sumWord x y comp c >>> 1 = bitW d ∧
      b.toNat + 2*d.toNat = (x.getLsbD 0).toNat + (y.getLsbD 0 ^^ comp).toNat + c.toNat := by
  have mask (v : Word) : v &&& 1 = bitW (v.getLsbD 0) := by simpa using shiftRight_and_one v 0
  unfold sumWord
  rw [mask x, mask y]
  cases x.getLsbD 0 <;> cases y.getLsbD 0 <;> cases comp <;> cases c <;> decide

private theorem digit_update (v : Fin n → Word) (i : Fin n) (b : Bool) :
    natOfBits (Function.update v i (bitW b)) + 2^i.val * ((v i).getLsbD 0).toNat =
      natOfBits v + 2^i.val*b.toNat := by
  have split (y : Fin n → Word) := Finset.add_sum_erase _ (fun j => 2^j.val*((y j).getLsbD 0).toNat)
    (Finset.mem_univ i)
  unfold natOfBits
  rw [← split, ← split v]
  have sum := Finset.sum_congr (s₁ := Finset.univ.erase i) rfl fun j hj =>
    congrArg (fun (x : Word) => 2^j.val*(x.getLsbD 0).toNat)
      (Function.update_of_ne (Finset.ne_of_mem_erase hj) (bitW b) v)
  rw [sum]
  cases b <;> simp <;> omega

/-- Exact addition, including the final overflow bit and all normalized
output digits. The theorem permits arbitrary words in the input vectors. -/
public theorem den_addCarry (x y : Fin n → Word) (comp cin : Bool) :
    ∃ z d, ⟦addCarry (Θ := Θ)⟧ { y, inv := bitW comp } { x, carry := bitW cin } =
      .done { x := z, carry := bitW d } ∧
      (∀ i, z i = bitW ((z i).getLsbD 0)) ∧
      natOfBits z + 2^n*d.toNat = natOfBits x +
        (∑ i : Fin n, 2^i.val * ((y i).getLsbD 0 ^^ comp).toNat) + cin.toNat := by
  run_proc [addCarry]
  let step := fun (s : (Fin n → Word) × Word × Unit) (i : Fin n) =>
    let v := ((s.1 i &&& 1) + ((y i &&& 1) ^^^ bitW comp)) + s.2.1
    (Function.update s.1 i (v &&& 1), v >>> 1, s.2.2)
  obtain ⟨d, ec, written, sum⟩ := foldl_inv (n := n) (s := (x, bitW cin, ())) (f := step)
    (fun k s => ∃ d, s.2.1 = bitW d ∧ (∀ i : Fin n, i.val < k → s.1 i = bitW ((s.1 i).getLsbD 0)) ∧
      natOfBits s.1 + 2^k*d.toNat = natOfBits x + prefixValue y comp k + cin.toNat)
    ⟨cin, rfl, fun _ h => by omega, by simp [prefixValue]⟩ (by
      intro i s inv
      obtain ⟨z,c,⟨⟩⟩ := s
      obtain ⟨d,rfl,previous,eq⟩ := inv
      obtain ⟨b,d',hb,hc,carry⟩ := sumWord_spec (z i) (y i) comp d
      refine ⟨d', hc, ?_, ?_⟩
      · intro j hj
        change Function.update z i (sumWord _ _ _ _ &&& 1) j = bitW ((Function.update z i (sumWord (z i) (y i) comp d &&& 1) j).getLsbD 0)
        rw [hb]
        by_cases e : j = i
        · subst j; cases b <;> simp
        · rw [Function.update_of_ne e]
          exact previous j (by have := Fin.val_ne_of_ne e; omega)
      · change natOfBits (Function.update z i (sumWord _ _ _ _ &&& 1)) + _ = _
        rw [hb, prefixValue, Finset.sum_range_succ, dite_eq_left i.isLt, pow_succ]
        have updated := digit_update z i b
        have value := congrArg (2^i.val * ·) carry
        unfold prefixValue at eq
        nlinarith only [eq, updated, value])
  refine ⟨_, d, congrArg _ (Prod.ext rfl (Prod.ext ec rfl)), fun i => written i i.isLt, ?_⟩
  rw [total_prefixValue] at sum
  exact sum

private theorem complement_sum (y : Fin n → Word) :
    (∑ i : Fin n, 2^i.val * ((y i).getLsbD 0 ^^ true).toNat) + natOfBits y + 1 = 2^n := by
  induction n with
  | zero => simp [natOfBits]
  | succ n ih =>
    have prev := ih (fun i => y i.castSucc)
    simp only [natOfBits, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, pow_succ] at *
    cases h : (y (Fin.last n)).getLsbD 0 <;> simp [-BitVec.getLsbD_eq_getElem] at prev ⊢ <;> omega

/-- Subtraction returns x-y modulo the register width, with carry one
exactly when there was no borrow. This also implements unsigned comparison. -/
public theorem den_subtract (x y : Fin n → Word) :
    ∃ z, ⟦addCarry (Θ := Θ)⟧ { y, inv := bitW true } { x, carry := bitW true } =
      .done { x := z, carry := bitW (decide (natOfBits y ≤ natOfBits x)) } ∧
      (∀ i, z i = bitW ((z i).getLsbD 0)) ∧
      natOfBits z = (natOfBits x + 2^n - natOfBits y) % 2^n := by
  obtain ⟨z, d, den, bits, sum⟩ := den_addCarry (Θ := Θ) x y true true
  have comp := complement_sum y
  have small := natOfBits_lt z
  have both : natOfBits z + 2^n*d.toNat + natOfBits y = natOfBits x + 2^n := by
    simp only [Bool.toNat_true] at sum
    omega
  have flag : d = decide (natOfBits y ≤ natOfBits x) := by
    cases d <;> simp at both ⊢ <;> omega
  refine ⟨z, flag ▸ den, bits, ?_⟩
  rw [show natOfBits x + 2^n - natOfBits y = natOfBits z + 2^n*d.toNat by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]

end Crypto.Complexity.Factoring.WordArithmetic
