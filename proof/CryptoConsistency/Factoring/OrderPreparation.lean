module

public import CryptoConsistency.Factoring.MeasureUncompute
public import CryptoConsistency.CircuitToMachine.Describer
import CryptoConsistency.Models.Circuits
import Batteries.Data.BitVec.Lemmas

/-! # Uniform native preparation of Shor's modular-power fibers -/

namespace Crypto.Complexity.Factoring.OrderPreparation
open Crypto.Lang Crypto.Comp Matrix Quantum CircuitToMachine
open MeasureUncompute PowerProgram

/-- Compute the circuit description on the RAM, measure its modular-power
output, and undo the circuit on the same quantum register. -/
@[expose] public proc prepare {n B w : ℕ} (describe : Filling n B) (room : w ≤ B+3)
    (size n B w) (var out : vec w) (wire q : vec (B+3)) using noOracle :=
  var d : vec B
  describe d
  evaluate room d out q

/-- An encoded basis input on the working register, padded with zeros. -/
@[expose] public def basis {B w : ℕ} (d a e : BitVec w) : Basis [.bits (B+3)] :=
  (fun i => (encode d a e).getD i false,())

/-- Selecting a measured value keeps exactly the amplitudes on exponents
whose modular power equals that value. The scratch register is restored. -/
public theorem exists_sized_preparation : ∃ (cap : LenExpr) (_ : ∀ w, 4*w+1 ≤ cap.eval w),
  ∃ (S : ∀ w, Stmt noOracle [.nat (3*w),.nat (cap.eval w),.nat w] [.vec w] [.bits (cap.eval w+3)]),
    Stmt.Poly S ∧ ∀ w, 2 ≤ w → ∀ (F : noOracle.QOracle) (out : Fin w → Word),
    ∃ K : (Fin w → Bool) → Operator [.bits (cap.eval w+3)],
      ActsOn F _ (⟦S w⟧ ((),(),(),()) (out,())) K (fun y => (fun i => bitW (y i),())) ∧
      ∀ (d a : BitVec w), 1 < d.toNat → a.toNat < d.toNat →
      ∀ (v : BitVec w → ℂ) (y : Fin w → Bool),
      K y *ᵥ (∑ e : BitVec w, v e • (Pi.single (basis (B := cap.eval w) d a e) 1 : Basis [.bits (cap.eval w+3)] → ℂ)) =
        ∑ e : BitVec w, if toBV y = BitVec.ofNat w (a.toNat^e.toNat%d.toNat)
          then v e • (Pi.single (basis (B := cap.eval w) d a e) 1 : Basis [.bits (cap.eval w+3)] → ℂ) else 0 := by
  obtain ⟨C,hC,_,compute⟩ := exists_encoded
  obtain ⟨D⟩ := exists_describer hC
  let triple : LenExpr := .mul (.const 3) .var
  let cap : LenExpr := .add ((LenExpr.poly D.c).subst triple) (.add (.mul (.const 4) .var) (.const 1))
  have capacity (w) : cap.eval w = poly D.c (3*w)+(4*w+1) := by
    simp [cap,triple,LenExpr.eval]
  refine ⟨cap,fun w => by rw [capacity]; omega,?_⟩
  let B := cap.eval
  have h₃ : PolyBd (fun w => 3*w) := (PolyBd.const 3).mul PolyBd.var
  have hb : PolyBd B := cap.polyBd
  have room (w) : w ≤ B w+3 := by dsimp only [B]; rw [capacity]; omega
  refine ⟨fun w => prepare (D.stmt (3*w) (B w)) (room w),?_,?_⟩
  · have := D.polyTime h₃ hb
    have := poly_evaluate room hb PolyBd.var
    poly_stmt
  intro w hw F out
  obtain ⟨buf,rest,encoded,fill⟩ := D.den (n := 3*w) (B := B w) (by dsimp only [B]; rw [capacity]; omega)
  have fits := width_le_of_words encoded
  have wide := full_width hw (compute w)
  refine ⟨branch fits (room w),?_,?_⟩
  · run_proc [prepare,fill]
    exact (actsOn_evaluate (F := F) (room w) encoded out).map (fun a => (a.1,()))
  intro d a hd ha v y
  rw [Matrix.mulVec_sum]
  apply Finset.sum_congr rfl
  intro e _
  have input : (Basis.low (fits.trans (Nat.le_add_right (B w) 3))).get (basis d a e) =
      QCirc.inputWord (C (3*w)).width (encode d a e) := by
    apply congrArg BitVec.ofFnLE; rfl
  have selected := branch_basis fits (show w ≤ (C (3*w)).width by omega) _ _ input
    (BitVec.ofNat w (a.toNat^e.toNat%d.toNat)) (fun z => compute w d a e z hd ha) y
  rw [Matrix.mulVec_smul,selected]
  split <;> simp

public theorem exists_preparation : ∃ (B : ℕ → ℕ) (_ : PolyBd B)
    (S : ∀ w, Stmt noOracle [.nat (3*w),.nat (B w),.nat w] [.vec w] [.bits (B w+3)]),
    Stmt.Poly S ∧ ∀ w, 2 ≤ w → ∀ (F : noOracle.QOracle) (out : Fin w → Word),
    ∃ K : (Fin w → Bool) → Operator [.bits (B w+3)],
      ActsOn F _ (⟦S w⟧ ((),(),(),()) (out,())) K (fun y => (fun i => bitW (y i),())) ∧
      ∀ (d a : BitVec w), 1 < d.toNat → a.toNat < d.toNat →
      ∀ (v : BitVec w → ℂ) (y : Fin w → Bool),
      K y *ᵥ (∑ e : BitVec w, v e • Pi.single (basis d a e) 1) =
        ∑ e : BitVec w, if toBV y = BitVec.ofNat w (a.toNat^e.toNat%d.toNat)
          then v e • Pi.single (basis d a e) 1 else 0 := by
  obtain ⟨cap,_,S,poly,action⟩ := exists_sized_preparation
  exact ⟨cap.eval,cap.polyBd,S,poly,action⟩

end Crypto.Complexity.Factoring.OrderPreparation
