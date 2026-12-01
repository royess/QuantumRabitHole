module

public import CryptoConsistency.Factoring.PowerProgram
public import CryptoConsistency.CircuitToMachine.Sampling
import CryptoConsistency.Models.Circuits
import Batteries.Data.BitVec.Lemmas

/-! # Measure a classical function coherently and erase its workspace

The intermediate measurement distinguishes only the function value. Running
the inverse circuit restores the input and preserves interference between
inputs with the same value. -/

namespace Crypto.Complexity.Factoring.MeasureUncompute
open Crypto.Lang Crypto.Comp Matrix Quantum CircuitToMachine

variable {B m : ℕ} {F : noOracle.QOracle}

@[expose] public proc evaluate {B m : ℕ} (room : m ≤ B+3) (size B m)
    (in d : vec B) (var out : vec m) (wire q : vec (B+3)) using noOracle :=
  applyGates d q
  measureBits out q[0 ..+ m]
  undoGates d q

public theorem poly_evaluate {B m : ℕ → ℕ} (room : ∀ n, m n ≤ B n+3) (hb : PolyBd B) (hm : PolyBd m) :
    Stmt.Poly fun n => evaluate (room n) := by
  have := poly_applyGates (Θ := fun _ => noOracle) hb hb
  have := poly_undoGates (Θ := fun _ => noOracle) hb hb
  poly_stmt

private def readLow (room : m ≤ B+3) (q : Basis [.bits (B+3)]) : Fin m → Bool :=
  fun i => q.1 (i.castLE room)

public noncomputable def projection (room : m ≤ B+3) (y : Fin m → Bool) : Operator [.bits (B+3)] :=
  diagonal fun u => if readLow room u = y then 1 else 0

public noncomputable def branch {C : QCirc} (hw : C.width ≤ B) (room : m ≤ B+3) (y : Fin m → Bool) :=
  (register C hw)ᴴ * (projection room y * register C hw)

public theorem actsOn_evaluate (room : m ≤ B+3) {d : Fin B → Word} {C : QCirc} {rest : List Word}
    (encoded : List.ofFn d = C.words ++ rest) (out : Fin m → Word) :
    ActsOn F [.bits (B+3)] (⟦evaluate room⟧ { d } { out })
      (branch (width_le_of_words encoded) room) (fun y => (fun i => bitW (y i),())) := by
  refine ActsOn.congr (AppliesOn.bind (.invoke (appliesOn_applyGates (F := F) encoded (width_le_of_words encoded)))
    ((ActsOn.invoke (actsOn_measureBits _ _)).bind_applies fun _ =>
      .invoke (appliesOn_undoGates encoded (width_le_of_words encoded)))) (fun y => ?_) (fun _ => rfl)
  have e : single y y (1 : ℂ) = diagonal (fun z => if z=y then 1 else 0) := by
    ext u v
    by_cases h : u=v <;> by_cases h' : u=y <;> simp_all [Matrix.single,Matrix.diagonal]; tauto
  simp only [e,Lens.lift_diagonal,Args.Distinct.lift_var,branch,projection,Matrix.mul_assoc]
  congr 3
  funext u
  congr 2
  funext i
  change u.1 ⟨0+i.val,_⟩ = u.1 ⟨i.val,_⟩
  simp

private theorem read_eq {C : QCirc} (hw : C.width ≤ B) (hm : m ≤ C.width)
    (u : Basis [.bits (B+3)]) :
    ((Basis.low (hw.trans (Nat.le_add_right B 3))).get u).setWidth m =
      toBV (readLow (hm.trans (hw.trans (Nat.le_add_right B 3))) u) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Basis.low_get,toBV,readLow,BitVec.getLsbD_ofFnLE,hi,hi.trans_le hm,
    Fin.castLE,-BitVec.getLsbD_eq_getElem]

/-- On a basis input where the circuit computes a definite word, each
measurement branch acts exactly as the projector onto that function value.
The input is restored with unit amplitude, including its phase. -/
public theorem branch_basis {C : QCirc} (hw : C.width ≤ B) (hm : m ≤ C.width)
    (start : Basis [.bits (B+3)]) (x : List Bool)
    (input : (Basis.low (hw.trans (Nat.le_add_right B 3))).get start = QCirc.inputWord C.width x)
    (value : BitVec m) (exactValue : ∀ z : BitVec m, C.outProb x z = if value=z then 1 else 0)
    (y : Fin m → Bool) :
    branch hw (hm.trans (hw.trans (Nat.le_add_right B 3))) y *ᵥ Pi.single start 1 =
      if toBV y = value then Pi.single start 1 else 0 := by
  let room := hm.trans (hw.trans (Nat.le_add_right B 3))
  let U := register C hw
  let ψ := U *ᵥ Pi.single start 1
  have support (u : Basis [.bits (B+3)]) (bad : toBV (readLow room u) ≠ value) : ψ u = 0 := by
    let z := toBV (readLow room u)
    have total := sum_register_bits hw input z
    rw [exactValue,ite_eq_right (Ne.symm bad)] at total
    have localZero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp total u (Finset.mem_univ _)
    rw [read_eq hw hm] at localZero
    simpa [z,ψ,U] using localZero
  have inject (a b : Fin m → Bool) : toBV a = toBV b ↔ a=b := by
    constructor
    · intro h; funext i
      have := congrArg (fun s : BitVec m => s.getLsbD i) h
      simpa [toBV,BitVec.getLsbD_ofFnLE,-BitVec.getLsbD_eq_getElem] using this
    · exact congrArg _
  have proj : projection room y *ᵥ ψ = if toBV y=value then ψ else 0 := by
    ext u
    rw [projection,mulVec_diagonal]
    by_cases e : readLow room u = y <;> by_cases val : toBV y = value <;> simp [e,val]
    · exact support u (e ▸ val :)
    · exact (support u (by simpa [← val, inject] using e)).symm
  change (Uᴴ * (projection room y * U)) *ᵥ Pi.single start 1 = _
  rw [← mulVec_mulVec,← mulVec_mulVec]
  change Uᴴ *ᵥ (projection room y *ᵥ ψ) = _
  rw [proj]
  split
  · change Uᴴ *ᵥ (U *ᵥ Pi.single start 1) = _
    rw [mulVec_mulVec]
    have unitary : Uᴴ*U=1 := Lens.lift_unitary _ (QCirc.operator_isometry _)
    rw [unitary,one_mulVec]
  · exact mulVec_zero _

end Crypto.Complexity.Factoring.MeasureUncompute
