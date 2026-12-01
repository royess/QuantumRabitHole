module

public import CryptoConsistency.Factoring.ControlledTranslation
public import CryptoConsistency.Factoring.TranslationTest
import Batteries.Data.BitVec.Lemmas

/-! # Native circuit realization of a Fourier readout probe -/

namespace Crypto.Complexity.Factoring.ProbeCircuit
open Matrix Finset FrequencyDecoder ControlledTranslation TranslationTest

private abbrev word (W : ℕ) (b : Bool) (x : ℕ) := Controlled.word W (wires b x)

private noncomputable def ket (W : ℕ) (b : Bool) (x : ℕ) : BitVec W → ℂ :=
  Pi.single (word W b x) 1

/-- Embed the control and exponent registers with all remaining wires clean. -/
public noncomputable def embed {Q : ℕ} [NeZero Q] (W : ℕ) (f : Bool → ZMod Q → ℂ) : BitVec W → ℂ :=
  ∑ x, ∑ b, f b x • ket W b x.val

private def wire0 {W : ℕ} (pos : 0 < W) : Fin 1 → Fin W := fun _ => ⟨0,pos⟩

private theorem low {W : ℕ} (pos : 0 < W) (b : Bool) (x : ℕ) :
    pick (wire0 pos) (word W b x) = BitVec.ofBool b := by
  ext i hi
  have : i = 0 := by omega
  subst i
  simp [pick, wire0, word, Controlled.word, wires]

private theorem single_ket {W : ℕ} (pos : 0 < W) (U : Matrix (BitVec 1) (BitVec 1) ℂ)
    (b : Bool) (x : ℕ) :
    onQubits U (wire0 pos) *ᵥ ket W b x =
      ∑ z : Bool, U (BitVec.ofBool z) (BitVec.ofBool b) • ket W z x := by
  funext w
  simp only [ket, mulVec_single_one, col_apply, onQubits, of_apply, low, Finset.sum_apply,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  let z := w.getLsbD 0
  have zz : pick (wire0 pos) w = BitVec.ofBool z := by
    ext i hi
    have : i = 0 := by omega
    subst i
    simp [pick, wire0, z, pos]
  rw [zz]
  by_cases h : AgreeOff (wire0 pos) w (word W b x)
  · have eq : word W z x = w := by
      ext i hi
      cases i with
      | zero => simp [word, Controlled.word, wires, z, hi]
      | succ i =>
        have hh := h ⟨i+1,hi⟩ (fun _ e => by have := congrArg Fin.val e; simp [wire0] at this)
        simpa [word, Controlled.word, wires] using hh.symm
    have inj (b' : Bool) : word W b' x = w ↔ b' = z := by
      rw [← eq]
      constructor
      · intro he; have hh := congrArg (pick (wire0 pos)) he
        simpa only [low, BitVec.ofBool_eq_iff_eq] using hh
      · rintro rfl; rfl
    rw [ite_eq_left h]
    simp [inj, eq_comm (a := w)]
  · have ne (b' : Bool) : w ≠ word W b' x := by
      rintro rfl
      apply h
      intro i off
      have hi : i.val ≠ 0 := fun eq => off 0 (Fin.ext eq.symm)
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi
      simp [word, Controlled.word, hj, wires]
    rw [ite_eq_right h]
    simp [ne]

private theorem single_embed {W Q : ℕ} [NeZero Q] (pos : 0 < W)
    (U : Matrix (BitVec 1) (BitVec 1) ℂ) (f : Bool → ZMod Q → ℂ) :
    onQubits U (wire0 pos) *ᵥ embed W f = embed W (TranslationTest.single U f) := by
  simp only [embed, mulVec_sum, mulVec_smul, single_ket pos]
  apply sum_congr rfl
  intro x _
  simp only [smul_sum, smul_smul, TranslationTest.single, sum_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro b _
  rw [mul_comm]

private theorem shift_embed (k n : ℕ) (f : Bool → ZMod (2^(k+n)) → ℂ) :
    let C := ControlledTranslation.circuit k n
    QCirc.operator C.gates *ᵥ embed C.width f =
      embed C.width (fun b j => f b (if b then j-2^k else j)) := by
  let C := ControlledTranslation.circuit k n
  simp only [embed, mulVec_sum, mulVec_smul, ket, translate k n]
  rw [sum_comm, sum_comm (f := fun x b => f b (if b then x-2^k else x) • _)]
  apply sum_congr rfl
  intro b _
  cases b
  · simp
  · simp only [ite_true]
    rw [← (Equiv.addRight (-(2^k) : ZMod (2^(k+n)))).sum_comp _]
    · simp [sub_eq_add_neg]
    · exact fun _ _ => mem_univ _

private def had {W : ℕ} (pos : 0 < W) : Placed W :=
  ⟨.h, wire0 pos, fun _ _ _ => Subsingleton.elim ..⟩

private def rot {W : ℕ} (pos : 0 < W) : Placed W :=
  ⟨.s, wire0 pos, fun _ _ _ => Subsingleton.elim ..⟩

private theorem width_pos (k n : ℕ) : 0 < (ControlledTranslation.circuit k n).width := by
  rw [(circuit_bounds k n).1]; omega

/-- One Hadamard test on the physical control at wire zero. -/
@[reducible] public def circuit (k n : ℕ) (axis : Axis) : QCirc :=
  let C := ControlledTranslation.circuit k n
  let h := had (width_pos k n)
  ⟨C.width, h :: (C.gates ++ (if axis = .imag then [rot (width_pos k n)] else []) ++ [h])⟩

public theorem gates_length (k n : ℕ) (axis : Axis) :
    (circuit k n axis).gates.length ≤ 3*n+3 := by
  cases axis <;> simp [circuit, (circuit_bounds k n).2]

private theorem append {W : ℕ} (a b : List (Placed W)) :
    QCirc.operator (a++b) = QCirc.operator b * QCirc.operator a := by
  induction a with
  | nil => simp [QCirc.operator]
  | cons p ps ih => simp [QCirc.operator, ih, Matrix.mul_assoc]

/-- Exact action of the full probe on any clean superposition. The branch
amplitudes on its low output wire are those used in the readout proof. -/
public theorem apply (k n : ℕ) (axis : Axis) (f : ZMod (2^(k+n)) → ℂ) :
    let C := circuit k n axis
    QCirc.operator C.gates *ᵥ embed C.width (fun b x => if b then 0 else f x) =
      embed C.width (branch axis (2^k) f) := by
  have h (g : Bool → ZMod (2^(k+n)) → ℂ) := single_embed (width_pos k n) Gate.h.mat g
  have s (g : Bool → ZMod (2^(k+n)) → ℂ) := single_embed (width_pos k n) Gate.s.mat g
  dsimp only [circuit]
  cases axis <;> simp only [List.nil_append, List.append_assoc, reduceCtorEq,
    ite_false, ite_true, List.cons_append, append, QCirc.operator, one_mul, had, rot, Placed.unitary, branch]
  all_goals simp only [← Matrix.mulVec_mulVec, h, s, shift_embed]

end Crypto.Complexity.Factoring.ProbeCircuit
