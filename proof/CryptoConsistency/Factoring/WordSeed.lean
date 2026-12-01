module

public import CryptoConsistency.Factoring.OrderPreparation
public import CryptoConsistency.Factoring.WordReadout
import Batteries.Data.BitVec.Lemmas

/-! # Loading the modulus, base, and uniform exponent into the modular-power bank -/

namespace Crypto.Complexity.Factoring.WordSeed
open Crypto.Lang Crypto.Comp Matrix Quantum OrderPreparation PowerProgram

variable {w B : ℕ} {F : noOracle.QOracle}

public abbrev Work (B : ℕ) : List Shape := [.bits (B+3)]
public abbrev parameters (v : BitVec w) : Fin w → Word := fun i => bitW (v.getLsbD i)

@[expose] public circuit loadParams {B w : ℕ} (room : 3*w ≤ B+3) (size B w) (in d a : vec w)
    (wire q : vec (B+3)) using noOracle :=
  flipBits d q[0 ..+ w]
  flipBits a q[w ..+ w]

@[expose] public circuit uniformExp {B w : ℕ} (room : 3*w ≤ B+3) (size B w)
    (wire q : vec (B+3)) using noOracle :=
  hadamards q[2*w ..+ w]

private theorem bit_at (d a e : BitVec w) (i : Fin (B+3)) :
    (basis d a e).1 i = ((e++a)++d).getLsbD i := by
  change (encode d a e).getD i false = _
  by_cases h : i.val < 3*w
  · rw [List.getD_eq_getElem (encode d a e) false (by simpa using h)]
    simp [encode,bitList]
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simp; omega)]
    exact (BitVec.getLsbD_of_ge _ _ (by omega)).symm

public theorem loaded (room : 3*w ≤ B+3) (d a : BitVec w) :
    (loadParams room).perm F ((),(),parameters d,parameters a,()) (Basis.zero (Work B)) = basis d a 0 := by
  run_proc [loadParams]
  refine Prod.ext (funext fun i => ?_) rfl
  rw [bit_at]
  by_cases lo : i.val < w
  · simp [splice,slice,lo,show ¬ (w ≤ i.val) by omega,parameters,BitVec.getLsbD_append,
      -BitVec.getLsbD_eq_getElem,Basis.zero,Shape.zero,bitW_eq_zero]
  · by_cases mid : i.val < w+w
    · simp [splice,slice,lo,mid,show (w ≤ i.val) by omega,show i.val-w<w by omega,parameters,
        BitVec.getLsbD_append,-BitVec.getLsbD_eq_getElem,Basis.zero,Shape.zero,bitW_eq_zero]
    · simp [splice,lo,mid,show ¬ (i.val-w<w) by omega,
        BitVec.getLsbD_append,-BitVec.getLsbD_eq_getElem,Basis.zero,Shape.zero]

/-- A contiguous vector of qubits within a single larger bank. -/
@[expose] public def segment {W m : ℕ} (o : ℕ) (fit : o+m ≤ W) :
    Lens (Basis [.bits W]) (Fin m → Bool) where
  get q := slice o m fit q.1
  put q x := (splice o q.1 x,())
  get_put q x := by funext i; simp [slice,splice,i.isLt]
  put_get q := by obtain ⟨_,⟨⟩⟩ := q; simp
  put_put q x y := by
    refine Prod.ext (funext fun i => ?_) rfl
    simp only [splice]; split <;> rfl

public theorem uniform_op (room : 3*w ≤ B+3) :
    (uniformExp room).op F ((),(),()) =
      (segment (2*w) (show 2*w+w ≤ B+3 by omega)).lift (hadamard w) := by
  simp only [uniformExp,Circ.op,Actuals.op,op_hadamards,← Lens.lift_comp]
  rfl

public theorem insert_exp (room : 3*w ≤ B+3) (d a : BitVec w) (x : Fin w → Bool) :
    (segment (2*w) (show 2*w+w ≤ B+3 by omega)).put (basis d a 0) x = basis d a (toBV x) := by
  refine Prod.ext (funext fun i => ?_) rfl
  change splice (2*w) (basis d a (0 : BitVec w)).1 x i = _
  rw [bit_at]
  simp only [splice]
  split
  · rename_i h
    simp [BitVec.getLsbD_append,show ¬ (i.val<w) by omega,show ¬ (i.val-w<w) by omega,
      show i.val-w-w=i.val-2*w by omega,toBV,BitVec.getLsbD_ofFnLE,
      -BitVec.getLsbD_eq_getElem,show i.val-2*w<w by omega]
  · rename_i h
    rw [bit_at]
    by_cases h₀ : i.val<w
    · simp [BitVec.getLsbD_append,h₀]
    · by_cases h₁ : i.val-w<w
      · simp [BitVec.getLsbD_append,h₀,h₁]
      · simp [BitVec.getLsbD_append,h₀,h₁]; omega

private theorem normalization (w : ℕ) : (Real.sqrt 2 : ℂ)⁻¹^w = (Real.sqrt (2^w : ℕ) : ℂ)⁻¹ := by
  rw [inv_pow]
  congr 1
  norm_cast
  rw [Nat.cast_pow,Nat.cast_ofNat]
  induction w with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ,Real.sqrt_mul (by positivity),ih]

public theorem uniform_basis (room : 3*w ≤ B+3) (d a : BitVec w) :
    (uniformExp room).op F ((),(),()) *ᵥ Pi.single (basis d a 0) 1 =
      ∑ e : BitVec w, (Real.sqrt (2^w : ℕ) : ℂ)⁻¹ • Pi.single (basis d a e) 1 := by
  let L := segment (2*w) (show 2*w+w ≤ B+3 by omega)
  let init := basis (B := B) d a 0
  let zero := fun _ : Fin w => false
  have start : L.put init zero = init := by
    rw [insert_exp room]
    have z : toBV zero = 0 := by ext j hj; simp [zero]
    rw [z]
  have col : hadamard w *ᵥ Pi.single zero 1 =
      ∑ x : Fin w → Bool, (Real.sqrt (2^w : ℕ) : ℂ)⁻¹ • Pi.single x 1 := by
    ext j
    simp [hadamard,zero,Pi.single_apply]
    simpa using congrArg Inv.inv (normalization w)
  have eq := congrArg (fun M : Matrix (Basis (Work B)) (Fin w → Bool) ℂ => M *ᵥ Pi.single zero 1)
    (L.lift_mul_put (hadamard w) init)
  simp only [← mulVec_mulVec,funMatrix_mulVec_single,start,col,mulVec_sum,mulVec_smul] at eq
  rw [uniform_op room,eq]
  simp only [L,init,insert_exp room]
  exact (Equiv.ofBijective (toBV (n := w)) (Function.bijective_iff_has_inverse.2
    ⟨ofBV w,ofBV_toBV,toBV_ofBV⟩)).sum_comp
      (fun e => (Real.sqrt (2^w : ℕ) : ℂ)⁻¹ • (Pi.single (basis (B := B) d a e) 1 : Basis (Work B) → ℂ))

end Crypto.Complexity.Factoring.WordSeed
