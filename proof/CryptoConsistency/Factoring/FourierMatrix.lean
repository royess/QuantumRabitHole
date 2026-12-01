module

public import CryptoConsistency.Factoring.ModularSpectrum
public import Mathlib.Analysis.Fourier.ZMod

/-! # The normalized discrete Fourier transform on the control register -/

namespace Crypto.Complexity.Factoring.FourierMatrix
open Complex Finset ModularSpectrum OrderSpectrum
open scoped ZMod

private theorem kernel_char (Q c j : ℕ) [NeZero Q] :
    ZMod.stdAddChar (-((j:ZMod Q)*(c:ZMod Q))) = kernel Q c j := by
  rw [show -((j:ZMod Q)*(c:ZMod Q)) = ((-((j:ℤ)*c):ℤ):ZMod Q) by push_cast; rfl,
    ZMod.stdAddChar_coe, kernel, tone, ← exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The normalized input amplitude at a fixed work-register value y after
modular exponentiation of a uniform exponent. -/
@[expose] public noncomputable def input (Q N a y : ℕ) (j : ZMod Q) : ℂ :=
  if a^j.val % N = y then (Real.sqrt Q : ℂ)⁻¹ else 0

/-- A Fourier measurement applies the normalized transform to the exponent
register and leaves the modular-power label untouched. -/
public noncomputable def output (Q c N a y : ℕ) [NeZero Q] : ℂ :=
  (Real.sqrt Q : ℂ)⁻¹ * ZMod.dft (input Q N a y) (c : ZMod Q)

public theorem output_weight {Q : ℕ} [NeZero Q] (c N a y : ℕ) :
    ‖output Q c N a y‖^2 = ‖ZMod.dft (input Q N a y) (c : ZMod Q)‖^2 / Q := by
  rw [output, norm_mul, mul_pow, norm_inv, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_eq_inv_mul]

public theorem output_eq {Q : ℕ} [NeZero Q] (c N a y : ℕ) :
    output Q c N a y = amplitude Q c N a y / Q := by
  cases Q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    let Q := n+1
    have term (j : Fin Q) :
        ZMod.stdAddChar (-((show ZMod (n+1) from j) * (c : ZMod (n+1)))) * input Q N a y j =
          (if a^j.val % N = y then kernel Q c j.val else 0) * (Real.sqrt Q : ℂ)⁻¹ := by
      have coe : (j : ZMod Q) = (j.val : ZMod Q) := by
        exact (ZMod.natCast_zmod_val (show ZMod (n+1) from j)).symm
      have hchar := kernel_char Q c j.val
      rw [← coe] at hchar
      rw [hchar]
      change _ * (if a^j.val % N = y then _ else 0) = _
      by_cases h : a^j.val % N = y <;> simp [h]
    unfold output
    rw [ZMod.dft_apply]
    change _ * (∑ j : Fin Q, ZMod.stdAddChar (-((show ZMod (n+1) from j) * (c : ZMod (n+1)))) * input Q N a y j) = _
    simp_rw [term]
    rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun j => if a^j % N = y then kernel Q c j else 0)]
    have sq : (Real.sqrt Q : ℂ)^2 = Q := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)
    change _ * (amplitude Q c N a y * _) = _
    rw [← sq]
    ring

/-- The Fourier weight used in the factoring theorem is the Born marginal of
Mathlib's discrete Fourier transform with the quantum normalization. -/
public theorem born_marginal {Q : ℕ} [NeZero Q] (c N a : ℕ) :
    (∑ y ∈ range N, ‖output Q c N a y‖^2) = marginal Q c N a := by
  simp only [output_eq, norm_div, norm_natCast, div_pow]
  rw [← sum_div]
  rfl

public theorem parseval {Q : ℕ} [NeZero Q] (f : ZMod Q → ℂ) :
    ∑ c, ‖ZMod.dft f c‖^2 = Q * ∑ j, ‖f j‖^2 := by
  let F := ZMod.dft f
  have char (x : ZMod Q) : (starRingEnd ℂ) (ZMod.stdAddChar (-x)) = ZMod.stdAddChar x := by
    change (starRingEnd ℂ) ((ZMod.toCircle (-x) : Circle) : ℂ) = _
    rw [← Circle.coe_inv_eq_conj]
    simp only [ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, inv_inv]
  have adj (j : ZMod Q) : ∑ c, ZMod.stdAddChar (j*c) * F c = Q * f j := by
    have eq := congrFun (ZMod.dft_dft f) (-j)
    simpa only [ZMod.dft_apply (Φ := F), neg_neg, mul_neg, smul_eq_mul, mul_comm j] using!
      (show ZMod.dft F (-j) = (Q:ℂ) • f (- -j) from eq)
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj']
  change (∑ c, F c * (starRingEnd ℂ) (ZMod.dft f c)) = _
  simp only [ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, char, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  calc
    _ = (∑ c, ZMod.stdAddChar (j*c) * F c) * (starRingEnd ℂ) (f j) := by
      rw [sum_mul]; apply sum_congr rfl; intros; ring
    _ = _ := by rw [adj]; ring

/-- Fourier measurement is normalized over both registers for every base,
including nonunits. -/
public theorem total {Q N : ℕ} [NeZero Q] (pos : 0 < N) (a : ℕ) :
    ∑ c ∈ range Q, marginal Q c N a = 1 := by
  cases Q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    let Q := n+1
    have sq : (Real.sqrt Q)^2 = Q := Real.sq_sqrt (Nat.cast_nonneg _)
    have qpos : 0 < (Q:ℝ) := by dsimp [Q]; positivity
    have norm (z : ℂ) : ‖(Real.sqrt Q : ℂ)⁻¹ * z‖^2 = ‖z‖^2 / Q := by
      rw [norm_mul, mul_pow, norm_inv, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, sq, div_eq_inv_mul]
    have single (j : ZMod Q) : ∑ y ∈ range N, ‖input Q N a y j‖^2 = (Q:ℝ)⁻¹ := by
      simp only [input, apply_ite (fun z : ℂ => ‖z‖), norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0),
        sum_ite_eq, mem_range, Nat.mod_lt _ pos, ite_true, norm_inv, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, sq]
    simp_rw [← born_marginal]
    rw [← Fin.sum_univ_eq_sum_range, sum_comm]
    calc
      _ = ∑ y ∈ range N, (∑ c : ZMod Q, ‖ZMod.dft (input Q N a y) c‖^2)/Q := by
        apply sum_congr rfl
        intro y _
        rw [sum_div]
        apply sum_congr rfl
        intro c _
        change ‖(Real.sqrt Q : ℂ)⁻¹ * ZMod.dft (input Q N a y) (c.val : ZMod Q)‖^2 = _
        rw [show (c.val : ZMod Q) = c from ZMod.natCast_zmod_val (show ZMod (n+1) from c)]
        apply norm
      _ = ∑ y ∈ range N, ∑ j, ‖input Q N a y j‖^2 := by
        simp [parseval, qpos.ne']
      _ = 1 := by
        rw [sum_comm]
        simp [single, qpos.ne']

end Crypto.Complexity.Factoring.FourierMatrix
