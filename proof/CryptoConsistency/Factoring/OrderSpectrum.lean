module

public import CryptoConsistency.Factoring.FourierSampling
import Mathlib.Algebra.Order.Chebyshev

/-! # Fourier measurement of a periodic modular power register -/

namespace Crypto.Complexity.Factoring.OrderSpectrum
open Finset Complex FourierSampling

@[expose] public noncomputable def tone (t : ℝ) : ℂ := exp (I * (2 * Real.pi * t : ℝ))

@[simp] private theorem norm_tone (t : ℝ) : ‖tone t‖ = 1 := by
  rw [tone, mul_comm I, norm_exp_ofReal_mul_I]

private theorem tone_add (a b : ℝ) : tone (a+b) = tone a * tone b := by
  simp only [tone, mul_add, ofReal_add, exp_add]

private theorem tone_period (s r : ℕ) (hr : 0 < r) : tone (s/(r : ℝ))^r = 1 := by
  rw [tone, ← exp_nat_mul]
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  convert exp_int_mul_two_pi_mul_I (s : ℤ) using 2
  push_cast
  field_simp

private theorem tone_mod (s r j : ℕ) (hr : 0 < r) :
    tone (s/(r : ℝ))^(j%r) = tone (s/(r : ℝ))^j := by
  conv_rhs => rw [← Nat.mod_add_div j r, pow_add, pow_mul, tone_period s r hr, one_pow, mul_one]

/-- Negative-frequency phase factor of the unnormalized Fourier matrix. -/
@[expose] public noncomputable def kernel (Q c j : ℕ) : ℂ := tone (-(c/(Q:ℝ)))^j

/-- For a period-r function, exponents in the same residue class have the
same work-register label. Their amplitudes add before taking a squared norm. -/
@[expose] public noncomputable def bucket (Q c r u : ℕ) : ℂ :=
  ∑ j ∈ range Q, if j%r = u then kernel Q c j else 0

/-- Ideal Fourier output weight on bin c after summing over orthogonal
work-register labels indexed by the r residues. -/
@[expose] public noncomputable def binWeight (Q c r : ℕ) : ℝ :=
  (∑ u ∈ range r, ‖bucket Q c r u‖^2) / (Q:ℝ)^2

private theorem character_sum (Q c r s : ℕ) (hr : 0 < r) :
    (∑ u ∈ range r, tone (s/(r:ℝ))^u * bucket Q c r u) =
      phaseSum Q (2 * Real.pi * (s/(r:ℝ) - c/(Q:ℝ))) := by
  simp only [bucket, kernel, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [sum_ite_eq, mem_range, Nat.mod_lt j hr, ite_true]
  rw [tone_mod s r j hr, ← mul_pow,
    ← tone_add]
  rfl

/-- Each phase label contributes a lower bound to the marginal probability.
Cauchy-Schwarz on residue classes avoids assuming a prepared eigenstate. -/
public theorem binWeight_lower {Q r : ℕ} (hQ : 0 < Q) (hr : 0 < r) (c s : ℕ) :
    weight Q c (s/(r:ℝ)) / r ≤ binWeight Q c r := by
  let θ := 2 * Real.pi * (s/(r:ℝ) - c/(Q:ℝ))
  have triangle : ‖phaseSum Q θ‖ ≤ ∑ u ∈ range r, ‖bucket Q c r u‖ := by
    rw [← character_sum Q c r s hr]
    simpa only [norm_mul, norm_pow, norm_tone, one_pow, one_mul] using
      norm_sum_le (range r) (fun u => tone (s/(r:ℝ))^u * bucket Q c r u)
  have sq := (pow_le_pow_left₀ (norm_nonneg _) triangle 2).trans
    (sq_sum_le_card_mul_sum_sq (s := range r) (f := fun u => ‖bucket Q c r u‖))
  rw [card_range] at sq
  change (‖phaseSum Q θ‖ / Q)^2 / r ≤ _ / (Q : ℝ)^2
  rw [div_pow]
  have qpos : 0 < (Q : ℝ)^2 := by positivity
  have rpos : 0 < (r : ℝ) := by exact_mod_cast hr
  rw [div_right_comm, div_le_div_iff_of_pos_right qpos, div_le_iff₀ rpos, mul_comm]
  exact sq

end Crypto.Complexity.Factoring.OrderSpectrum
