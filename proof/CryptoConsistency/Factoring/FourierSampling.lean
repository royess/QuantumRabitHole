module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The nearest-bin probability in phase estimation -/

namespace Crypto.Complexity.Factoring.FourierSampling
open Finset Complex

/-- Sum of the Q phases after subtracting a candidate frequency. -/
@[expose] public noncomputable def phaseSum (Q : ℕ) (θ : ℝ) : ℂ :=
  ∑ j ∈ range Q, exp (I * θ) ^ j

private theorem norm_phaseSum (Q : ℕ) (θ : ℝ) :
    ‖phaseSum Q θ‖ * ‖exp (I * θ) - 1‖ = 2 * |Real.sin (Q * θ / 2)| := by
  rw [← norm_mul, phaseSum, geom_sum_mul, ← exp_nat_mul]
  have h : (Q : ℂ) * (I * θ) = I * ((Q * θ : ℝ) : ℂ) := by push_cast; ring
  rw [h, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]

/-- Jordan's inequality gives amplitude at least 2/π throughout the
half-bin interval, including an exactly representable phase. -/
public theorem amplitude_lower {Q : ℕ} (hQ : 0 < Q) {θ : ℝ} (near : |Q * θ| ≤ Real.pi) :
    2 / Real.pi ≤ ‖phaseSum Q θ‖ / Q := by
  have qpos : 0 < (Q : ℝ) := by exact_mod_cast hQ
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp [phaseSum, hQ.ne', div_le_one Real.pi_pos, Real.two_le_pi]
  have half : |(Q : ℝ) * θ / 2| ≤ Real.pi / 2 := by rw [abs_div, Nat.abs_ofNat]; linarith
  have lower := Real.mul_abs_le_abs_sin half
  rw [abs_div, abs_mul, abs_of_pos qpos, abs_of_pos (by norm_num : (0:ℝ)<2)] at lower
  have upper := mul_le_mul_of_nonneg_left (Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ))
    (norm_nonneg (phaseSum Q θ))
  rw [norm_phaseSum, Real.norm_eq_abs] at upper
  apply (le_div_iff₀ qpos).2
  apply (le_of_mul_le_mul_right · (abs_pos.mpr hθ))
  linarith only [upper, lower]

/-- Ideal inverse Fourier measurement weight on a phase eigenstate.
The normalization combines the uniform input and Fourier amplitudes. -/
@[expose] public noncomputable def weight (Q c : ℕ) (phase : ℝ) : ℝ :=
  (‖phaseSum Q (2 * Real.pi * (phase - c / (Q : ℝ)))‖ / Q)^2

public theorem nearest_weight {Q c : ℕ} (hQ : 0 < Q) {phase : ℝ}
    (near : |(c : ℝ) - Q * phase| ≤ 1/2) :
    (2 / Real.pi)^2 ≤ weight Q c phase := by
  have qpos : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have angle : (Q : ℝ) * (2 * Real.pi * (phase - c / Q)) =
      (2 * Real.pi) * -(c - Q * phase) := by field_simp; ring
  apply pow_le_pow_left₀ (by positivity) (amplitude_lower hQ ?_) 2
  rw [angle, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ)<2*Real.pi)]
  nlinarith only [mul_le_mul_of_nonneg_left near Real.pi_pos.le]

end Crypto.Complexity.Factoring.FourierSampling
