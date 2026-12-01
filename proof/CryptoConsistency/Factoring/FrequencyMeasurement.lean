module

public import CryptoConsistency.Factoring.AdaptiveLaw

/-! # Fourier measurement by repeated native-gate translation tests -/

namespace Crypto.Complexity.Factoring.FrequencyMeasurement
open RepeatedProbe FrequencyDecoder TranslationTest Finset FourierMatrix

open AdaptiveLaw (shift nextPrefix)

/-- Read low frequency bits first. At each stage previously recorded bits
select a real or imaginary test. Sum the squared amplitudes of accepted leaves. -/
public noncomputable def measure (m : ℕ) (accept : ℕ → Bool) :
    ℕ → ℕ → ℕ → State (2^m) → ℝ
  | 0, _, u, f => if accept u then ∑ j, ‖f j‖^2 else 0
  | left+1, k, u, f =>
    shots (probe (2^k) u).1 (shift m k : ℕ) (m.log2+2)
      (fun b => measure m accept left (k+1) (nextPrefix k u b)) f

private noncomputable abbrev law := AdaptiveLaw.law AdaptiveLaw.tree

private theorem measure_diagonal (m : ℕ) (accept : ℕ → Bool) (left k u : ℕ) (f : State (2^m)) :
    measure m accept left k u f = diagonal f (fun c => law m accept c left k u) := by
  induction left generalizing k u f with
  | zero =>
    simp only [measure, law, AdaptiveLaw.law, diagonal]
    split <;> simp [← sum_div, parseval]
  | succ left ih =>
    unfold measure law AdaptiveLaw.law
    exact shots_diagonal _ _ _ _ _ (fun b g => ih (k+1) (nextPrefix k u b) g) f

/-- Every accepted ideal Fourier label retains at least half its weight.
This bound applies to arbitrary input amplitudes, including an unnormalized
slice of a state entangled with the modular power register. -/
public theorem success (m : ℕ) (hm : 0 < m) (accept : ℕ → Bool) (f : State (2^m)) :
    (∑ c : ZMod (2^m), if accept c.val then ‖ZMod.dft f c‖^2/(2^m:ℕ) else 0)/2 ≤
      measure m accept m 0 0 f := by
  rw [measure_diagonal]
  exact AdaptiveLaw.success AdaptiveLaw.tree m hm accept f


public theorem measure_le_mass (m : ℕ) (accept : ℕ → Bool) (f : State (2^m)) :
    measure m accept m 0 0 f ≤ ∑ j, ‖f j‖^2 := by
  rw [measure_diagonal]
  calc
    _ ≤ ∑ c, ‖ZMod.dft f c‖^2/(2^m:ℕ) := sum_le_sum fun c _ =>
      mul_le_of_le_one_right (by positivity) (AdaptiveLaw.law_le_one ..)
    _ = _ := by rw [← sum_div, parseval]; simp

end Crypto.Complexity.Factoring.FrequencyMeasurement
