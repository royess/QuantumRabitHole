module

public import CryptoConsistency.Factoring.TranslationTest

/-! # Amplifying the sign of a translation test with a majority tree -/

namespace Crypto.Complexity.Factoring.RepeatedProbe
open Finset FrequencyDecoder TranslationTest
open scoped ZMod

variable {Q : ℕ} [NeZero Q]

public abbrev State (Q : ℕ) := ZMod Q → ℂ

/-- Weight of a branch for an arbitrary input, with a continuation that is
diagonal in the Fourier basis. -/
@[expose] public noncomputable def diagonal (f : State Q) (w : ZMod Q → ℝ) : ℝ :=
  ∑ c, (‖ZMod.dft f c‖^2 / Q) * w c

@[expose] public def majority (x y z : Bool) := x && y || x && z || y && z

/-- Repeat a measurement three times and pass its majority to the next
stage. Each measured work-register state is used in the following shot. -/
public noncomputable def shots (axis : Axis) (t : ZMod Q) :
    ℕ → (Bool → State Q → ℝ) → State Q → ℝ
  | 0, next, f => next false (branch axis t f false) + next true (branch axis t f true)
  | l+1, next, f =>
    shots axis t l (fun x =>
      shots axis t l (fun y =>
        shots axis t l (fun z => next (majority x y z)))) f

@[expose] public noncomputable def mix (p : ℝ) (w : Bool → ℝ) := (1-p)*w false + p*w true

private def majorityProb (p : ℝ) := p^2*(3-2*p)

public noncomputable def amplified : ℕ → ℝ → ℝ
  | 0, p => p
  | l+1, p => majorityProb (amplified l p)

private theorem mix_three (p : ℝ) (w : Bool → ℝ) :
    mix p (fun x => mix p (fun y => mix p (fun z => w (majority x y z)))) =
      mix (majorityProb p) w := by simp [mix, majority, majorityProb]; ring

/-- At each frequency the three measurements retain the same frequency and
their outcome weights multiply, even when the input is a superposition. -/
public theorem shots_diagonal (axis : Axis) (t : ZMod Q) (l : ℕ)
    (next : Bool → State Q → ℝ) (w : Bool → ZMod Q → ℝ)
    (terminal : ∀ b f, next b f = diagonal f (w b)) (f : State Q) :
    shots axis t l next f = diagonal f (fun c =>
      mix (amplified l (‖factor axis t c true‖^2)) (fun b => w b c)) := by
  induction l generalizing f next w with
  | zero =>
    simp only [shots, terminal, diagonal, TranslationTest.spectrum, norm_mul, mul_pow, amplified, ← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    have h := factor_sum axis t c
    unfold mix
    rw [show 1 - ‖factor axis t c true‖^2 = ‖factor axis t c false‖^2 by linarith]
    ring
  | succ l ih =>
    rw [shots]
    let p := fun c => amplified l (‖factor axis t c true‖^2)
    let wz := fun x y c => mix (p c) (fun z => w (majority x y z) c)
    let wy := fun x c => mix (p c) (fun y => wz x y c)
    have zstep (x y : Bool) (g : State Q) : shots axis t l (fun z => next (majority x y z)) g =
        diagonal g (wz x y) := ih (fun z => next (majority x y z)) (fun z => w (majority x y z)) (fun z => terminal (majority x y z)) g
    have ystep (x : Bool) (g : State Q) :
        shots axis t l (fun y => shots axis t l (fun z => next (majority x y z))) g =
          diagonal g (wy x) := ih _ _ (zstep x) _
    rw [ih _ _ ystep]
    congr 1
    funext c
    exact mix_three (p c) (fun b => w b c)

public theorem amplified_range (l : ℕ) {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) :
    0 ≤ amplified l p ∧ amplified l p ≤ 1 := by
  induction l with
  | zero => exact ⟨lo, hi⟩
  | succ l ih =>
    rw [amplified]; unfold majorityProb
    have bound := mul_nonneg (sq_nonneg (1-amplified l p)) (show 0 ≤ 1 + 2*amplified l p by linarith [ih.1])
    exact ⟨mul_nonneg (sq_nonneg _) (by linarith [ih.2]), by linarith⟩

public theorem complement (l : ℕ) (p : ℝ) : amplified l (1-p) = 1 - amplified l p := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [amplified, ih, majorityProb]; ring

private theorem decay {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1/4) (l : ℕ) :
    amplified (l+1) p ≤ (1/6) * (1/2)^l := by
  induction l with
  | zero =>
    change p^2*(3-2*p) ≤ _
    have inc : 0 ≤ (1/4-p) * (3*(1/4+p)-2*((1/4)^2+(1/4)*p+p^2)) := by
      apply mul_nonneg (by linarith)
      nlinarith [mul_nonneg lo (show 0 ≤ 1/4-p by linarith)]
    nlinarith
  | succ l ih =>
    let e := amplified (l+1) p
    have loe : 0 ≤ e := (amplified_range _ lo (by linarith)).1
    have one : (1/2:ℝ)^l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have he : e ≤ 1/6 := by dsimp [e]; linarith
    change e^2*(3-2*e) ≤ _
    rw [pow_succ (1/2:ℝ)]
    have h : e^2*(3-2*e) ≤ e/2 := by
      nlinarith [mul_nonneg loe (show 0 ≤ 1/6-e by linarith), mul_nonneg (sq_nonneg e) loe]
    change e ≤ _ at ih
    linarith only [h, ih]

/-- With 3^(log₂ m + 2) shots, the chance of misreading the inspected
quadrature is at most 1/(2m), enough for a union bound over all m bits. -/
public theorem error {m : ℕ} (hm : 0 < m) {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1/4) :
    amplified (m.log2+2) p ≤ 1/(2*m) := by
  have h := decay lo hi (m.log2+1)
  have large : (m:ℝ) < 2^(m.log2+1) := by exact_mod_cast Nat.lt_log2_self (n := m)
  apply h.trans
  rw [one_div_pow, ← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

public theorem shot_count (m : ℕ) (hm : 0 < m) : 3^(m.log2+2) ≤ 9*m^2 := by
  have small := Nat.log2_self_le hm.ne'
  calc
    _ = 9 * 3^m.log2 := by rw [pow_add]; ring
    _ ≤ 9 * 4^m.log2 := by gcongr; decide
    _ = 9 * (2^m.log2)^2 := by rw [show 4 = 2^2 by decide, ← pow_mul, mul_comm 2, pow_mul]
    _ ≤ _ := by gcongr

end Crypto.Complexity.Factoring.RepeatedProbe
