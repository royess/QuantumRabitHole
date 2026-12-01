module

public import CryptoConsistency.Factoring.RepeatedProbe

/-! # Majority readout using a fixed-length sequence of probes -/

namespace Crypto.Complexity.Factoring.FlatProbe
open FrequencyDecoder TranslationTest RepeatedProbe

/-- Expected terminal weight after independent Bernoulli observations, with
the number of outcomes equal to true carried into the next observation. -/
@[expose] public noncomputable def expect (p : ℝ) (w : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => w k
  | t+1, k => (1-p)*expect p w t k + p*expect p w t (k+1)

private theorem mono {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) {u v : ℕ → ℝ} (h : ∀ k, u k ≤ v k)
    (t k : ℕ) : expect p u t k ≤ expect p v t k := by
  induction t generalizing k with
  | zero => exact h k
  | succ t ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih k) (by linarith))
      (mul_le_mul_of_nonneg_left (ih (k+1)) lo)

private theorem constant (p c : ℝ) (t k : ℕ) : expect p (fun _ => c) t k = c := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih => simp only [expect,ih]; ring

private theorem quadratic (p center scale : ℝ) (t k : ℕ) :
    expect p (fun j => scale*((j:ℝ)-center)^2) t k =
      scale*((k+t*p-center)^2+t*p*(1-p)) := by
  induction t generalizing k with
  | zero => simp [expect]
  | succ t ih => simp only [expect,ih,Nat.cast_succ]; ring

@[expose] public def vote (L k : ℕ) : Bool := decide (L < 2*k)

/-- A linear number of probes per bit suffices. A wrong majority differs
from the mean count by at least L/4. Its probability is at most 4/L. -/
public theorem error {m : ℕ} (hm : 0<m) {p : ℝ} (lo : 0≤p) (hi : p≤1) (want : Bool)
    (margin : 3/4 ≤ if want then p else 1-p) :
    let L := 8*m+1
    expect p (fun k => if vote L k = want then 0 else 1) L 0 ≤ 1/(2*m) := by
  intro L
  have pos : (0:ℝ)<L := by dsimp [L]; positivity
  let scale := 16/(L:ℝ)^2
  have spos : 0 ≤ scale := by dsimp [scale]; positivity
  have point (k : ℕ) : (if vote L k = want then (0:ℝ) else 1) ≤ scale*((k:ℝ)-L*p)^2 := by
    split
    · exact mul_nonneg spos (sq_nonneg _)
    · rename_i bad
      have gap : (L:ℝ)^2 ≤ 16*((k:ℝ)-L*p)^2 := by
        cases want
        · have h : L < 2*k := by simpa [vote] using bad
          change 3/4 ≤ 1-p at margin
          have sep := mul_le_mul_of_nonneg_left (show p ≤ 1/4 by linarith) pos.le
          have hk : (L:ℝ) < 2*k := by exact_mod_cast h
          nlinarith [sq_nonneg ((k:ℝ)-L*p-L/4),mul_nonneg pos.le (show 0 ≤ (k:ℝ)-L*p-L/4 by linarith)]
        · have h : 2*k ≤ L := by simpa [vote] using bad
          have sep := mul_le_mul_of_nonneg_left (show 3/4 ≤ p from margin) pos.le
          have hk : 2*(k:ℝ) ≤ L := by exact_mod_cast h
          nlinarith [sq_nonneg (L*p-(k:ℝ)-L/4),mul_nonneg pos.le (show 0 ≤ L*p-(k:ℝ)-L/4 by linarith)]
      dsimp [scale]
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith
  have bound := (mono lo hi point L 0).trans_eq (quadratic p (L*p) scale L 0)
  simp only [Nat.cast_zero,zero_add,sub_self,zero_pow (by decide : 2≠0),zero_add] at bound
  apply bound.trans
  dsimp [scale]
  have var : p*(1-p) ≤ 1/4 := by nlinarith [sq_nonneg (p-1/2)]
  have small : (8:ℝ)*m ≤ L := by dsimp [L]; push_cast; linarith
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_left var (show 0 ≤ 32*(m:ℝ)*L by positivity)
  nlinarith only [h,mul_le_mul_of_nonneg_right small pos.le]

/-- Probability that the majority vote returns true. -/
@[expose] public noncomputable def pass (m : ℕ) (p : ℝ) :=
  expect p (fun k => if vote (8*m+1) k then 1 else 0) (8*m+1) 0

public theorem pass_range (m : ℕ) {p : ℝ} (lo : 0≤p) (hi : p≤1) :
    0≤pass m p ∧ pass m p≤1 := by
  let L := 8*m+1
  let w := fun k => if vote L k then (1:ℝ) else 0
  have h₀ := mono lo hi (u := fun _ => 0) (v := w) (fun k => by dsimp [w]; split <;> norm_num) L 0
  have h₁ := mono lo hi (u := w) (v := fun _ => 1) (fun k => by dsimp [w]; split <;> norm_num) L 0
  rw [constant] at h₀ h₁
  exact ⟨h₀,h₁⟩

public theorem terminal (p : ℝ) (m : ℕ) (w : Bool → ℝ) :
    expect p (fun k => w (vote (8*m+1) k)) (8*m+1) 0 = mix (pass m p) w := by
  let L := 8*m+1
  have aux (t a : ℕ) : expect p (fun k => w (vote L k)) t a =
      mix (expect p (fun k => if vote L k then 1 else 0) t a) w := by
    induction t generalizing a with
    | zero => simp only [expect]; cases vote L a <;> simp [mix]
    | succ t ih => simp only [expect.eq_2,ih,mix]; ring
  exact aux L 0

public theorem pass_correct (m : ℕ) (hm : 0<m) {p : ℝ} (lo : 0≤p) (hi : p≤1) (want : Bool)
    (margin : 3/4 ≤ if want then p else 1-p) :
    1-1/(2*m) ≤ if want then pass m p else 1-pass m p := by
  let w := fun b : Bool => if b=want then (0:ℝ) else 1
  have h := error hm lo hi want margin
  change expect p (fun k => w (vote (8*m+1) k)) (8*m+1) 0 ≤ _ at h
  rw [terminal] at h
  cases want <;> simp [w,mix] at h ⊢ <;> linarith

end Crypto.Complexity.Factoring.FlatProbe
