import QuantumRabitHole

/-! # Shor factoring in the SQIR logical gate model

The per-trial polynomial is the right hand side of SQIR's `ugcount_shor_circuit`.
The failure premise of `bounded_error_cost` is the independent-trial bound proved
for odd composites with at least two distinct prime factors in SQIR's Main.v.
These external circuit facts are explicit premises when applying the analysis to
an implementation. Costs here count quantum gates and exclude classical work.
Reference: https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f/examples/shor
-/

namespace Shor
open Crypto

/-- A nontrivial square root of unity splits the modulus by Euclid's algorithm.
Here x is the half-order power, and the divisibility hypotheses express the
square-root condition and exclusion of the residues +1 and -1. -/
theorem extract_factor {N x : ℕ} (pos : 0 < N)
    (root : N ∣ (x - 1) * (x + 1)) (plus : ¬ N ∣ x - 1) (minus : ¬ N ∣ x + 1) :
    let d := N.gcd (x - 1)
    1 < d ∧ d < N ∧ d ∣ N := by
  dsimp
  have hd := Nat.gcd_dvd_left N (x - 1)
  have hp := Nat.gcd_pos_of_pos_left (x - 1) pos
  have ne : N.gcd (x - 1) ≠ 1 := fun h => minus ((show N.Coprime (x - 1) from h).dvd_of_dvd_mul_left root)
  have small := Nat.le_of_dvd pos hd
  have strict : N.gcd (x - 1) ≠ N := fun h => plus (h ▸ Nat.gcd_dvd_right N (x - 1))
  exact ⟨by omega, by omega, hd⟩

/-- Given a good even period 2k, the half-period power yields a proper divisor. -/
theorem factor_of_even_period {N a k : ℕ} (pos : 0 < N) (base : 0 < a)
    (period : a ^ (k * 2) ≡ 1 [MOD N])
    (plus : ¬ N ∣ a ^ k - 1) (minus : ¬ N ∣ a ^ k + 1) :
    let d := N.gcd (a ^ k - 1)
    1 < d ∧ d < N ∧ d ∣ N := by
  apply extract_factor pos _ plus minus
  rw [pow_mul] at period
  have hx : 0 < a ^ k := pow_pos base _
  have h := period.symm.dvd'
  have eq : (a ^ k - 1) * (a ^ k + 1) = (a ^ k) ^ 2 - 1 := by
    obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hx)
    rw [hv, Nat.succ_sub_one]
    have : (v + 1) ^ 2 = v * (v + 1 + 1) + 1 := by ring
    change v * (v + 1 + 1) = (v + 1) ^ 2 - 1
    rw [this, Nat.add_sub_cancel]
  rwa [eq]

example : 1 < Nat.gcd 15 (2 ^ 2 - 1) ∧ Nat.gcd 15 (2 ^ 2 - 1) < 15 ∧
    Nat.gcd 15 (2 ^ 2 - 1) ∣ 15 :=
  factor_of_even_period (a := 2) (k := 2) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Published logical-gate budget for one order-finding circuit. -/
def trialBudget (N : ℕ) : ℕ :=
  let n := (2 * N).log2
  let m := (2 * N ^ 2).log2
  (212 * n ^ 2 + 975 * n + 1031) * m + 4 * m + m ^ 2

theorem trial_cubic {N : ℕ} (pos : 0 < N) : trialBudget N ≤ 4448 * bitLen N ^ 3 := by
  let n := bitLen N
  have hn : 1 ≤ n := by simp [n, bitLen]
  have h := Nat.lt_log2_self (n := N)
  have hm : (2 * N ^ 2).log2 ≤ 2 * n := by
    have hpow : 2 * N ^ 2 < 2 ^ (2 * n + 1) := by
      rw [pow_succ 2 (2 * n), Nat.mul_comm 2 n, pow_mul]
      change N < 2 ^ n at h
      nlinarith [Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)]
    have := (Nat.log2_lt (by positivity : 2 * N ^ 2 ≠ 0)).2 hpow
    omega
  unfold trialBudget
  rw [Nat.log2_two_mul (by omega)]
  change (212 * n ^ 2 + 975 * n + 1031) * _ + _ + _ ≤ 4448 * n ^ 3
  have h2 : n ≤ n ^ 2 := by nlinarith
  have h3 : n ^ 2 ≤ n ^ 3 := by nlinarith [Nat.mul_le_mul_right n h2]
  calc
    _ ≤ (212 * n ^ 2 + 975 * n + 1031) * (2 * n) + 4 * (2 * n) + (2 * n) ^ 2 := by gcongr
    _ ≤ _ := by nlinarith

private theorem geometric (p : ℝ) (hp' : p ≤ 1) (t : ℕ) :
    (1 + t * p) * (1 - p) ^ t ≤ 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ, pow_succ]
    have h : 0 ≤ (1 - p) ^ t := pow_nonneg (by linarith) _
    nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ (t : ℝ) + 1) (sq_nonneg p)) h]

/-- With per-trial success at least 1/(K n⁴), 2 K n⁴ independent trials
suffice for error at most one third and use at most 8896 K n⁷ quantum gates.
The inverse-polynomial failure estimate and the circuit cost enter separately. -/
theorem bounded_error_cost {N K gates : ℕ} (pos : 0 < N) (hk : 0 < K)
    (cost : gates ≤ trialBudget N) (failure : ℕ → ℝ)
    (trials : ∀ t, failure t ≤ (1 - 1 / (K * bitLen N ^ 4 : ℕ)) ^ t) :
    let n := bitLen N
    let t := 2 * (K * n ^ 4)
    failure t ≤ 1 / 3 ∧ t * gates ≤ 8896 * K * n ^ 7 := by
  let D := K * bitLen N ^ 4
  have hn : 0 < bitLen N := by simp [bitLen]
  have hd : 0 < D := by dsimp [D]; positivity
  have hd' : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have p_le : 1 / (D : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hd'
  have h := geometric (1 / D) p_le (2 * D)
  have coeff : 1 + ((2 * D : ℕ) : ℝ) * (1 / D) = 3 := by push_cast; field_simp; ring
  rw [coeff] at h
  constructor
  · linarith [trials (2 * D)]
  · calc
      _ ≤ 2 * D * (4448 * bitLen N ^ 3) := Nat.mul_le_mul_left _ (cost.trans (trial_cubic pos))
      _ = _ := by dsimp [D]; ring

end Shor
