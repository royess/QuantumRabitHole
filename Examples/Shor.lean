import QuantumRabitHole.Complexity

/-! # Shor factoring, Fourier sampling, and logical gate bounds

The theorem `Shor.native_factoring` verifies the complete oracle-free RAM program.
The separate SQIR gate-count comparison below uses explicit circuit-model hypotheses.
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

open Crypto.Complexity.Factoring

/-- With an ideal Fourier transform, this is the total probability of observing
a bin from which the executable postprocessor returns a verified divisor.
The sum ranges over all successful bins and all modular power register values. -/
theorem ideal_factor_probability {N a Q k : ℕ} (hN : 1 < N) (cop : a.Coprime N)
    (evenOrder : ModularSpectrum.order N a cop = 2*k) (minus : a^k % N + 1 ≠ N)
    (wide : (2*k)^2 < Q) :
    (2/Real.pi)^2 / ((2*k).log2+1 : ℕ) ≤
      ∑ c ∈ (Finset.range Q).filter (fun c => (ClassicalTrial.recover N a c Q).isSome),
        ModularSpectrum.marginal Q c N a :=
  ModularSpectrum.factor_probability hN cop evenOrder minus wide

private theorem amplify_trial {b K : ℕ} (hb : 0 < b) (hK : 0 < K) {p : ℝ} (hi : p ≤ 1)
    (trial : (2/Real.pi)^2 / (K*(b:ℝ)^2) ≤ p) : (1-p)^(8*K*b^2) ≤ 1/3 := by
  let D := 4*K*b^2
  have dp : 0 < (D:ℝ) := by dsimp [D]; positivity
  have angle : (1:ℝ)/2 ≤ 2/Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_le_four]
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) angle 2
  have lower : 1/(D:ℝ) ≤ p := by
    apply le_trans _ trial
    change 1/((4*K*b^2:ℕ):ℝ) ≤ (2/Real.pi)^2/(K*(b:ℝ)^2)
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right sq (show 0 ≤ (K:ℝ)*b^2 by positivity)]
  have hh := geometric (1/(D:ℝ)) (by
    apply (div_le_one dp).mpr
    exact_mod_cast Nat.succ_le_of_lt (by dsimp [D]; positivity : 0 < D)) (2*D)
  have coeff : 1 + ((2*D : ℕ):ℝ)*(1/(D:ℝ)) = 3 := by push_cast; field_simp; ring
  rw [coeff] at hh
  have powle := pow_le_pow_left₀ (sub_nonneg.mpr hi)
    (sub_le_sub_left lower 1) (2*D)
  rw [show 8*K*b^2 = 2*D by dsimp [D]; ring]
  linarith

/-- For every composite input, at most 32 b² independent ideal Fourier
trials suffice, where b is the input bit length. Each trial includes verified
preprocessing and a uniformly sampled base, and every returned divisor is checked. -/
theorem ideal_bounded_error {N : ℕ} (hN : 1 < N) (composite : ¬ N.Prime) :
    (1 - IdealFactoring.trial N)^(32*(N.log2+1)^2) ≤ 1/3 := by
  apply amplify_trial (K := 4) (Nat.succ_pos _) (by decide) (IdealFactoring.trial_le_one (by omega))
  exact IdealFactoring.trial_lower hN composite

/-- Replacing ideal Fourier measurement by adaptive translation probes costs
a factor of two in the number of independent trials. -/
theorem translation_bounded_error {N : ℕ} (hN : 1 < N) (composite : ¬ N.Prime) :
    (1 - TranslationFactoring.trial N)^(64*(N.log2+1)^2) ≤ 1/3 := by
  apply amplify_trial (K := 8) (Nat.succ_pos _) (by decide) (TranslationFactoring.trial_le_one (by omega))
  exact TranslationFactoring.trial_lower hN composite

end Shor

/-- Uniform polynomial-cost preparation of the measured modular-power state,
including native construction and uncomputation of the arithmetic circuit. -/
alias Shor.native_modular_preparation := Crypto.Complexity.Factoring.OrderPreparation.exists_preparation

/-- The RAM decoder returns the same first proper factor as the mathematical
continued-fraction decoder for every phase sample and every base below the modulus. -/
alias Shor.native_recovery := Crypto.Complexity.Factoring.WordRecovery.den_recoverPhase

/-- The native precheck returns only proper factors and covers every
successful precheck assumed by the factoring probability calculation. -/
alias Shor.native_preprocessing := Crypto.Complexity.Factoring.WordPreprocessing.den_preprocess

/-- Each native Fourier probe produces a measured bit and restores its
control, preserving the exact conditional amplitudes of the exponent. -/
alias Shor.native_probe := Crypto.Complexity.Factoring.WordProbe.actsOn_shot
alias Shor.native_probe_branch := Crypto.Complexity.Factoring.WordProbe.shot_branch

/-- For every tested set of frequencies, the native adaptive reader retains
at least half of its ideal Fourier weight on any input superposition. -/
alias Shor.native_readout := Crypto.Complexity.Factoring.WordReadout.success

/-- A uniformly constructible native sampler prepares a modular-power fiber
and reads its exponent from the same bank of qubits. -/
alias Shor.native_phase_sampling := Crypto.Complexity.Factoring.WordPhase.exists_phase

/-- One polynomial clock bounds all branches of the same native program.
On every composite input its halted outputs contain a proper divisor with
probability at least two thirds. -/
alias Shor.native_factoring := Crypto.Complexity.Factoring.ShorProgram.native_factoring

open Crypto Crypto.Complexity Crypto.Complexity.Factoring.ShorProgram in
example : ∃ c : ℕ, (∀ n, program.Uses .empty [n] { time := poly c n }) ∧
    ∀ N, 1 < N → ¬ N.Prime → 2/3 ≤ success program N (poly c N.log2) :=
  Shor.native_factoring
