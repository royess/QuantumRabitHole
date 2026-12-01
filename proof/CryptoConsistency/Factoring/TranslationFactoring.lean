module

public import CryptoConsistency.Factoring.IdealFactoring
public import CryptoConsistency.Factoring.FrequencyMeasurement
public import CryptoConsistency.Factoring.ProbeCircuit

/-! # Factoring by finite-gate frequency readout -/

namespace Crypto.Complexity.Factoring.TranslationFactoring
open Finset FourierMatrix FrequencyMeasurement ClassicalTrial

/-- Sum the readout probabilities over the unobserved modular power output.
The measured outcome alone is fed to the same continued-fraction decoder. -/
public noncomputable def perBase (N m a : ℕ) : ℝ :=
  ∑ y ∈ range N, measure m (fun c => (recover N a c (2^m)).isSome) m 0 0 (input (2^m) N a y)

private theorem sum_val {Q : ℕ} [NeZero Q] (f : ℕ → ℝ) :
    ∑ j : ZMod Q, f j.val = ∑ i ∈ range Q, f i := by
  cases Q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact Fin.sum_univ_eq_sum_range f _

public theorem perBase_lower (N m a : ℕ) (hm : 0 < m) :
    IdealFactoring.perBase N (2^m) a / 2 ≤ perBase N m a := by
  let Q := 2^m
  let ok := fun c => (recover N a c Q).isSome
  have h (y : ℕ) := success m hm ok (input Q N a y)
  have slice (y : ℕ) : (∑ c ∈ (range Q).filter (fun c => ok c), ‖output Q c N a y‖^2)/2 ≤
      measure m ok m 0 0 (input Q N a y) := by
    apply le_trans _ (h y)
    apply le_of_eq
    congr 1
    rw [sum_filter]
    rw [← sum_val]
    apply sum_congr rfl
    intro j _
    rw [output_weight, ZMod.natCast_zmod_val]
  change (∑ c ∈ (range Q).filter (fun c => ok c), ModularSpectrum.marginal Q c N a)/2 ≤ _
  simp_rw [← born_marginal]
  rw [sum_comm, sum_div]
  exact sum_le_sum fun y _ => slice y

public theorem perBase_le_one (N m a : ℕ) (hN : 0 < N) : perBase N m a ≤ 1 := by
  let Q := 2^m
  calc
    _ ≤ ∑ y ∈ range N, ∑ j, ‖input Q N a y j‖^2 :=
      sum_le_sum fun y _ => measure_le_mass ..
    _ = ∑ y ∈ range N, ∑ c ∈ range Q, ‖output Q c N a y‖^2 := by
      apply sum_congr rfl
      intro y _
      rw [← sum_val]
      simp only [output_weight, ZMod.natCast_zmod_val, ← sum_div, parseval]
      simp [Q]
    _ = 1 := by rw [sum_comm]; simp_rw [born_marginal]; exact total hN a

/-- The base is sampled with b fair bits and the exponent uses 2b qubits. -/
public noncomputable def trial (N : ℕ) : ℝ :=
  let b := N.log2+1
  if (Preprocessing.preprocess N).isSome then 1 else
    (∑ a ∈ range N, perBase N (2*b) a) / (2^b : ℕ)

public theorem trial_lower {N : ℕ} (hN : 1 < N) (comp : ¬ N.Prime) :
    (2/Real.pi)^2 / (8*(N.log2+1 : ℕ)^2 : ℝ) ≤ trial N := by
  have ideal := IdealFactoring.trial_lower hN comp
  have half : IdealFactoring.trial N / 2 ≤ trial N := by
    unfold IdealFactoring.trial trial
    split
    · norm_num
    · rw [div_right_comm, sum_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact sum_le_sum fun a _ => perBase_lower N _ a (by positivity)
  apply le_trans _ half
  convert div_le_div_of_nonneg_right ideal (by norm_num : 0 ≤ (2:ℝ)) using 1
  ring

public theorem trial_le_one {N : ℕ} (hN : 0 < N) : trial N ≤ 1 := by
  unfold trial
  split
  · exact le_rfl
  · apply (div_le_one (by positivity)).mpr
    calc
      _ ≤ ∑ _a ∈ range N, (1 : ℝ) := sum_le_sum fun a _ => perBase_le_one N _ a hN
      _ = N := by simp
      _ ≤ _ := by exact_mod_cast (Nat.lt_log2_self (n := N)).le

/-- With m exponent bits, a depth-(log₂ m + 2) majority tree at each bit
contains 3^(log₂ m + 2) probe circuits. This bound counts every H, S,
CNOT, and Toffoli gate in the readout for any choice of quadratures. -/
public theorem readout_gates (m : ℕ) (hm : 0 < m) (axis : ℕ → ℕ → FrequencyDecoder.Axis) :
    (∑ k ∈ range m, ∑ i ∈ range (3^(m.log2+2)),
      (ProbeCircuit.circuit (m-1-k) (k+1) (axis k i)).gates.length) ≤ 54*m^4 := by
  have per (k : ℕ) (hk : k ∈ range m) (i : ℕ) :
      (ProbeCircuit.circuit (m-1-k) (k+1) (axis k i)).gates.length ≤ 6*m := by
    exact (ProbeCircuit.gates_length ..).trans (by have := mem_range.mp hk; omega)
  calc
    _ ≤ ∑ k ∈ range m, ∑ _i ∈ range (3^(m.log2+2)), 6*m :=
      sum_le_sum fun k hk => sum_le_sum fun i _ => per k hk i
    _ = m * (3^(m.log2+2) * (6*m)) := by simp
    _ ≤ m * (9*m^2 * (6*m)) := by gcongr; exact RepeatedProbe.shot_count m hm
    _ = _ := by ring

end Crypto.Complexity.Factoring.TranslationFactoring
