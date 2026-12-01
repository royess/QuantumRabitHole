module

public import CryptoConsistency.Factoring.OrderSpectrum
public import CryptoConsistency.Factoring.ClassicalTrial
public import CryptoConsistency.Factoring.CoprimePhase

/-! # Single-trial factor probability for the ideal Fourier transform -/

namespace Crypto.Complexity.Factoring.IdealTrial
open Finset OrderSpectrum FourierSampling ClassicalTrial

/-- Closest measurement bin to the phase s/r, rounding ties upwards. -/
public def nearest (Q r s : ℕ) := (Q*s + r/2)/r

private theorem distance (Q r s : ℕ) (hr : 0 < r) :
    |(nearest Q r s : ℝ) - Q * ((s : ℝ)/r)| ≤ 1/2 := by
  have rem := Nat.mod_lt (Q*s + r/2) hr
  have eq := Nat.mod_add_div (Q*s + r/2) r
  change _ + r * nearest Q r s = _ at eq
  have lower : 2*(Q*s) ≤ 2*(r*nearest Q r s) + r := by omega
  have upper : 2*(r*nearest Q r s) ≤ 2*(Q*s) + r := by omega
  have rpos : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [abs_le]
  constructor <;> field_simp <;> nlinarith [show (2:ℝ)*(Q*s) ≤ 2*(r*nearest Q r s) + r by exact_mod_cast lower,
    show (2:ℝ)*(r*nearest Q r s) ≤ 2*(Q*s)+r by exact_mod_cast upper]

private theorem nearest_lt {Q r s : ℕ} (hs : s < r) (wide : r^2 < Q) :
    nearest Q r s < Q := by
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).2
  have large : r/2 < Q := by nlinarith [Nat.div_le_self r 2, Nat.one_le_iff_ne_zero.mpr (by omega : r ≠ 0)]
  have := Nat.mul_le_mul_left Q (show s+1 ≤ r by omega)
  rw [Nat.mul_add_one] at this
  omega

private theorem inject {Q r : ℕ} (hr : 0 < r) (wide : r^2 < Q) :
    Function.Injective (nearest Q r) := by
  have sep : r ≤ Q := by nlinarith
  have strict : StrictMono (nearest Q r) := by
    apply strictMono_nat_of_lt_succ
    intro s
    unfold nearest
    rw [Nat.mul_succ]
    have h : Q*s + r/2 + r ≤ Q*s + Q + r/2 := by omega
    have bound := Nat.div_le_div_right (c := r) h
    rw [Nat.add_div_right _ hr] at bound
    omega
  exact strict.injective

/-- Total ideal Fourier probability of bins whose postprocessing returns a factor. -/
@[expose] public noncomputable def success (N a Q r : ℕ) : ℝ :=
  ∑ c ∈ (range Q).filter (fun c => (recover N a c Q).isSome), binWeight Q c r

public theorem success_lower {N a Q k : ℕ} (hN : 1 < N) (hk : 0 < k)
    (period : a^(2*k) ≡ 1 [MOD N])
    (plus : a^k % N ≠ 1) (minus : a^k % N + 1 ≠ N)
    (wide : (2*k)^2 < Q) :
    (2/Real.pi)^2 / ((2*k).log2+1 : ℕ) ≤ success N a Q (2*k) := by
  let r := 2*k
  have hr : 0 < r := by dsimp [r]; omega
  have hQ : 0 < Q := by omega
  let S := (range r).filter (fun s => s.Coprime r)
  let T := (range Q).filter (fun c => (recover N a c Q).isSome)
  have subset : S.image (nearest Q r) ⊆ T := by
    intro c hc
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hc
    obtain ⟨hs, cop⟩ := mem_filter.mp hs
    have near := distance Q r s hr
    obtain ⟨d, hd, _⟩ := recover_even hN hk period plus minus cop wide near
    exact mem_filter.mpr ⟨mem_range.mpr (nearest_lt (mem_range.mp hs) wide), by simp [hd]⟩
  let p := (2/Real.pi)^2
  have density := coprime_phase_count r hr
  have hd : (r:ℝ) ≤ (r.log2+1 : ℕ) * (S.card:ℝ) := by exact_mod_cast density
  have pp : 0 ≤ p := sq_nonneg _
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr
  have lp : 0 < ((r.log2+1 : ℕ):ℝ) := by positivity
  calc
    p / ((r.log2+1:ℕ):ℝ) ≤ S.card * (p/r) := by
      rw [mul_div_assoc', div_le_div_iff₀ lp rp]
      nlinarith only [mul_le_mul_of_nonneg_right hd pp]
    _ = ∑ _s ∈ S, p/r := by simp
    _ ≤ ∑ s ∈ S, binWeight Q (nearest Q r s) r := by
      apply sum_le_sum
      intro s _
      exact (div_le_div_of_nonneg_right (nearest_weight hQ (distance Q r s hr)) rp.le).trans
        (binWeight_lower hQ hr _ _)
    _ = ∑ c ∈ S.image (nearest Q r), binWeight Q c r := (sum_image (f := fun c => binWeight Q c r) (inject hr wide).injOn).symm
    _ ≤ success N a Q r := sum_le_sum_of_subset_of_nonneg subset fun c _ _ => by
      unfold binWeight
      positivity

end Crypto.Complexity.Factoring.IdealTrial
