module

public import CryptoConsistency.Factoring.BaseSelection
public import CryptoConsistency.Factoring.FourierMatrix

/-! # A bounded-error ideal Fourier trial for every composite -/

namespace Crypto.Complexity.Factoring.IdealFactoring
open Finset BaseSelection ClassicalTrial ModularSpectrum FourierMatrix

/-- Fourier mass returned as a proper factor after choosing the base a. -/
@[expose] public noncomputable def perBase (N Q a : ℕ) : ℝ :=
  ∑ c ∈ (range Q).filter (fun c => (recover N a c Q).isSome), marginal Q c N a

private theorem nonneg (N Q a : ℕ) : 0 ≤ perBase N Q a := by
  unfold perBase marginal
  positivity

/-- Sample log₂ N + 1 fair bits for the base and discard values outside
[0,N). A successful deterministic precheck returns immediately. -/
@[expose] public noncomputable def trial (N : ℕ) : ℝ :=
  let b := N.log2+1
  if (Preprocessing.preprocess N).isSome then 1 else
    (∑ a ∈ range N, perBase N (2^(2*b)) a) / (2^b : ℕ)

private theorem per_unit {N Q : ℕ} [NeZero N] (hN : 1 < N) (wide : N^2 < Q)
    (g : (ZMod N)ˣ) (good : Good g) :
    (2/Real.pi)^2 / (N.log2+1 : ℕ) ≤ perBase N Q (g : ZMod N).val := by
  let a := (g : ZMod N).val
  have cop := ZMod.val_coe_unit_coprime g
  have eq : ZMod.unitOfCoprime a cop = g := by
    ext
    simp [a, ZMod.coe_unitOfCoprime]
  have ord : order N a cop = orderOf g := by rw [order, eq]
  obtain ⟨⟨k, hk⟩, half⟩ := good
  have r : orderOf g = 2*k := by omega
  have bound : orderOf g ≤ N := orderOf_le_card_univ.trans
    ((ZMod.card_units_eq_totient N).le.trans N.totient_le)
  have ex : (2*k)^2 < Q := (Nat.pow_le_pow_left (r ▸ bound) 2).trans_lt wide
  have minus : a^k % N + 1 ≠ N := by
    intro bad
    apply half
    rw [r, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    apply Units.ext
    change (g : ZMod N)^k = -1
    have h : ((a^k : ℕ) : ZMod N) + 1 = 0 := by
      rw [← ZMod.natCast_mod, ← Nat.cast_one, ← Nat.cast_add, bad, ZMod.natCast_self]
    simpa only [Nat.cast_pow, a, ZMod.natCast_zmod_val] using eq_neg_of_add_eq_zero_left h
  apply le_trans _ (factor_probability hN cop (ord.trans r) minus ex)
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  have pos : 0 < 2*k := r ▸ orderOf_pos g
  have logle := (Nat.le_log2 (by omega : N ≠ 0)).mpr ((Nat.log2_self_le pos.ne').trans (r ▸ bound))
  exact_mod_cast Nat.succ_le_succ logle

/-- The lower bound includes random base selection, even and prime-power
inputs, Fourier measurement, and the executable continued-fraction check. -/
public theorem trial_lower {N : ℕ} (hN : 1 < N) (composite : ¬ N.Prime) :
    (2/Real.pi)^2 / (4 * (N.log2+1 : ℕ)^2 : ℝ) ≤ trial N := by
  classical
  let b := N.log2+1
  let R := 2^b
  let Q := 2^(2*b)
  let p := (2/Real.pi)^2
  have pp : 0 ≤ p := sq_nonneg _
  have bp : 0 < (b:ℝ) := by dsimp [b]; positivity
  have Rp : 0 < (R:ℝ) := by dsimp [R]; positivity
  have hR : N < R := Nat.lt_log2_self
  have QR : Q = R^2 := by dsimp [Q,R]; rw [Nat.mul_comm 2, pow_mul]
  have wide : N^2 < Q := QR ▸ Nat.pow_lt_pow_left hR (by decide)
  unfold trial
  cases pre : Preprocessing.preprocess N with
  | some d =>
    simp only [Option.isSome_some, ↓reduceIte]
    have small : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
    have small' : p ≤ 1 := by simpa [p] using pow_le_pow_left₀ (by positivity) small 2
    apply (div_le_one (by positivity)).mpr
    have hb : 1 ≤ (b:ℝ) := by exact_mod_cast Nat.succ_pos N.log2
    change p ≤ 4*(b:ℝ)^2
    nlinarith
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    let : NeZero N := ⟨by omega⟩
    let S := univ.filter (Good (N := N))
    let f := fun g : (ZMod N)ˣ => (g : ZMod N).val
    have subset : S.image f ⊆ range N := by
      intro x hx
      obtain ⟨g, _, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (ZMod.val_lt _)
    have inj : Function.Injective f := fun _ _ h => Units.ext (ZMod.val_injective N h)
    have mass : S.card * (p/b) ≤ ∑ a ∈ range N, perBase N Q a := calc
      _ = ∑ _g ∈ S, p/b := by simp
      _ ≤ ∑ g ∈ S, perBase N Q (f g) := sum_le_sum fun g hg =>
        per_unit hN wide g (mem_filter.mp hg).2
      _ = ∑ a ∈ S.image f, perBase N Q a := (sum_image (f := perBase N Q) inj.injOn).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg subset (fun a _ _ => nonneg N Q a)
    have count : N.totient ≤ 2*S.card := by
      simpa only [← ZMod.card_units_eq_totient N] using good_count hN composite pre
    have cardEq : ((range N).filter (fun s => s.Coprime N)).card = N.totient := by
      rw [Nat.totient_eq_card_coprime]
      congr 1
      exact filter_congr (fun _ _ => Nat.coprime_comm)
    have dens := coprime_phase_count N (by omega)
    rw [cardEq] at dens
    have Rle : R ≤ 2*N := by
      dsimp [R,b]; rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))
    have card : R ≤ 4*b*S.card := by nlinarith only [Rle, dens, Nat.mul_le_mul_left b count,
      show b = N.log2+1 from rfl]
    change p/(4*(b:ℝ)^2) ≤ _ / R
    apply (le_div_iff₀ Rp).2
    apply le_trans _ mass
    have cr : (R:ℝ) ≤ 4*b*S.card := by exact_mod_cast card
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right cr pp, bp]

public theorem trial_le_one {N : ℕ} (pos : 0 < N) : trial N ≤ 1 := by
  unfold trial
  split
  · exact le_rfl
  · let Q := 2^(2*(N.log2+1))
    let : NeZero Q := ⟨by dsimp [Q]; positivity⟩
    have bound (a : ℕ) : perBase N Q a ≤ 1 := by
      rw [← FourierMatrix.total (Q := Q) pos a]
      unfold perBase
      exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun c _ _ => by
        unfold marginal
        positivity
    apply (div_le_one (by positivity)).mpr
    calc
      _ ≤ ∑ _a ∈ range N, (1 : ℝ) := sum_le_sum fun a _ => bound a
      _ = N := by simp
      _ ≤ _ := by exact_mod_cast (Nat.lt_log2_self (n := N)).le

end Crypto.Complexity.Factoring.IdealFactoring
