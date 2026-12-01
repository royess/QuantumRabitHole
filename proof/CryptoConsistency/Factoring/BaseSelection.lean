module

public import CryptoConsistency.Factoring.GoodBases
public import CryptoConsistency.Factoring.Preprocessing
public import Mathlib.Data.ZMod.Basic

/-! # Uniform base selection for the quantum branch -/

namespace Crypto.Complexity.Factoring.BaseSelection
open Finset

/-- The precise condition on a unit required by the Fourier success bound. -/
@[expose] public def Good {N : ℕ} (g : (ZMod N)ˣ) : Prop :=
  Even (orderOf g) ∧ g^(orderOf g/2) ≠ -1

open Classical in
private theorem product_count {m n : ℕ} (hm : 2 < m) (hn : 2 < n) (cop : m.Coprime n) :
    letI : NeZero (m*n) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
    Fintype.card (ZMod (m*n))ˣ ≤ 2 * (univ.filter (Good (N := m*n))).card := by
  let : NeZero (m*n) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  let e := (Units.mapEquiv (ZMod.chineseRemainder cop).toMulEquiv).trans .prodUnits
  have image : e (-1) = (-1, -1) := by
    apply Prod.ext <;> apply Units.ext
    · change ((ZMod.chineseRemainder cop) (-1)).1 = _
      simp
    · change ((ZMod.chineseRemainder cop) (-1)).2 = _
      simp
  have h := GoodBases.count e (-1) (by simp)
  refine (h ?_ ?_).trans ?_
  · rw [image]
    intro eq
    have bad : (-1 : ZMod m) = 1 := congrArg Units.val eq
    have := ZMod.neg_one_eq_one_iff.mp bad
    omega
  · rw [image]
    intro eq
    have bad : (-1 : ZMod n) = 1 := congrArg Units.val eq
    have := ZMod.neg_one_eq_one_iff.mp bad
    omega

  · apply Nat.mul_le_mul_left
    apply card_le_card
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact hx

open Classical in
private theorem transfer {m n N : ℕ} [NeZero N] (hm : 2 < m) (hn : 2 < n)
    (cop : m.Coprime n) (eq : m*n = N) :
    Fintype.card (ZMod N)ˣ ≤ 2 * (univ.filter (Good (N := N))).card := by
  subst N
  exact product_count hm hn cop

private theorem odd_gt_two {n : ℕ} (odd : Odd n) (ne : n ≠ 1) : 2 < n := by
  obtain ⟨k, hk⟩ := odd
  omega

open Classical in
/-- On every composite that survives deterministic preprocessing, at least
half of the units have an even order and a useful half-order power. -/
public theorem good_count {N : ℕ} [NeZero N] (hN : 1 < N) (comp : ¬ N.Prime)
    (rest : Preprocessing.preprocess N = none) :
    Fintype.card (ZMod N)ˣ ≤ 2 * (univ.filter (Good (N := N))).card := by
  obtain ⟨odd, two⟩ := Preprocessing.residual hN comp rest
  obtain ⟨p, hp, dvd⟩ := N.exists_prime_and_dvd (by omega)
  let m := p ^ N.factorization p
  let n := N / m
  have pos : 0 < N.factorization p := hp.factorization_pos_of_dvd (by omega) dvd
  have dm : m ∣ N := N.ordProj_dvd p
  have prod : m*n = N := Nat.mul_div_cancel' dm
  have mpos : 0 < m := pow_pos hp.pos _
  have noneq : n ≠ 1 := by
    intro eq
    have bad : IsPrimePow N := ⟨p, _, Nat.prime_iff.mp hp, pos, by simpa [eq] using prod⟩
    exact (Nat.not_isPrimePow_iff_nontrivial_of_two_le hN).mpr two bad
  have mlarge : 2 < m := by
    have lower : 1 < m := Nat.one_lt_pow pos.ne' hp.one_lt
    have := odd.of_dvd_nat dm
    rw [Nat.odd_iff] at this
    omega
  have nlarge : 2 < n := odd_gt_two (odd.of_dvd_nat (Nat.div_dvd_of_dvd dm)) noneq
  have cop : m.Coprime n := (Nat.coprime_ordCompl hp (by omega : N ≠ 0)).pow_left _
  exact transfer mlarge nlarge cop prod

end Crypto.Complexity.Factoring.BaseSelection
