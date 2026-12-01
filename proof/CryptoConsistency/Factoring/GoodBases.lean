module

public import Mathlib.GroupTheory.Exponent
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! # Counting useful half-order powers in a product of unit groups -/

namespace Crypto.Complexity.Factoring.GoodBases
open Finset

variable {G A B : Type*} [CommGroup G] [Group A] [Group B] [Fintype G]

/-- A power that squares to one and differs from one is exactly the power at
half the true order. The exponent of the ambient group is only a proof device. -/
private theorem half_order {g : G} {m : ℕ} (unit : g^(2*m) = 1) (diff : g^m ≠ 1) :
    ∃ k, orderOf g = 2*k ∧ g^k = g^m := by
  let r := orderOf g
  have hr : 0 < r := orderOf_pos _
  have h := orderOf_dvd_of_pow_eq_one unit
  have hd : ¬ r ∣ m := fun hm => diff (orderOf_dvd_iff_pow_eq_one.mp hm)
  obtain ⟨d, he⟩ := h
  change 2*m = r*d at he
  have odd : Odd d := by
    by_contra! no
    obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp no
    apply hd
    exact ⟨t, by rw [ht, Nat.mul_add] at he; omega⟩
  obtain ⟨t, ht⟩ := odd
  rw [ht, mul_add, mul_one] at he
  have eq : 2*m = 2*(r*t)+r := by nlinarith only [he]
  have heven : r = 2*(r/2) := by omega
  refine ⟨r/2, heven, ?_⟩
  have hm : m = r*t+r/2 := by omega
  rw [hm, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]

open Classical in
/-- In a finite abelian group with a product decomposition, at least half
the elements have even order and a half-order power different from the
designated involution, provided both its components are nonidentity. -/
public theorem count (e : G ≃* A × B) (z : G) (zsq : z^2 = 1)
    (left : (e z).1 ≠ 1) (right : (e z).2 ≠ 1) :
    let good := fun g : G => Even (orderOf g) ∧ g^(orderOf g / 2) ≠ z
    Fintype.card G ≤ 2 * (univ.filter good).card := by
  classical
  let E := Monoid.exponent G
  have ep : 0 < E := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  have nz : z ≠ 1 := by rintro rfl; simp at left
  have two : 2 ∣ E := (orderOf_eq_prime zsq nz) ▸ Monoid.order_dvd_exponent z
  obtain ⟨m, hm⟩ := two
  have small : m < E := by omega
  obtain ⟨g, hg⟩ := Monoid.exponent_min m (by omega) small
  have witness : ∃ w : G, w^m ≠ 1 ∧ w^m ≠ z := by
    by_cases h : g^m = z
    · let w := e.symm ((e g).1, 1)
      have hw : e (w^m) = ((e z).1, 1) := by
        have ez := congrArg Prod.fst (congrArg e h)
        simp [map_pow] at ez
        simp [w, map_pow, ez]
      refine ⟨w, ?_, ?_⟩
      · intro eq
        rw [eq, map_one] at hw
        exact left (congrArg Prod.fst hw.symm)
      · intro eq
        rw [eq] at hw
        exact right (congrArg Prod.snd hw)
    · exact ⟨g, hg, h⟩
  obtain ⟨w, w1, wz⟩ := witness
  let P := fun x : G => x^m ≠ 1 ∧ x^m ≠ z
  have inj : (univ.filter (fun x => ¬ P x)).card ≤ (univ.filter P).card := by
    apply card_le_card_of_injOn (fun x => w*x)
    · intro x hx
      have bad := (mem_filter.mp hx).2
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      change (w*x)^m ≠ 1 ∧ (w*x)^m ≠ z
      rw [mul_pow]
      by_cases h1 : x^m = 1
      · simpa [h1] using And.intro w1 wz
      · have hz : x^m = z := by by_contra h; exact bad ⟨h1, h⟩
        rw [hz]
        constructor
        · intro eq
          have := congrArg (· * z) eq
          rw [mul_assoc, ← sq, zsq, mul_one, one_mul] at this
          exact wz this
        · intro eq
          exact w1 (mul_right_cancel (eq.trans (one_mul z).symm))
    · exact (mul_right_injective w).injOn
  have total := univ.card_filter_add_card_filter_not P
  rw [card_univ] at total
  have embed : (univ.filter P).card ≤
      (univ.filter fun x : G => Even (orderOf x) ∧ x^(orderOf x/2) ≠ z).card := by
    apply card_le_card
    intro x hx
    obtain ⟨h1, hz⟩ := (mem_filter.mp hx).2
    obtain ⟨k, r, root⟩ := half_order (g := x) (m := m)
      (by rw [← hm]; exact Monoid.pow_exponent_eq_one x) h1
    exact mem_filter.mpr ⟨mem_univ _, by simpa [r, root] using hz⟩
  omega

end Crypto.Complexity.Factoring.GoodBases
