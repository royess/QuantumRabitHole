module

public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! # Probability of a reduced phase label for order finding -/

namespace Crypto.Complexity.Factoring
open Finset

private theorem ratio_product (S : Finset ℕ) (large : ∀ x ∈ S, 2 ≤ x) :
    (∏ x ∈ S, x) ≤ (S.card + 1) * ∏ x ∈ S, (x-1) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S lt ih =>
    have fresh : a ∉ S := fun h => (lt a h).false
    have ha := large a (mem_insert_self ..)
    have hs : ∀ x ∈ S, 2 ≤ x := fun x hx => large x (mem_insert_of_mem hx)
    have sub : S ⊆ Ico 2 a := fun x hx => mem_Ico.mpr ⟨hs x hx, lt x hx⟩
    have card := card_le_card sub
    rw [Nat.card_Ico] at card
    simp only [prod_insert fresh, card_insert_of_notMem fresh]
    calc
      _ ≤ a * ((S.card+1) * ∏ x ∈ S, (x-1)) := Nat.mul_le_mul_left a (ih hs)
      _ = (a * (S.card+1)) * ∏ x ∈ S, (x-1) := (Nat.mul_assoc ..).symm
      _ ≤ ((S.card+1+1)*(a-1)) * ∏ x ∈ S, (x-1) := by
        apply Nat.mul_le_mul_right
        have h : a = a-1+1 := by omega
        nlinarith only [h, show S.card+1 ≤ a-1 by omega,
          congrArg (· * (S.card+1)) h]
      _ = _ := Nat.mul_assoc ..

/-- Among the r equally likely phase labels, at least one in log₂(r)+1
has numerator coprime to r. -/
public theorem coprime_phase_count (r : ℕ) (pos : 0 < r) :
    r ≤ (r.log2+1) * ((range r).filter (fun s => s.Coprime r)).card := by
  let S := r.primeFactors
  have primes (x) (hx : x ∈ S) : 2 ≤ x := (Nat.prime_of_mem_primeFactors hx).two_le
  have k : S.card ≤ r.log2 := by
    apply (Nat.le_log2 (by omega)).2
    calc
      2^S.card = ∏ _x ∈ S, 2 := by simp
      _ ≤ ∏ x ∈ S, x := prod_le_prod primes
      _ ≤ r := Nat.le_of_dvd pos (Nat.prod_primeFactors_dvd r)
  have nz : 0 < ∏ x ∈ S, (x-1) := prod_pos fun x hx => by have := primes x hx; omega
  have ht := Nat.totient_mul_prod_primeFactors r
  have h := Nat.mul_le_mul_left r.totient (ratio_product S primes)
  change r.totient * (∏ x ∈ S, x) = _ at ht
  rw [ht, ← Nat.mul_assoc] at h
  have bound := Nat.le_of_mul_le_mul_right h nz
  have eq : (range r).filter (fun s => s.Coprime r) = (range r).filter (r.Coprime ·) :=
    filter_congr fun _ _ => Nat.coprime_comm
  rw [eq, ← Nat.totient_eq_card_coprime, Nat.mul_comm]
  exact bound.trans (Nat.mul_le_mul_left _ (by omega))

end Crypto.Complexity.Factoring
