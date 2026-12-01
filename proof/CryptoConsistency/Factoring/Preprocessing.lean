module

public import CryptoConsistency.Factoring.ClassicalTrial
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! # Deterministic preprocessing of even inputs and perfect powers -/

namespace Crypto.Complexity.Factoring.Preprocessing
open ClassicalTrial

/-- Binary search on an inclusive interval, using at most one comparison
of a power per level. The upper midpoint ensures progress in both branches. -/
private def search (N e : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | t+1, lo, hi =>
    let mid := (lo+hi+1)/2
    if mid^e ≤ N then search N e t mid hi else search N e t lo (mid-1)

private theorem search_floor {N e : ℕ} (he : 0 < e)
    (t lo hi : ℕ) (hl : lo ≤ Nat.nthRoot e N) (hh : Nat.nthRoot e N ≤ hi) (width : hi-lo < 2^t) :
    search N e t lo hi = Nat.nthRoot e N := by
  induction t generalizing lo hi with
  | zero => simp only [pow_zero] at width; simp only [search]; omega
  | succ t ih =>
    rw [pow_succ] at width
    simp only [search]
    split
    · rename_i cmp
      rw [← Nat.le_nthRoot_iff he.ne'] at cmp
      exact ih _ _ cmp hh (by omega)
    · rename_i cmp
      rw [← Nat.le_nthRoot_iff he.ne'] at cmp
      exact ih _ _ hl (by omega) (by omega)

/-- Tests at most log₂ N exponents. Each root search consumes at most
log₂ N + 1 comparisons; all candidate divisors are verified by divisibility. -/
public def preprocess (N : ℕ) : Option ℕ :=
  if 2 < N ∧ 2 ∣ N then some 2 else
    (((List.range (N.log2-1)).map (·+2)).map (fun e => search N e (N.log2+1) 0 N)).find?
      (fun d => decide (divisor N d))

public theorem sound {N d : ℕ} (h : preprocess N = some d) : divisor N d := by
  unfold preprocess at h
  split at h
  · obtain rfl := Option.some.inj h
    exact ⟨by decide, by tauto, by tauto⟩
  · simpa using List.find?_some h

/-- Any successful precheck is either the even shortcut or a proper
integer root at exponent between two and the binary logarithm. -/
public theorem witness {N d : ℕ} (h : preprocess N = some d) :
    (d=2 ∧ divisor N 2) ∨ ∃ e, 2≤e ∧ e≤N.log2 ∧ d=Nat.nthRoot e N ∧ divisor N d := by
  have valid := sound h
  unfold preprocess at h
  split at h
  · obtain rfl := Option.some.inj h
    exact Or.inl ⟨rfl,valid⟩
  · obtain ⟨e,mem,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    have lt := List.mem_range.mp hj
    have pos : 0<j+2 := by omega
    have small : Nat.nthRoot (j+2) N ≤ N :=
      (Nat.le_self_pow pos.ne' _).trans (Nat.pow_nthRoot_le (.inl pos.ne'))
    exact Or.inr ⟨j+2,by omega,by omega,search_floor pos _ _ _ (Nat.zero_le _) small
      (by simpa using Nat.lt_log2_self (n := N)),valid⟩

private theorem perfect_power {x e N : ℕ} (hx : 2 ≤ x) (he : 2 ≤ e) (eq : x^e = N) :
    ∃ d, preprocess N = some d := by
  have large : x < N := by
    calc
      x = x^1 := (pow_one _).symm
      _ < x^e := Nat.pow_lt_pow_right (by omega) (by omega)
      _ = N := eq
  have hd : divisor N x := ⟨by omega, large, eq ▸ dvd_pow_self x (by omega)⟩
  have heN : e ≤ N.log2 := (Nat.le_log2 (by omega)).mpr (eq ▸ Nat.pow_le_pow_left hx e)
  have rt : Nat.nthRoot e N = x := eq ▸ Nat.nthRoot_pow (by omega) x
  have found := search_floor (by omega : 0 < e) (N.log2+1) 0 N (Nat.zero_le _) (rt ▸ large.le)
    (by simpa using Nat.lt_log2_self (n := N))
  rw [rt] at found
  cases h : preprocess N with
  | some d => exact ⟨_, rfl⟩
  | none =>
    unfold preprocess at h
    split at h
    · contradiction
    · have member : e ∈ (List.range (N.log2-1)).map (·+2) := by
        exact List.mem_map.mpr ⟨e-2, List.mem_range.mpr (by omega), by omega⟩
      have bad := List.find?_eq_none.mp h x (List.mem_map.mpr ⟨e, member, found⟩)
      simp [hd] at bad

/-- Any composite left for the quantum branch is odd and has at least two
distinct prime divisors. This includes composites with repeated prime factors. -/
public theorem residual {N : ℕ} (hN : 1 < N) (composite : ¬ N.Prime)
    (none : preprocess N = Option.none) :
    Odd N ∧ N.primeFactors.Nontrivial := by
  constructor
  · by_contra! even
    have large : 2 < N := by
      by_contra! h
      exact composite ((by omega : N = 2) ▸ Nat.prime_two)
    simp [preprocess, large, (Nat.not_odd_iff_even.mp even).two_dvd] at none
  · apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le hN).mp
    rintro ⟨p, e, prime, pos, eq⟩
    have hp := Nat.prime_iff.mpr prime
    have he : 2 ≤ e := by
      by_contra! h
      have : e = 1 := by omega
      simp [this] at eq
      exact composite (eq ▸ hp)
    obtain ⟨d, hd⟩ := perfect_power hp.two_le he eq
    rw [none] at hd
    contradiction

end Crypto.Complexity.Factoring.Preprocessing
