module

public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Continued-fraction recovery of an order from a phase sample -/

namespace Crypto.Complexity.Factoring.PeriodRecovery

/-- Enumerate the convergents of a nonnegative rational by Euclidean division. -/
@[expose] public def candidates (a b : ℕ) : List ℚ :=
  let z : ℚ := (a / b : ℕ)
  if h : 0 < b ∧ a % b ≠ 0 then
    z :: (candidates b (a % b)).map (fun q => z + q⁻¹)
  else [z]
termination_by b
decreasing_by exact Nat.mod_lt _ h.1

public theorem length_bound (bits a b : ℕ) (hb : 0 < b) (small : b < 2^bits) :
    (candidates a b).length ≤ 2 * bits := by
  induction bits generalizing a b with
  | zero => simp at small; omega
  | succ k ih =>
    rw [pow_succ] at small
    rw [candidates]
    split
    · rename_i h
      have hm := Nat.mod_lt a hb
      have hp : 0 < a % b := by omega
      simp only [List.length_cons, List.length_map]
      rw [candidates]
      split
      · rename_i h'
        have hr := Nat.mod_lt b hp
        have half : b % (a % b) < 2^k := by
          by_cases hle : a % b ≤ 2^k
          · omega
          · rw [Nat.mod_eq_sub_mod hm.le, Nat.mod_eq_of_lt (by omega)]
            omega
        have inner := ih (a % b) (b % (a % b)) (by omega) half
        simp only [List.length_cons, List.length_map]
        omega
      · simp
    · simp; omega

/-- At most two Euclidean divisions per bit of the phase denominator. -/
public theorem candidates_length (a b : ℕ) (hb : 0 < b) :
    (candidates a b).length ≤ 2 * (b.log2 + 1) :=
  length_bound _ _ _ hb Nat.lt_log2_self

private theorem convergent_mem (a b : ℕ) (hb : 0 < b) (j : ℕ) :
    ((a : ℝ) / b).convergent j ∈ candidates a b := by
  have floor_eq : ⌊(a : ℝ) / b⌋ = (a / b : ℕ) := by
    rw [Int.floor_div_natCast, Int.floor_natCast, Int.natCast_ediv]
  rw [candidates]
  split
  · rename_i h
    cases j with
    | zero => rw [Real.convergent_zero, floor_eq, Int.cast_natCast]; exact List.mem_cons_self
    | succ j =>
      apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      refine ⟨_, convergent_mem b (a % b) (by omega) j, ?_⟩
      rw [Real.convergent_succ, floor_eq, Int.cast_natCast, Int.fract_div_natCast_eq_div_natCast_mod, inv_div]
  · rename_i h
    have hz : a % b = 0 := by omega
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hz
    rw [hk]
    simp [Nat.ne_of_gt hb]
    exact_mod_cast Real.convergent_of_int (ξ := (k : ℤ)) j
termination_by b
decreasing_by exact Nat.mod_lt _ hb

/-- A rounded sample within half a bin of a reduced phase s/r recovers
the denominator r whenever the measurement range Q exceeds r squared. -/
public theorem denominator_mem {c Q s r : ℕ} (hr : 0 < r) (cop : s.Coprime r)
    (wide : r^2 < Q) (near : |(c : ℝ) - Q * ((s : ℝ) / r)| ≤ 1/2) :
    r ∈ (candidates c Q).map Rat.den := by
  let q : ℚ := (s : ℚ) / r
  have den : q.den = r := by
    simpa [q] using Rat.den_div_eq_of_coprime (a := (s : ℤ)) (b := (r : ℤ))
      (by exact_mod_cast hr) (by simpa using cop)
  have hQ : 0 < Q := by omega
  have hQ' : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have castq : (q : ℝ) = (s : ℝ) / r := by simp [q]
  have close : |(c : ℝ) / Q - q| ≤ 1 / (2 * Q) := by
    rw [castq, div_sub' (ne_of_gt hQ'), abs_div, abs_of_pos hQ']
    apply (div_le_iff₀ hQ').2
    convert near using 1
    ring_nf
    field_simp
  have bound : (r : ℝ)^2 < Q := by exact_mod_cast wide
  obtain ⟨j, hj⟩ := Real.exists_rat_eq_convergent (q := q)
    (close.trans_lt (by rw [den]; gcongr))
  exact List.mem_map.mpr ⟨q, hj ▸ convergent_mem c Q hQ j, den⟩

end Crypto.Complexity.Factoring.PeriodRecovery
