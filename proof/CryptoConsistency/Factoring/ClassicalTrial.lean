module

public import CryptoConsistency.Factoring.PeriodRecovery
import Mathlib.Tactic.Ring

/-! # Classical factor recovery from a measured phase -/

namespace Crypto.Complexity.Factoring.ClassicalTrial
open PeriodRecovery

/-- Binary powering reduces after every multiplication, including the initial
square. The exponent loses one bit at each recursive call. -/
public def power (a k N : ℕ) : ℕ :=
  if h : k = 0 then 1 % N else
    let t := power a (k/2) N
    let u := t*t % N
    if k % 2 = 0 then u else (a % N) * u % N
termination_by k
decreasing_by all_goals omega

public theorem power_eq (a k N : ℕ) : power a k N = a^k % N := by
  rw [power]
  split
  · simp_all
  · rename_i h
    simp only [power_eq a (k/2) N, Nat.mod_mul_mod, Nat.mul_mod_mod]
    have double : a^(k/2) * a^(k/2) = a^(k/2+k/2) := (pow_add ..).symm
    rw [double]
    split
    · congr 2; omega
    · rw [← pow_succ']
      congr 2; omega
termination_by k
decreasing_by all_goals omega

@[expose] public def divisor (N d : ℕ) : Prop := 1 < d ∧ d < N ∧ d ∣ N

public instance (N d : ℕ) : Decidable (divisor N d) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Test all candidate half-period powers and return the first proper factor. -/
@[expose] public def recover (N a c Q : ℕ) : Option ℕ :=
  ((candidates c Q).map (fun q => N.gcd (power a (q.den/2) N - 1))).find?
    (fun d => decide (divisor N d))

public theorem recover_sound {N a c Q d : ℕ} (h : recover N a c Q = some d) : divisor N d := by
  simpa using List.find?_some h

private theorem gcd_proper {N x : ℕ} (pos : 0 < N)
    (root : N ∣ (x-1)*(x+1)) (plus : ¬ N ∣ x-1) (minus : ¬ N ∣ x+1) :
    divisor N (N.gcd (x-1)) := by
  have hd := Nat.gcd_dvd_left N (x-1)
  have hp := Nat.gcd_pos_of_pos_left (x-1) pos
  have ne : N.gcd (x-1) ≠ 1 := fun h => minus ((show N.Coprime (x-1) from h).dvd_of_dvd_mul_left root)
  have small := Nat.le_of_dvd pos hd
  have strict : N.gcd (x-1) ≠ N := fun h => plus (h ▸ Nat.gcd_dvd_right N (x-1))
  exact ⟨by omega, by omega, hd⟩

/-- A good rounded phase leads to an actual returned divisor, even if an
earlier convergent already provided a different divisor. -/
public theorem recover_complete {N a c Q s r : ℕ} (pos : 0 < N) (hr : 0 < r)
    (cop : s.Coprime r) (wide : r^2 < Q)
    (near : |(c : ℝ) - Q * ((s : ℝ)/r)| ≤ 1/2)
    (root : N ∣ (a^(r/2)%N-1)*(a^(r/2)%N+1))
    (plus : ¬ N ∣ a^(r/2)%N-1) (minus : ¬ N ∣ a^(r/2)%N+1) :
    ∃ d, recover N a c Q = some d ∧ divisor N d := by
  obtain ⟨q, hq, hden⟩ := List.mem_map.mp (denominator_mem hr cop wide near)
  have good := gcd_proper pos root plus minus
  cases h : recover N a c Q with
  | some d => exact ⟨d, rfl, recover_sound h⟩
  | none =>
    unfold recover at h
    have bad := List.find?_eq_none.mp h _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
    simp [hden, power_eq, good] at bad

/-- An even period with a nontrivial half-period residue, combined with a
coprime phase sample, suffices for the postprocessor to return a proper factor. -/
public theorem recover_even {N a c Q s k : ℕ} (hN : 1 < N) (hk : 0 < k)
    (period : a^(2*k) ≡ 1 [MOD N])
    (nontrivial : a^k % N ≠ 1) (nonnegOne : a^k % N + 1 ≠ N)
    (cop : s.Coprime (2*k)) (wide : (2*k)^2 < Q)
    (near : |(c : ℝ) - Q * ((s : ℝ)/(2*k : ℕ))| ≤ 1/2) :
    ∃ d, recover N a c Q = some d ∧ divisor N d := by
  let x := a^k % N
  have bound : x < N := Nat.mod_lt _ (by omega)
  have sq : x^2 ≡ 1 [MOD N] := by
    change (a^k % N)^2 % N = 1 % N
    rw [← Nat.pow_mod, ← pow_mul, Nat.mul_comm k 2]
    exact period
  have xpos : 0 < x := by
    by_contra! hz
    have : x = 0 := by omega
    change x^2 % N = 1 % N at sq
    simp [this, Nat.mod_eq_of_lt hN] at sq
  have prod : (x-1)*(x+1) = x^2-1 := by
    obtain ⟨z, hz⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt xpos)
    rw [hz, Nat.succ_sub_one]
    have eq : (z+1)^2 = z*(z+1+1)+1 := by ring
    change z*(z+1+1) = (z+1)^2-1
    rw [eq, Nat.add_sub_cancel]
  apply recover_complete (r := 2*k) (by omega) (by omega) cop wide near
  all_goals rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  · exact prod ▸ sq.symm.dvd'
  · change ¬ N ∣ x-1
    intro hd
    have hx : x ≠ 1 := nontrivial
    have := Nat.le_of_dvd (by omega : 0 < x-1) hd
    omega
  · change ¬ N ∣ x+1
    intro hd
    have hx : x+1 ≠ N := nonnegOne
    have := Nat.le_of_dvd (by omega : 0 < x+1) hd
    omega

end Crypto.Complexity.Factoring.ClassicalTrial
