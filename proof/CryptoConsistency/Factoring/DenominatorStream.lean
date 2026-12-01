module

public import CryptoConsistency.Factoring.PeriodRecovery

/-! # Streaming the continued-fraction denominators

Each Euclidean quotient emits one denominator. Two carry registers suffice,
and every intermediate denominator is bounded by the original denominator. -/

namespace Crypto.Complexity.Factoring.DenominatorStream
open PeriodRecovery

/-- Starting with previous denominators 1 and 0 yields the convergent
denominators in their original order. -/
@[expose] public def stream (a b prev curr : ℕ) : List ℕ :=
  let t := prev + a/b*curr
  if _h : 0 < b ∧ a%b ≠ 0 then t :: stream b (a%b) curr t else [t]
termination_by b
decreasing_by exact Nat.mod_lt _ _h.1

private theorem candidate_pos (a b : ℕ) (hb : 0 < b) (hab : b ≤ a)
    (q : ℚ) (mem : q ∈ candidates a b) : 0 < q := by
  rw [candidates] at mem
  have base : (0 : ℚ) < (a/b : ℕ) := by exact_mod_cast Nat.div_pos hab hb
  split at mem
  · rename_i h
    rcases List.mem_cons.mp mem with rfl | m
    · exact base
    · obtain ⟨r,inside,rfl⟩ := List.mem_map.mp m
      exact add_pos base (inv_pos.mpr (candidate_pos b (a%b) (by omega) (Nat.mod_lt _ hb).le _ inside))
  · rw [List.mem_singleton.mp mem]; exact base
termination_by b
decreasing_by exact Nat.mod_lt _ hb

private theorem carry (z prev curr : ℕ) (q : ℚ) (hq : 0<q) :
    prev*((z:ℚ)+q⁻¹).den + curr*((z:ℚ)+q⁻¹).num.natAbs =
      curr*q.den + (prev+z*curr)*q.num.natAbs := by
  have pos : 0 < q.num := Rat.num_pos.mpr hq
  have den : ((z:ℚ)+q⁻¹).den = q.num.natAbs := by simp [Rat.natCast_add_den, Rat.den_inv, pos.ne']
  have hnum : ((z:ℚ)+q⁻¹).num = z*(q.num.natAbs : ℤ)+q.den := by
    have h := Rat.add_num_den' (z : ℚ) q⁻¹
    rw [den] at h
    simp only [Rat.den_natCast,Rat.num_natCast,Rat.den_inv,ite_eq_right pos.ne',Rat.num_inv,
      Int.sign_eq_one_of_pos pos,one_mul,Nat.cast_one,mul_one] at h
    exact mul_right_cancel₀ (by exact_mod_cast Int.natAbs_ne_zero.mpr pos.ne') h
  rw [den,hnum]
  rw [← Nat.cast_mul,← Nat.cast_add,Int.natAbs_natCast]
  ring

private theorem stream_eq (a b prev curr : ℕ) (hb : 0<b) :
    stream a b prev curr = (candidates a b).map (fun q => prev*q.den + curr*q.num.natAbs) := by
  rw [stream,candidates]
  split
  · rename_i h
    simp only [List.map_cons,List.map_map]
    congr 1
    · simp [-Int.natCast_ediv,Nat.mul_comm]
    · rw [stream_eq b (a%b) curr _ (by omega)]
      exact List.map_congr_left fun q m => (carry _ _ _ _ (candidate_pos _ _ (by omega) (Nat.mod_lt _ hb).le _ m)).symm
  · simp [-Int.natCast_ediv,Nat.mul_comm]
termination_by b
decreasing_by exact Nat.mod_lt _ hb

public theorem denominators (a b : ℕ) (hb : 0<b) : stream a b 1 0 = (candidates a b).map Rat.den := by
  simpa using stream_eq a b 1 0 hb

/-- While b is positive, the invariant bounds the product and the new
denominator before either is stored back into the register. -/
public theorem bounded_step {a b prev curr Q : ℕ} (hb : 0<b) (inv : curr*a + prev*b = Q) :
    let t := prev + a/b*curr
    t*b + curr*(a%b) = Q ∧ t ≤ Q := by
  intro t
  have h : t*b + curr*(a%b) = Q := by
    dsimp [t]
    have eq := congrArg (curr*·) (Nat.mod_add_div a b)
    nlinarith only [eq,inv]
  exact ⟨h, (Nat.le_mul_of_pos_right t hb).trans (by omega)⟩

end Crypto.Complexity.Factoring.DenominatorStream
