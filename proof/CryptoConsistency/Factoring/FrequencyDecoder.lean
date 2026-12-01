module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Reading a Fourier frequency with real and imaginary Hadamard tests

At stage k the lower k bits have already been reconstructed. They identify
which quadrature has a known sign and magnitude at least one half. The next
bit reverses that sign. The decoder itself only compares integers. -/

namespace Crypto.Complexity.Factoring.FrequencyDecoder

public inductive Axis where
  | real | imag
  deriving DecidableEq, Repr

/-- Which test to inspect and whether to reverse its sign. -/
@[expose] public def probe (d u : ℕ) : Axis × Bool :=
  if 4*u ≤ d then (.real, false) else
  if 3*d ≤ 4*u then (.real, true) else (.imag, false)

@[expose] public noncomputable def component : Axis → ℝ → ℝ
  | .real => Real.cos
  | .imag => Real.sin

private theorem side {d u : ℕ} (hu : u < d) :
    let t := Real.pi * ((u:ℝ)/d)
    let ax := probe d u
    (1:ℝ)/2 ≤ if ax.2 then -(component ax.1 t) else component ax.1 t := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  let t := Real.pi * ((u:ℝ)/d)
  have lo : 0 ≤ t := by dsimp [t]; positivity
  have hi : t ≤ Real.pi := by
    change Real.pi * _ ≤ _
    simpa using mul_le_mul_of_nonneg_left ((div_le_one dp).mpr (by exact_mod_cast hu.le)) Real.pi_pos.le
  have quarter : (1:ℝ)/2 ≤ Real.cos (Real.pi/4) := by
    rw [Real.cos_pi_div_four]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  change _ ≤ if (probe d u).2 then -(component (probe d u).1 t) else component (probe d u).1 t
  unfold probe
  split
  · rename_i h
    apply quarter.trans (Real.cos_le_cos_of_nonneg_of_le_pi lo (by linarith [Real.pi_pos]) ?_)
    have small : (u:ℝ)/d ≤ 1/4 := (div_le_iff₀ dp).mpr (by
      have h' : 4*(u:ℝ) ≤ d := by exact_mod_cast h
      linarith)
    dsimp [t]; nlinarith [mul_le_mul_of_nonneg_left small Real.pi_pos.le]
  · rename_i notlo
    split
    · rename_i h
      change _ ≤ -Real.cos t
      rw [← Real.cos_pi_sub]
      apply quarter.trans (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) ?_)
      have large : 3/4 ≤ (u:ℝ)/d := (le_div_iff₀ dp).mpr (by
        have h' : 3*(d:ℝ) ≤ 4*u := by exact_mod_cast h
        linarith)
      dsimp [t]; nlinarith [mul_le_mul_of_nonneg_left large Real.pi_pos.le]
    · rename_i nothi
      change _ ≤ Real.sin t
      rw [← Real.cos_pi_div_two_sub]
      rw [← Real.cos_abs]
      apply quarter.trans (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_)
      have hl : 1/4 ≤ (u:ℝ)/d := (le_div_iff₀ dp).mpr (by
        have h : (d:ℝ) ≤ 4*u := by exact_mod_cast le_of_lt (lt_of_not_ge notlo)
        linarith)
      have hh : (u:ℝ)/d ≤ 3/4 := (div_le_iff₀ dp).mpr (by
        have h : 4*(u:ℝ) ≤ 3*d := by exact_mod_cast le_of_lt (lt_of_not_ge nothi)
        linarith)
      rw [abs_le]; dsimp [t]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hl Real.pi_pos.le,
        mul_le_mul_of_nonneg_left hh Real.pi_pos.le]

/-- At a dyadic phase the low prefix determines the quadrature; a one in the
next position changes its sign. The bias margin holds uniformly at ties. -/
public theorem bias {d u : ℕ} (hu : u < d) (b : Bool) :
    let ax := probe d u
    let t := Real.pi * ((u:ℝ)/d + b.toNat)
    let v := component ax.1 t
    (1:ℝ)/2 ≤ if b ^^ ax.2 then -v else v := by
  have bound := side hu
  cases b
  · simpa using bound
  · simp only [Bool.toNat_true, Nat.cast_one, Bool.true_xor, mul_add, mul_one]
    cases h : probe d u with
    | mk axis flip =>
      rw [h] at bound
      cases axis <;> cases flip <;> simpa [component] using bound

/-- A reported negative sign is encoded as true. -/
public def decode (neg : ℕ → Axis → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let u := decode neg k
    let ax := probe (2^k) u
    u + 2^k * (neg k ax.1 ^^ ax.2).toNat

/-- Only the signs inspected along the true prefix have to be correct. -/
public theorem decode_eq (x m : ℕ) (neg : ℕ → Axis → Bool)
    (ok : ∀ k < m, let ax := probe (2^k) (x % 2^k)
      neg k ax.1 = (x.testBit k ^^ ax.2)) :
    decode neg m = x % 2^m := by
  induction m with
  | zero => simp [decode, Nat.mod_one]
  | succ k ih =>
    rw [decode, ih (fun j hj => ok j (by omega)), ok k (by omega),
      Nat.mod_pow_succ]
    simp [Nat.testBit_eq_decide_div_mod_eq]
    have h := Nat.mod_lt (x/2^k) (by decide : 0 < 2)
    rcases (by omega : x/2^k % 2 = 0 ∨ x/2^k % 2 = 1) with h | h <;> simp [h]

end Crypto.Complexity.Factoring.FrequencyDecoder
