module

public import CryptoDefs.Foundations
public import CryptoConsistency.Factoring.FrequencyDecoder
public import CryptoConsistency.Factoring.FourierMatrix

/-! # A Hadamard test of modular translation, resolved by Fourier frequency -/

namespace Crypto.Complexity.Factoring.TranslationTest
open Complex Finset FrequencyDecoder
open scoped ZMod

variable {Q : ℕ}

/-- Apply a native one-qubit matrix on the control register. -/
@[expose] public noncomputable def single (U : Matrix (BitVec 1) (BitVec 1) ℂ)
    (v : Bool → ZMod Q → ℂ) (b : Bool) (j : ZMod Q) :=
  ∑ h : Bool, U (BitVec.ofBool b) (BitVec.ofBool h) * v h j

/-- The outcome amplitude for H, controlled addition of t, optional S,
and H. The preimage of work label j under the translation is j-t. -/
@[expose] public noncomputable def branch (axis : Axis) (t : ZMod Q) (f : ZMod Q → ℂ) :
    Bool → ZMod Q → ℂ :=
  let first := single Gate.h.mat (fun b j => if b then 0 else f j)
  let moved := fun b j => first b (if b then j-t else j)
  let rotated := match axis with
    | .real => moved
    | .imag => single Gate.s.mat moved
  single Gate.h.mat rotated

@[expose] public noncomputable def phase : Axis → ℂ
  | .real => 1
  | .imag => I

@[expose] public def sign (b : Bool) : ℤ := if b then -1 else 1

public theorem branch_apply (axis : Axis) (t : ZMod Q) (f : ZMod Q → ℂ)
    (b : Bool) (j : ZMod Q) :
    branch axis t f b j = (f j + sign b * phase axis * f (j-t))/2 := by
  have sq : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have nz : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_cast; positivity
  cases axis <;> cases b <;>
    simp [branch, single, Gate.mat, BitVec.ofBool, phase, sign] <;>
    field_simp <;> ring_nf <;> rw [sq]


private theorem dft_shift [NeZero Q] (t : ZMod Q) (f : ZMod Q → ℂ) (c : ZMod Q) :
    ZMod.dft (fun j => f (j-t)) c = ZMod.stdAddChar (-(t*c)) * ZMod.dft f c := by
  simp only [ZMod.dft_apply, smul_eq_mul, mul_sum]
  rw [← (Equiv.addRight t).sum_comp]
  apply sum_congr rfl
  intro j _
  simp [add_mul, AddChar.map_add_eq_mul, mul_assoc]
  exact fun _ _ => mem_univ _

/-- The multiplier of each Fourier coordinate in a measured branch. -/
@[expose] public noncomputable def factor [NeZero Q] (axis : Axis) (t c : ZMod Q) (b : Bool) : ℂ :=
  (1 + sign b * phase axis * ZMod.stdAddChar (-(t*c)))/2

/-- For each Fourier frequency the measured branch multiplies its input
amplitude by a scalar. Different outcomes leave that frequency unchanged. -/
public theorem spectrum [NeZero Q] (axis : Axis) (t : ZMod Q) (f : ZMod Q → ℂ)
    (b : Bool) (c : ZMod Q) :
    ZMod.dft (branch axis t f b) c =
      factor axis t c b * ZMod.dft f c := by
  let M : ℂ := sign b * phase axis
  have eq : branch axis t f b = (2:ℂ)⁻¹ • (f + M • (fun j => f (j-t))) := by
    funext j
    rw [branch_apply]
    simp [M, div_eq_inv_mul]
  rw [eq, map_smul, map_add, map_smul]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, dft_shift]
  dsimp [M, factor]
  ring

private theorem dyadic_char [NeZero Q] {h d : ℕ} (hd : 0 < d) (hh : 0 < h)
    (size : Q = h*(d*2)) (c : ℕ) :
    ZMod.stdAddChar (-((h:ZMod Q)*(c:ZMod Q))) =
      exp ((-(Real.pi * ((c%(d*2):ℕ) / (d:ℝ))) : ℝ) * I) := by
  have eq : h*c ≡ h*(c%(d*2)) [MOD Q] := by
    rw [size]
    apply Nat.ModEq.mul_left'
    simp [Nat.ModEq]
  rw [← Nat.cast_mul, (ZMod.natCast_eq_natCast_iff ..).mpr eq]
  generalize c%(d*2) = v
  rw [show -((h*v:ℕ):ZMod Q) = ((-((h*v:ℕ):ℤ):ℤ):ZMod Q) by push_cast; rfl,
    ZMod.stdAddChar_coe]
  congr 1
  rw [size]
  push_cast
  have h0 : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have d0 : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

private theorem prob_scalar (b : Bool) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(1 + (sign b : ℂ) * z)/2‖^2 = (1 + if b then -z.re else z.re)/2 := by
  have h : normSq z = 1 := by simp [normSq_eq_norm_sq, hz]
  cases b <;> simp [sign, div_pow, ← normSq_eq_norm_sq, normSq_add, h] <;> ring

public theorem factor_sum [NeZero Q] (axis : Axis) (t c : ZMod Q) :
    ‖factor axis t c false‖^2 + ‖factor axis t c true‖^2 = 1 := by
  let z := phase axis * ZMod.stdAddChar (-(t*c))
  have hz : ‖z‖ = 1 := by cases axis <;> simp [z, phase, ZMod.stdAddChar_apply]
  unfold factor
  rw [mul_assoc, mul_assoc (sign true : ℂ), prob_scalar false z hz, prob_scalar true z hz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- For the translation by Q/2^(k+1), one native control measurement
reports the required sign with probability at least three quarters. -/
public theorem correct_sign [NeZero Q] {h k : ℕ} (hh : 0 < h)
    (size : Q = h*(2^k*2)) (c : ℕ) :
    let ax := probe (2^k) (c%2^k)
    3/4 ≤ ‖factor ax.1 (h:ZMod Q) c (c.testBit k ^^ ax.2)‖^2 := by
  let d := 2^k
  let u := c%d
  let b := c.testBit k
  let ax := probe d u
  let θ := Real.pi * ((u:ℝ)/d + b.toNat)
  have hd : 0 < d := by dsimp [d]; positivity
  have bit : b.toNat = c/d % 2 := by
    dsimp [b,d]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hl := Nat.mod_lt (c/2^k) (by decide : 0 < 2)
    rcases (by omega : c/2^k % 2 = 0 ∨ c/2^k % 2 = 1) with e|e <;> simp [e]
  have low : c%(d*2) = u + d*b.toNat := by
    rw [bit]
    exact Nat.mod_pow_succ (b := 2) (k := k)
  have angle : Real.pi * ((c%(d*2):ℕ)/(d:ℝ)) = θ := by
    rw [low]; dsimp [θ]; push_cast
    field_simp
  let z := phase ax.1 * exp ((-θ : ℝ) * I)
  have hz : ‖z‖ = 1 := by cases e : ax.1 <;> simp [z, e, phase, -ofReal_neg, norm_exp_ofReal_mul_I]
  have re : z.re = component ax.1 θ := by
    cases e : ax.1 <;> simp [z, e, phase, component, -ofReal_neg, exp_mul_I, ← ofReal_sin, ← ofReal_cos]
  change 3/4 ≤ ‖factor ax.1 (h:ZMod Q) c (b ^^ ax.2)‖^2
  rw [factor, dyadic_char hd hh size, angle, mul_assoc, prob_scalar _ z hz, re]
  have bound := bias (by exact Nat.mod_lt c hd : u < d) b
  change (1:ℝ)/2 ≤ (if b ^^ ax.2 then -(component ax.1 θ) else component ax.1 θ) at bound
  linarith

end Crypto.Complexity.Factoring.TranslationTest
