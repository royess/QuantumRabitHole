module

public import CryptoConsistency.Factoring.FlatProbe

/-! # An adaptive Fourier decoder with a bounded-error quadrature subroutine -/

namespace Crypto.Complexity.Factoring.AdaptiveLaw
open RepeatedProbe FrequencyDecoder TranslationTest Finset FourierMatrix

/-- A quadrature vote is accurate with probability at least 1−1/(2m)
whenever one of its two outcomes has probability at least three quarters. -/
public structure Rule where
  pass : ℕ → ℝ → ℝ
  range : ∀ m p, 0 ≤ p → p ≤ 1 → 0 ≤ pass m p ∧ pass m p ≤ 1
  correct : ∀ m, 0 < m → ∀ p, 0 ≤ p → p ≤ 1 → ∀ want : Bool,
    (3/4 ≤ if want then p else 1-p) →
      1-1/(2*m) ≤ if want then pass m p else 1-pass m p

@[expose] public noncomputable def flat : Rule where
  pass := FlatProbe.pass
  range := fun m _ => FlatProbe.pass_range m
  correct := fun m hm _ => FlatProbe.pass_correct m hm

@[expose] public noncomputable def tree : Rule where
  pass m := amplified (m.log2+2)
  range := fun _ _ => amplified_range _
  correct := by
    intro m hm p lo hi want margin
    cases want
    · change 3/4 ≤ 1-p at margin
      have := error hm lo (show p ≤ 1/4 by linarith)
      change 1-1/(2*m) ≤ 1-amplified (m.log2+2) p
      linarith
    · change 3/4 ≤ p at margin
      have h := error hm (sub_nonneg.mpr hi) (show 1-p ≤ 1/4 by linarith)
      rw [complement] at h
      change 1-1/(2*m) ≤ amplified (m.log2+2) p
      linarith

@[expose] public def shift (m k : ℕ) := 2^(m-1-k)

@[expose] public def nextPrefix (k u : ℕ) (b : Bool) := u + 2^k * (b ^^ (probe (2^k) u).2).toNat

@[expose] public noncomputable def law (rule : Rule) (m : ℕ) (accept : ℕ → Bool) (c : ZMod (2^m)) :
    ℕ → ℕ → ℕ → ℝ
  | 0, _, u => if accept u then 1 else 0
  | left+1, k, u =>
    let ax := probe (2^k) u
    let p := ‖factor ax.1 (shift m k : ℕ) c true‖^2
    mix (rule.pass m p) (fun b => law rule m accept c left (k+1) (nextPrefix k u b))

public theorem law_nonneg (rule : Rule) (m : ℕ) (accept : ℕ → Bool) (c : ZMod (2^m)) (left k u : ℕ) :
    0 ≤ law rule m accept c left k u := by
  induction left generalizing k u with
  | zero => unfold law; split <;> norm_num
  | succ left ih =>
    unfold law mix
    have norm := factor_sum (probe (2^k) u).1 (shift m k : ZMod (2^m)) c
    have h0 := sq_nonneg (‖factor (probe (2^k) u).1 (shift m k : ZMod (2^m)) c false‖)
    have hi : ‖factor (probe (2^k) u).1 (shift m k : ZMod (2^m)) c true‖^2 ≤ 1 := by linarith
    have p := rule.range m _ (sq_nonneg _) hi
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr p.2) (ih ..)) (mul_nonneg p.1 (ih ..))

public theorem law_correct (rule : Rule) (m : ℕ) (hm : 0 < m) (accept : ℕ → Bool) (c : ZMod (2^m))
    (ok : accept c.val = true) (left k : ℕ) (len : k+left = m) :
    1 - left/(2*m:ℝ) ≤ law rule m accept c left k (c.val%2^k) := by
  induction left generalizing k with
  | zero =>
    have hk : k = m := by omega
    simp [law, hk, Nat.mod_eq_of_lt (ZMod.val_lt c), ok]
  | succ left ih =>
    let u := c.val % 2^k
    let ax := probe (2^k) u
    let want := c.val.testBit k ^^ ax.2
    let t := shift m k
    have ht : 0 < t := by dsimp [t,shift]; positivity
    have size : 2^m = t*(2^k*2) := by
      dsimp [t,shift]
      rw [← pow_succ, ← pow_add]
      congr 1; omega
    have pc := correct_sign ht size c.val
    rw [ZMod.natCast_zmod_val] at pc
    change 3/4 ≤ ‖factor ax.1 (t:ZMod (2^m)) c want‖^2 at pc
    have ptrue := factor_sum ax.1 (t:ZMod (2^m)) c
    let p := ‖factor ax.1 (t:ZMod (2^m)) c true‖^2
    let d := 1/(2*m:ℝ)
    let q := rule.pass m p
    let child := fun b => law rule m accept c left (k+1) (nextPrefix k u b)
    have coord : nextPrefix k u want = c.val%2^(k+1) := by
      simp [nextPrefix, want, ax]
      rw [Nat.mod_pow_succ]
      dsimp [u]
      congr 2
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have h := Nat.mod_lt (c.val/2^k) (by decide : 0 < 2)
      rcases (by omega : c.val/2^k % 2 = 0 ∨ c.val/2^k % 2 = 1) with h|h <;> simp [h]
    have ch : 1 - left*d ≤ child want := by
      simpa only [child, coord, d, div_eq_mul_inv, one_mul] using ih (k+1) (by omega)
    have pn : 0 ≤ p := sq_nonneg _
    have ple : p ≤ 1 := by dsimp [p]; linarith [sq_nonneg ‖factor ax.1 (t:ZMod (2^m)) c false‖]
    have qr := rule.range m _ pn ple
    change 0 ≤ q ∧ q ≤ 1 at qr
    have cn (b) : 0 ≤ child b := law_nonneg ..
    have prob : 1-d ≤ if want then q else 1-q := by
      apply rule.correct m hm p pn ple want
      cases h : want <;> rw [h] at pc
      · change 3/4 ≤ 1-p; dsimp [p]; linarith only [pc,ptrue]
      · exact pc
    have ratio : 0 ≤ 1-left*d := by
      dsimp [d]
      rw [mul_one_div]
      apply sub_nonneg.mpr ((div_le_one (by positivity)).mpr ?_)
      exact_mod_cast (by omega : left ≤ 2*m)
    have bound {v : ℝ} (pv : 1-d ≤ v) (v0 : 0 ≤ v) :
        1-(left+1:ℕ)*d ≤ v*child want := by
      have h := mul_le_mul_of_nonneg_left ch v0
      have h' := mul_le_mul_of_nonneg_right pv ratio
      push_cast
      nlinarith only [h, h', mul_nonneg (Nat.cast_nonneg left : (0:ℝ) ≤ left) (sq_nonneg d)]
    change 1 - ((left+1:ℕ):ℝ)/(2*m) ≤ mix q child
    rw [div_eq_mul_one_div]
    cases h : want <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at prob
    · have main := bound prob (sub_nonneg.mpr qr.2)
      rw [h] at main
      exact main.trans (le_add_of_nonneg_right (mul_nonneg qr.1 (cn true)))
    · have main := bound prob qr.1
      rw [h] at main
      exact main.trans (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr qr.2) (cn false)))

public theorem law_le_one (rule : Rule) (m : ℕ) (accept : ℕ → Bool) (c : ZMod (2^m)) (left k u : ℕ) :
    law rule m accept c left k u ≤ 1 := by
  induction left generalizing k u with
  | zero => unfold law; split <;> norm_num
  | succ left ih =>
    let t : ZMod (2^m) := shift m k
    let ax := (probe (2^k) u).1
    have norm := factor_sum ax t c
    have hi : ‖factor ax t c true‖^2 ≤ 1 := by linarith [sq_nonneg (‖factor ax t c false‖)]
    have q := rule.range m _ (sq_nonneg _) hi
    let p := rule.pass m (‖factor ax t c true‖^2)
    change (1-p)*_ + p*_ ≤ 1
    calc
      _ ≤ (1-p)*1 + p*1 := add_le_add (mul_le_mul_of_nonneg_left (ih ..) (sub_nonneg.mpr q.2))
        (mul_le_mul_of_nonneg_left (ih ..) q.1)
      _ = 1 := by ring

public theorem success (rule : Rule) (m : ℕ) (hm : 0 < m) (accept : ℕ → Bool) (f : State (2^m)) :
    (∑ c : ZMod (2^m), if accept c.val then ‖ZMod.dft f c‖^2/(2^m:ℕ) else 0)/2 ≤
      diagonal f (fun c => law rule m accept c m 0 0) := by
  rw [sum_div]
  unfold diagonal
  apply sum_le_sum
  intro c _
  split
  · rename_i ok
    have h := law_correct rule m hm accept c ok m 0 (by omega)
    rw [show c.val % 2^0 = 0 by simp [Nat.mod_one]] at h
    have eq : (m:ℝ)/(2*m) = 1/2 := by field_simp
    rw [eq] at h
    rw [div_eq_mul_one_div _ 2]
    exact
      mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ _ by linarith only [h])
        (by positivity : 0 ≤ ‖ZMod.dft f c‖^2/((2^m:ℕ):ℝ))
  · simp only [zero_div]
    exact mul_nonneg (by positivity) (law_nonneg ..)

end Crypto.Complexity.Factoring.AdaptiveLaw
