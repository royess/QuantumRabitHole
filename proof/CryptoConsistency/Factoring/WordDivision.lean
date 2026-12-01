module

public import CryptoConsistency.Factoring.WordArithmetic

/-! # Restoring binary division on word RAM registers -/

namespace Crypto.Complexity.Factoring.WordDivision
open Crypto.Lang WordArithmetic

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {n : ℕ}

/-- Add two registers and a bit, then conditionally subtract the modulus.
The caller supplies a sum below twice the modulus. -/
@[expose] public proc addReduce {n : ℕ} (size n) (in divisor y : vec n) (in b : word)
    (var r : vec n) (var q : word) :=
  var tmp : vec n
  q := b &&& 1
  addCarry y 0 r q
  let high := q
  copy r tmp
  q := 1
  addCarry divisor 1 r q
  if high ≠ 0 then q := 1
  if q = 0 then copy tmp r

public theorem poly_addReduce {sig : ℕ → QSig Ω Ξ} {width : ℕ → ℕ} (bound : PolyBd width) :
    Stmt.Poly fun i => addReduce (Θ := sig i) (n := width i) := by
  have := poly_addCarry (sig := sig) bound
  poly_stmt

public theorem den_addReduce (r y d : Fin n → Word) (b : Bool) (q : Word)
    (small : natOfBits r + natOfBits y + b.toNat < 2*natOfBits d) :
    let v := natOfBits r + natOfBits y + b.toNat
    ∃ z, ⟦addReduce (Θ := Θ)⟧ { divisor := d, y, b := bitW b } { r, q } =
      .done { r := z, q := bitW (decide (natOfBits d ≤ v)) } ∧
      natOfBits z = v % natOfBits d := by
  let R := natOfBits r
  let D := natOfBits d
  let B := 2^n
  let v := R + natOfBits y + b.toNat
  obtain ⟨u,high,double,_,eq⟩ := den_addCarry (Θ := Θ) r y false b
  have add : natOfBits u + B*high.toNat = v := by
    simpa [B,v,R,natOfBits] using eq
  obtain ⟨s,sub,_,diff⟩ := den_subtract (Θ := Θ) u d
  let U := natOfBits u
  have lim : D < B := natOfBits_lt _
  have lim' : U < B := natOfBits_lt _
  have vlim : v < D+D := by simpa [v,D,R,two_mul] using small
  have mask : bitW b &&& 1 = bitW b := by cases b <;> decide
  simp only [bitW_false, bitW_true] at double sub
  run_proc [addReduce, mask, double, sub]
  change natOfBits s = (U+B-D)%B at diff
  change U+B*high.toNat = v at add
  change ∃ z, _ = ITree.done (z, bitW (decide (D ≤ v)), ()) ∧ natOfBits z = v%D
  have reduce (h : D ≤ v) : v%D = v-D := by
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  cases high
  · simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at add
    by_cases h : D ≤ U
    · have hv : D ≤ v := by omega
      refine ⟨s, ?_, ?_⟩
      · simp [bitW_false, show natOfBits d ≤ natOfBits u from h, hv, bitW_true]
      · rw [reduce hv, diff, show U+B-D = U-D+B by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : U-D<B)]
        omega
    · have hv : ¬ D ≤ v := by omega
      refine ⟨u, ?_, ?_⟩
      · simp [bitW_false, show ¬ natOfBits d ≤ natOfBits u from h, hv]
      · rw [Nat.mod_eq_of_lt (by omega : v<D)]
        exact add
  · simp only [Bool.toNat_true, Nat.mul_one] at add
    have hv : D ≤ v := by omega
    refine ⟨s, ?_, ?_⟩
    · simp [bitW_true, hv]
    · rw [reduce hv, diff, Nat.mod_eq_of_lt (by omega : U+B-D<B)]
      omega

/-- Append one dividend bit to a remainder and report the quotient bit. -/
@[expose] public proc digit {n : ℕ} (size n) (in divisor : vec n) (in b : word)
    (var r : vec n) (var q : word) :=
  var tmp : vec n
  copy r tmp
  addReduce divisor tmp b r q

public theorem poly_digit {sig : ℕ → QSig Ω Ξ} {width : ℕ → ℕ} (bound : PolyBd width) :
    Stmt.Poly fun i => digit (Θ := sig i) (n := width i) := by
  have := poly_addReduce (sig := sig) bound
  poly_stmt

public theorem den_digit (r d : Fin n → Word) (b : Bool) (q : Word)
    (small : natOfBits r < natOfBits d) :
    let v := 2*natOfBits r + b.toNat
    ∃ z, ⟦digit (Θ := Θ)⟧ { divisor := d, b := bitW b } { r, q } =
      .done { r := z, q := bitW (decide (natOfBits d ≤ v)) } ∧
      natOfBits z = v % natOfBits d := by
  obtain ⟨z,hd,hr⟩ := den_addReduce (Θ := Θ) r r d b q (by have := Bool.toNat_le b; omega)
  refine ⟨z,?_,by simpa [two_mul] using hr⟩
  run_proc [digit,hd,two_mul]

/-- Scan the dividend from most significant bit to least significant bit,
writing each quotient bit at the corresponding dividend position. -/
@[expose] public proc divide {n m : ℕ} (size n m) (in divisor : vec n) (in x : vec m)
    (var r : vec n) (var q : vec m) :=
  fill 0 r
  for b in rev x, out in rev q do
    let bit := b &&& 1
    digit divisor bit r out

public theorem poly_divide {sig : ℕ → QSig Ω Ξ} {nw mw : ℕ → ℕ} (hn : PolyBd nw) (hm : PolyBd mw) :
    Stmt.Poly fun i => divide (Θ := sig i) (n := nw i) (m := mw i) := by
  have := poly_digit (sig := sig) hn
  poly_stmt

public theorem split_digit (X k : ℕ) :
    X / 2^k = 2*(X / 2^(k+1)) + (X.testBit k).toNat := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : X / 2^k % 2 = 1 <;> simp [h] <;> omega

private theorem quotient_digit (A D : ℕ) (b : Bool) (pos : 0 < D) :
    let v := 2*(A%D)+b.toNat
    (2*A+b.toNat)%D = v%D ∧
      (2*A+b.toNat)/D = 2*(A/D)+(decide (D≤v)).toNat := by
  intro v
  have e : 2*A+b.toNat = v+D*(2*(A/D)) := by
    dsimp [v]
    have h := Nat.mod_add_div A D
    nlinarith only [h]
  rw [e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ pos]
  have lim : v<D+D := by dsimp [v]; have := Nat.mod_lt A pos; have := Bool.toNat_le b; omega
  by_cases h : D≤v
  · have hv : v/D=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    simp [h,hv,Nat.add_comm]
  · simp [h,Nat.div_eq_of_lt (by omega : v<D)]

/-- Binary long division computes the remainder and every quotient bit.
Both register widths may grow with the input. -/
public theorem den_divide {m : ℕ} (d r : Fin n → Word) (x q : Fin m → Word)
    (pos : 0 < natOfBits d) :
    let X := natOfBits x
    ∃ z, ⟦divide (Θ := Θ)⟧ { divisor := d, x } { r, q } =
      .done { r := z, q := fun i => bitW ((X/natOfBits d).testBit i) } ∧ natOfBits z = X % natOfBits d := by
  intro X
  have fits : X < 2^m := natOfBits_lt _
  have mask (i : Fin m) : x i &&& 1 = bitW (X.testBit i) := by
    change _ = bitW ((natOfBits x).testBit i)
    rw [value_bit]; simpa using shiftRight_and_one (x i) 0
  run_proc [divide, mask]
  let D := natOfBits d
  let I := fun (k : ℕ) (s : (Fin n → Word) × (Fin m → Word) × Unit) =>
    natOfBits s.1 = (X/2^(m-k))%D ∧
    ∀ j : Fin m, m-k ≤ j.val → s.2.1 j = bitW ((X/D).testBit j)
  have start : I 0 (fun _ => 0, q, ()) := by
    simp [I,natOfBits,Nat.div_eq_of_lt fits]
  obtain ⟨⟨z,w,⟨⟩⟩,done,last⟩ := forM_inv (f := fun (i : Fin m) s =>
    ITree.map (fun a => (a.1, Function.update s.2.1 i.rev a.2.1, s.2.2))
      (⟦digit (Θ := Θ)⟧ { divisor := d, b := bitW (X.testBit i.rev) } { r := s.1, q := s.2.1 i.rev }))
    I start (by
      intro i st hi
      obtain ⟨z,w,⟨⟩⟩ := st
      obtain ⟨rem,prev⟩ := hi
      let k := i.rev.val
      have hk : m-i.val = k+1 := by dsimp [k,Fin.rev]; omega
      have hk' : m-(i.val+1) = k := by dsimp [k,Fin.rev]
      change natOfBits z = X/2^(m-i.val)%D at rem
      rw [hk] at rem
      have small : natOfBits z < D := rem ▸ Nat.mod_lt _ pos
      obtain ⟨z',hd,hr⟩ := den_digit (Θ := Θ) z d (X.testBit k) (w i.rev) small
      let flag := decide (D ≤ 2*natOfBits z+(X.testBit k).toNat)
      obtain ⟨modEq,divEq⟩ := quotient_digit (X/2^(k+1)) D (X.testBit k) pos
      rw [← split_digit, ← rem] at modEq divEq
      have divSwap (a : ℕ) : X/2^a/D = X/D/2^a := by
        simp only [Nat.div_div_eq_div_mul]; rw [Nat.mul_comm]
      rw [divSwap,divSwap] at divEq
      have flagEq : flag = (X/D).testBit k := by
        have both := split_digit (X/D) k
        change _ = _ + flag.toNat at divEq
        cases h : flag <;> cases h' : (X/D).testBit k <;> simp_all
      refine ⟨(z',Function.update w i.rev (bitW flag),()), ?_, ?_, ?_⟩
      · rw [hd]; rfl
      · change natOfBits z' = X/2^(m-(i.val+1))%D
        rw [hk',modEq]; exact hr
      · intro j hj
        change m-(i.val+1) ≤ j.val at hj
        by_cases eq : j = i.rev
        · subst j; simp [flagEq,k]
        · change Function.update w i.rev (bitW flag) j = _
          rw [Function.update_of_ne eq]
          exact prev j (by have := Fin.val_ne_of_ne eq; change j.val ≠ k at this; omega))
  refine ⟨z, ?_, ?_⟩
  · have ew : w = _ := funext fun j => last.2 j (by omega)
    exact ew ▸ done
  · simpa [I] using last.1

end Crypto.Complexity.Factoring.WordDivision
