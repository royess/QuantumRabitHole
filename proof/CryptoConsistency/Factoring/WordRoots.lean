module

public import CryptoConsistency.Factoring.WordCandidate
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! # Exact integer roots with polynomial-width word RAM registers -/

namespace Crypto.Complexity.Factoring.WordRoots
open Crypto.Lang WordArithmetic WordDivision WordCandidate

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {n : ℕ}

@[expose] public proc quotient {n : ℕ} (size n) (in d : vec n) (var a : vec n) :=
  var tmp : vec n
  var rem : vec n
  copy a tmp
  divide d tmp rem a

private theorem den_quotient (a d : Fin n → Word) (hd : 0<natOfBits d) :
    ∃ z, ⟦quotient (Θ := Θ)⟧ { d } { a } = .done { a := z } ∧ natOfBits z = natOfBits a/natOfBits d := by
  obtain ⟨r,div,_⟩ := den_divide (Θ := Θ) d (fun _ => 0) a a hd
  refine ⟨_,?_,value_of_bits _ ((Nat.div_le_self ..).trans_lt (natOfBits_lt a))⟩
  run_proc [quotient,div]

/-- Test x^e ≤ N by dividing N by x exactly e times. No computed
integer exceeds N or x, even when the mathematical power is enormous. -/
@[expose] public proc powerFits {n : ℕ} (size n) (in N x : vec n) (in e : idx (n+1)) (var ok : word) :=
  var acc : vec n
  var zero : vec n
  copy N acc
  for i in range n do
    if i < e then quotient x acc
  less zero acc ok

public theorem poly_powerFits {sig : ℕ → QSig Ω Ξ} {w : ℕ → ℕ} (hw : PolyBd w) :
    Stmt.Poly fun i => powerFits (Θ := sig i) (n := w i) := by
  have := poly_divide (sig := sig) hw hw
  have := poly_addCarry (sig := sig) hw
  poly_stmt

public theorem den_powerFits (N x : Fin n → Word) (e : Fin (n+1)) (ok : Word) (pos : 0<natOfBits x) :
    ⟦powerFits (Θ := Θ)⟧ { N,x,e } { ok } = .done { ok := bitW (decide (natOfBits x^e.val ≤ natOfBits N)) } := by
  run_proc [powerFits]
  let zero := fun _ : Fin n => (0 : Word)
  let I := fun (k : ℕ) (s : (Fin n → Word) × (Fin n → Word) × Word × Unit) =>
    s.1 = zero ∧ natOfBits s.2.1 = natOfBits N/(natOfBits x)^(min k e.val)
  have start : I 0 (zero,N,ok,()) := ⟨rfl,by simp⟩
  let step := fun (i : Fin n) (s : (Fin n → Word) × (Fin n → Word) × Word × Unit) =>
    ITree.map (fun y => (s.1,y.1,s.2.2))
      (if i.val<e.val then ITree.map (fun y => (y.1,())) (⟦quotient (Θ := Θ)⟧ { d := x } { a := s.2.1 })
       else ITree.done (s.2.1,()))
  obtain ⟨⟨z,a,f,⟨⟩⟩,loop,zeroEq,acc⟩ := forM_inv (f := step) I start (by
    intro i s hi
    obtain ⟨z,a,f,⟨⟩⟩ := s
    obtain ⟨ze,eq⟩ := hi
    by_cases active : i.val<e.val
    · obtain ⟨v,div,h⟩ := den_quotient (Θ := Θ) a x pos
      refine ⟨(z,v,f,()),?_,ze,?_⟩
      · simp [step,active,div]
      · change natOfBits v = _
        rw [h,eq,Nat.min_eq_left active.le,Nat.min_eq_left active,Nat.div_div_eq_div_mul,pow_succ]
    · refine ⟨(z,a,f,()),by simp [step,active],ze,?_⟩
      change natOfBits a = _
      rw [eq,show min i.val e.val = min (i.val+1) e.val by omega])
  erw [loop]
  simp only [ITree.done_bind,den_less,ITree.map_done]
  change z=zero at zeroEq
  change natOfBits a=natOfBits N/natOfBits x^(min n e.val) at acc
  rw [Nat.min_eq_right (by omega : e.val≤n)] at acc
  change ITree.done (bitW (decide (natOfBits z < natOfBits a)),()) = _
  rw [zeroEq,show natOfBits zero=0 by simp [zero,natOfBits],acc]
  have test : 0<natOfBits N/natOfBits x^e.val ↔ natOfBits x^e.val ≤ natOfBits N :=
    Nat.div_pos_iff.trans (and_iff_right (pow_pos pos _))
  simp only [test]

/-- Try each root bit from most significant to least significant. A bit
remains set exactly when its tentative value raised to e still fits. -/
@[expose] public proc root {n : ℕ} (size n) (in N : vec n) (in e : idx (n+1)) (var r : vec n) :=
  fill 0 r
  var ok : word
  for i in rev (range n) do
    r[i] := 1
    powerFits N r e ok
    if ok = 0 then r[i] := 0

public theorem poly_root {sig : ℕ → QSig Ω Ξ} {w : ℕ → ℕ} (hw : PolyBd w) :
    Stmt.Poly fun i => root (Θ := sig i) (n := w i) := by
  have := poly_powerFits (sig := sig) hw
  poly_stmt

private theorem threshold (T k : ℕ) :
    let p := T/2^(k+1)*2^(k+1)
    (p+2^k ≤ T ↔ T.testBit k = true) ∧
      T/2^k*2^k = p + (T.testBit k).toNat*2^k := by
  intro p
  have step := split_digit T k
  have repr : p+2^k = (2*(T/2^(k+1))+1)*2^k := by dsimp [p]; rw [pow_succ]; ring
  constructor
  · rw [repr,← Nat.le_div_iff_mul_le (by positivity)]
    rw [step]
    cases T.testBit k <;> simp
  · rw [step]
    dsimp [p]; rw [pow_succ]; ring

public theorem den_root (N old : Fin n → Word) (e : Fin (n+1)) (he : e.val ≠ 0) :
    ∃ r, ⟦root (Θ := Θ)⟧ { N,e } { r := old } = .done { r } ∧
      natOfBits r = Nat.nthRoot e.val (natOfBits N) := by
  let T := Nat.nthRoot e.val (natOfBits N)
  have powOk : T^e.val ≤ natOfBits N := Nat.pow_nthRoot_le (.inl he)
  have fits : T < 2^n := (Nat.le_self_pow he T).trans_lt (powOk.trans_lt (natOfBits_lt N))
  run_proc [root]
  let V := Fin n → Word
  let step := fun (i : Fin n) (s : Word × V × Unit) =>
    let r := Function.update s.2.1 i.rev (1 : Word)
    ITree.map (fun a =>
      let t := if a.1=(0 : Word) then (Function.update r i.rev 0,a.1,()) else (r,a.1,())
      (t.2.1,t.1,s.2.2)) (⟦powerFits (Θ := Θ)⟧ { N,x := r,e } { ok := s.1 })
  let I := fun k (s : Word × V × Unit) =>
    natOfBits s.2.1 = T/2^(n-k)*2^(n-k) ∧ ∀ j : Fin n, j.val<n-k → s.2.1 j=0
  have start : I 0 (0,fun _ => 0,()) := by simp [I,natOfBits,Nat.div_eq_of_lt fits]
  obtain ⟨⟨_,z,⟨⟩⟩,loop,last,_⟩ := forM_inv (f := step) I start (by
    intro i s hi
    obtain ⟨flag,r,⟨⟩⟩ := s
    obtain ⟨val,empty⟩ := hi
    let k := i.rev.val
    have len : n-i.val = k+1 := by dsimp [k,Fin.rev]; omega
    have next : n-(i.val+1) = k := by dsimp [k,Fin.rev]
    have low : r i.rev = 0 := empty i.rev (by change k < n-i.val; omega)
    change natOfBits r = T/2^(n-i.val)*2^(n-i.val) at val
    rw [len] at val
    let tmp := Function.update r i.rev (1 : Word)
    have add : natOfBits tmp = natOfBits r + 2^k := by
      have h := digit_update r i.rev true
      simpa [tmp,k,low,bitW_true] using h
    have pos : 0<natOfBits tmp := by rw [add]; positivity
    have test := den_powerFits (Θ := Θ) N tmp e flag pos
    have cmp : natOfBits tmp ^ e.val ≤ natOfBits N ↔ T.testBit k = true := by
      rw [← Nat.le_nthRoot_iff he,add,val]; exact (threshold T k).1
    have prefEq := (threshold T k).2
    cases bit : T.testBit k
    · have bad : ¬natOfBits tmp ^ e.val ≤ natOfBits N := by simp [cmp,bit]
      simp only [bad,decide_false,bitW_false] at test
      refine ⟨(0,r,()),?_,?_,?_⟩
      · dsimp only [step]; erw [test]
        simp [Function.update_idem,← low]
      · change natOfBits r = T/2^(n-(i.val+1))*2^(n-(i.val+1))
        rw [next,val,prefEq,bit]; simp
      · intro j hj; exact empty j (by omega)
    · have good := cmp.mpr bit
      simp only [good,decide_true,bitW_true] at test
      refine ⟨(1,tmp,()),?_,?_,?_⟩
      · dsimp only [step]; erw [test]; rfl
      · change natOfBits tmp = T/2^(n-(i.val+1))*2^(n-(i.val+1))
        rw [next,add,val,prefEq,bit]; simp
      · intro j hj
        change tmp j = 0
        have ne : j ≠ i.rev := by intro eq; subst j; change k<n-(i.val+1) at hj; omega
        exact (Function.update_of_ne ne (1 : Word) r).trans
          (empty j (by omega)))
  refine ⟨z,?_,by simpa using last⟩
  erw [loop]; rfl

end Crypto.Complexity.Factoring.WordRoots
