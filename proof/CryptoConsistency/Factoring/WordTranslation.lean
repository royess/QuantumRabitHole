module

public import Crypto.Circuit.Register
public import Crypto.Lang.Program.Poly
public import CryptoConsistency.Factoring.TranslationTest
import Batteries.Data.BitVec.Lemmas

/-! # A uniform native circuit for the readout translations

The shift position is a runtime address-register index. The control is carry
wire zero. Every other carry wire is restored before the measurement. -/

namespace Crypto.Complexity.Factoring.WordTranslation
open Crypto.Lang Crypto.Comp

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {F : Θ.QOracle} {n : ℕ}

@[expose] public circuit forward {n : ℕ} (size n) (in k : idx (n+1)) (wire c : vec (n+1)) (wire x : vec n) :=
  for i in range n do
    if i < k then CNOT c[i] c[i+1]
    else CCX c[i] x[i] c[i+1]

@[expose] public circuit backward {n : ℕ} (size n) (in k : idx (n+1)) (wire c : vec (n+1)) (wire x : vec n) :=
  for i in rev (range n) do
    if i < k then CNOT c[i] c[i+1]
    else
      CCX c[i] x[i] c[i+1]
      CNOT c[i] x[i]

@[expose] public circuit shift {n : ℕ} (size n) (in k : idx (n+1)) (wire c : vec (n+1)) (wire x : vec n) :=
  forward k c x
  backward k c x

private def carry (k : ℕ) (b : Bool) (x : Fin n → Bool) (j : ℕ) :=
  b && decide (∀ i : Fin n, k ≤ i.val → i.val < j → x i = true)

private theorem carry_step (k : ℕ) (b : Bool) (x : Fin n → Bool) (i : Fin n) :
    carry k b x (i.val+1) = if i.val < k then carry k b x i else carry k b x i && x i := by
  unfold carry
  by_cases h : i.val < k
  · have vac : ∀ j : Fin n, k ≤ j.val → j.val < i.val+1 → x j=true := fun _ _ _ => by omega
    simp only [ite_eq_left h,decide_eq_true vac,decide_eq_true (show ∀ j : Fin n, k ≤ j.val → j.val < i.val → x j=true from fun _ _ _ => by omega)]
  · have cut : (∀ j : Fin n, k ≤ j.val → j.val < i.val+1 → x j=true) ↔
        (∀ j : Fin n, k ≤ j.val → j.val < i.val → x j=true) ∧ x i=true := by
      constructor
      · exact fun all => ⟨fun j lo hi => all j lo (by omega),all i (by omega) (by omega)⟩
      · rintro ⟨prev,cur⟩ j lo hi
        by_cases eq : j=i
        · exact eq ▸ cur
        · exact prev j lo (by have := Fin.val_ne_of_ne eq; omega)
    simp only [ite_eq_right h,cut,Bool.decide_and,Bool.decide_eq_true,Bool.and_assoc]

@[expose] public def cleanCarry (b : Bool) (i : Fin (n+1)) := if i.val=0 then b else false

private theorem perm_forward (k : Fin (n+1)) (b : Bool) (x : Fin n → Bool) :
    forward.perm F ((),k,()) (cleanCarry b,x,()) = (fun i : Fin (n+1) => carry k b x i,x,()) := by
  run_proc [forward]
  refine foldl_ladder (·,x,()) (carry k b x) (fun c i prev clear => ?_) ?_
  · rw [carry_step]
    have hi : (⟨i.val+1,by omega⟩ : Fin (n+1)) = ⟨1+i.val,by omega⟩ := Fin.ext (Nat.add_comm _ _)
    by_cases h : i.val<k.val <;> simp [h,hi,prev,clear]
  · intro j; simp [cleanCarry,carry]

private def output (k : ℕ) (b : Bool) (x : Fin n → Bool) (i : Fin n) :=
  if i.val < k then x i else x i ^^ carry k b x i

private theorem perm_backward (k : Fin (n+1)) (b : Bool) (x : Fin n → Bool) :
    backward.perm F ((),k,()) (fun i : Fin (n+1) => carry k b x i,x,()) =
      (cleanCarry b,output k b x,()) := by
  run_proc [backward]
  let cs := fun (t : ℕ) (j : Fin (n+1)) => if j.val≤t then carry k b x j else false
  let xs := fun (t : ℕ) (j : Fin n) => if j.val<t then x j else output k b x j
  have erase (i : Fin n) : Function.update (cs (i.val+1)) i.succ false = cs i.val := by
    funext j
    by_cases eq : j=i.succ
    · subst j; simp [cs]
    · rw [Function.update_of_ne eq]
      have ne := Fin.val_ne_of_ne eq
      change j.val ≠ i.val+1 at ne
      simp only [cs,show (j.val ≤ i.val+1) ↔ j.val ≤ i.val by omega]
  have put (i : Fin n) : Function.update (xs (i.val+1)) i (output k b x i) = xs i.val := by
    funext j
    by_cases eq : j=i
    · subst j; simp [xs]
    · rw [Function.update_of_ne eq]
      have ne := Fin.val_ne_of_ne eq
      simp only [xs,show (j.val < i.val+1) ↔ j.val < i.val by omega]
  let g := fun (l : ℕ) => (cs (n-l),xs (n-l),())
  refine (foldl_eq g ?_ (fun i => ?_)).trans ?_
  · simp [g,cs,xs,show ∀ j : Fin (n+1), j.val≤n from fun j => by omega]
  · let j := i.rev
    have len : n-i.val=j.val+1 := by dsimp [j,Fin.rev]; omega
    have len' : n-(i.val+1)=j.val := rfl
    have first : cs (j.val+1) j.castSucc = carry k b x j := by simp [cs]
    have endBit : cs (j.val+1) j.succ = carry k b x (j.val+1) := by simp [cs]
    have input : xs (j.val+1) j = x j := by simp [xs]
    dsimp only [g]
    rw [len,len']
    simp only [show i.rev = j from rfl]
    by_cases h : j.val<k.val
    · simp only [ite_eq_left h]
      change (Function.update (cs (j.val+1)) j.succ (cs (j.val+1) j.succ ^^ cs (j.val+1) j.castSucc),xs (j.val+1),()) = _
      rw [endBit,first,carry_step,ite_eq_left h,Bool.xor_self,erase]
      have put' := put j
      rw [show output k b x j = xs (j.val+1) j by simp [output,h,input], Function.update_eq_self] at put'
      rw [put']
    · simp only [ite_eq_right h]
      have ne : j.castSucc ≠ j.succ := Fin.ne_of_val_ne (by simp)
      change (Function.update (cs (j.val+1)) j.succ (cs (j.val+1) j.succ ^^ (cs (j.val+1) j.castSucc && xs (j.val+1) j)),
        Function.update (xs (j.val+1)) j (xs (j.val+1) j ^^ Function.update (cs (j.val+1)) j.succ _ j.castSucc),()) = _
      rw [Function.update_of_ne ne,first,endBit,input,carry_step,ite_eq_right h,Bool.xor_self,erase]
      rw [← show output k b x j = (x j ^^ carry k b x j) by simp [output,h],put]
  · simp only [g,Nat.sub_self]
    congr 1
    · funext i
      by_cases h : i.val=0 <;> simp [cs,cleanCarry,h,carry]


private theorem until_start (k : ℕ) (b : Bool) (x : Fin n → Bool) (j : ℕ) (h : j≤k) :
    carry k b x j = b := by
  have all : ∀ i : Fin n, k ≤ i.val → i.val < j → x i=true := fun _ _ _ => by omega
  simp only [carry,decide_eq_true all,Bool.and_true]

private theorem output_value (k : ℕ) (b : Bool) (x : Fin n → Bool) :
    toBV (output k b x) = toBV x + BitVec.ofNat n (2^k*b.toNat) := by
  let Y := BitVec.ofNat n (2^k*b.toNat)
  have ybit (i : ℕ) (hi : i<n) : Y.getLsbD i = if k=i then b else false := by
    change ((2^k*b.toNat)%2^n).testBit i = _
    cases b <;> simp [Nat.testBit_mod_two_pow,hi,Nat.testBit_two_pow]
  have cbit (j : ℕ) (hj : j≤n) :
      BitVec.carry j (toBV x) Y false = if k<j then carry k b x j else false := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hi : j<n := by omega
      let i : Fin n := ⟨j,hi⟩
      rw [BitVec.carry_succ,ih (by omega),ybit _ hi]
      have xb : (toBV x).getLsbD j = x i := by simp [toBV,hi,i]
      rw [xb,show j+1=i.val+1 from rfl,carry_step]
      rcases lt_trichotomy j k with lt|eq|gt
      · simp [show ¬k<j+1 by omega,show ¬k<j by omega,Ne.symm lt.ne,Bool.atLeastTwo,i]
      · subst j; simp [i,until_start k b x k le_rfl,Bool.atLeastTwo,Bool.and_comm]
      · simp [i,gt,show k<j+1 by omega,gt.ne,not_lt.mpr gt.le,Bool.atLeastTwo,Bool.and_comm]
  ext j hj
  let i : Fin n := ⟨j,hj⟩
  rw [BitVec.getElem_add]
  have y := ybit j hj
  rw [BitVec.getLsbD_eq_getElem hj] at y
  change (toBV (output k b x))[j] = ((toBV x)[j] ^^ (Y[j] ^^ BitVec.carry j (toBV x) Y false))
  rw [y,cbit j hj.le]
  rcases lt_trichotomy j k with lt|eq|gt
  · simp [toBV,output,lt,Ne.symm lt.ne,not_lt.mpr lt.le]
  · subst j; simp [toBV,output,until_start k b x k le_rfl]
  · simp [toBV,output,gt,gt.ne,not_lt.mpr gt.le]

/-- The control survives, scratch returns to zero, and the exponent
register increases by the selected power of two modulo its word size. -/
public theorem shift_basis (k : Fin (n+1)) (b : Bool) (x : Fin n → Bool) :
    ∃ y, shift.perm F ((),k,()) (cleanCarry b,x,()) = (cleanCarry b,y,()) ∧
      toBV y = toBV x + BitVec.ofNat n (2^k.val*b.toNat) := by
  refine ⟨output k b x,?_,output_value ..⟩
  run_proc [shift]
  let θ := fun (z : Basis [.bits (n+1),.bits n]) =>
    let u := backward.perm F ((),k,()) (z.1,z.2.1,())
    (u.1,u.2.1,())
  exact (congrArg θ (perm_forward (F := F) k b x)).trans
    (congrArg (fun (u : Basis [.bits (n+1),.bits n]) => (u.1,u.2.1,())) (perm_backward (F := F) k b x))

end Crypto.Complexity.Factoring.WordTranslation
