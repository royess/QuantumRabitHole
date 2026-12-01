module

public import CryptoConsistency.Factoring.DenominatorStream
public import CryptoConsistency.Factoring.WordCandidate

/-! # Native continued-fraction denominator registers -/

namespace Crypto.Complexity.Factoring.WordConvergents
open Crypto.Lang WordArithmetic WordDivision WordModular WordCandidate DenominatorStream

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {n : ℕ}

/-- Emit the next denominator. A zero Euclidean divisor marks the end of
the stream and emits a zero sentinel at each remaining iteration. -/
@[expose] public proc advance {n : ℕ} (size n) (in cap : vec n)
    (var a b prev curr out : vec n) :=
  var zero : vec n
  var quo : vec n
  var rem : vec n
  var flag : word
  less zero b flag
  if flag = 0 then fill 0 out
  else
    divide b a rem quo
    mulMod cap curr quo out
    addReduce cap prev 0 out flag
    copy b a
    copy rem b
    copy curr prev
    copy out curr

public theorem poly_advance {sig : ℕ → QSig Ω Ξ} {w : ℕ → ℕ} (hw : PolyBd w) :
    Stmt.Poly fun i => advance (Θ := sig i) (n := w i) := by
  have := poly_addCarry (sig := sig) hw
  have := poly_divide (sig := sig) hw hw
  have := poly_addReduce (sig := sig) hw
  have := poly_mulMod (sig := sig) hw hw
  poly_stmt

private def tail (a b prev curr : ℕ) := if b=0 then [] else stream a b prev curr

private def todo (s : (Fin n → Word) × (Fin n → Word) × (Fin n → Word) × (Fin n → Word) × Unit) :=
  tail (natOfBits s.1) (natOfBits s.2.1) (natOfBits s.2.2.1) (natOfBits s.2.2.2.1)

private def conserved (Q : ℕ) (s : (Fin n → Word) × (Fin n → Word) × (Fin n → Word) × (Fin n → Word) × Unit) :=
  natOfBits s.2.2.2.1 * natOfBits s.1 + natOfBits s.2.2.1 * natOfBits s.2.1 = Q ∧
    natOfBits s.2.2.2.1 ≤ Q

private theorem den_advance (cap a b prev curr out : Fin n → Word) (Q : ℕ)
    (room : Q < natOfBits cap) (hc : conserved Q (a,b,prev,curr,())) :
    ∃ aa bb pp cc t, ⟦advance (Θ := Θ)⟧ { cap } { a,b,prev,curr,out } = .done (aa,bb,pp,cc,t,()) ∧
      conserved Q (aa,bb,pp,cc,()) ∧
      natOfBits t = (todo (a,b,prev,curr,())).headD 0 ∧
      todo (aa,bb,pp,cc,()) = (todo (a,b,prev,curr,())).tail := by
  let zero : Fin n → Word := fun _ => 0
  have zeroVal : natOfBits zero = 0 := by simp [zero,natOfBits]
  have cmp := den_less (Θ := Θ) zero b 0
  rw [zeroVal] at cmp
  by_cases h : natOfBits b=0
  · refine ⟨a,b,prev,curr,zero,?_,hc,?_,?_⟩
    · run_proc [advance]
      erw [cmp]; simp [h,zero]
    · simp [todo,tail,h,zeroVal]
    · simp [todo,tail,h]
  · have pos : 0 < natOfBits b := by omega
    obtain ⟨r,div,hr⟩ := den_divide (Θ := Θ) b zero a zero pos
    let q := natOfBits a/natOfBits b
    let bits := fun i : Fin n => bitW (q.testBit i)
    have qval : natOfBits bits = q := value_of_bits _ ((Nat.div_le_self ..).trans_lt (natOfBits_lt a))
    let total := natOfBits prev + q*natOfBits curr
    have ⟨inv,bound⟩ := bounded_step pos hc.1
    change total ≤ Q at bound
    have sm : natOfBits curr < natOfBits cap := hc.2.trans_lt room
    obtain ⟨u,mul,hu⟩ := den_mulMod (Θ := Θ) cap curr out bits sm
    have prod : natOfBits u = q*natOfBits curr := by
      rw [hu,qval,Nat.mod_eq_of_lt]
      dsimp [total] at bound; omega
    obtain ⟨v,add,hv⟩ := den_addReduce (Θ := Θ) u prev cap false _ (by
      dsimp [total] at bound; rw [prod]; simp; omega)
    have vv : natOfBits v = total := by
      rw [hv,prod]; simp [total,Nat.add_comm,Nat.mod_eq_of_lt (bound.trans_lt room)]
    refine ⟨b,r,curr,v,v,?_,⟨?_,?_⟩,?_,?_⟩
    · run_proc [advance]
      erw [cmp]; simp only [pos,decide_true,ITree.done_bind]
      erw [div]; simp only [ITree.done_bind]
      erw [mul]; simp only [ITree.done_bind]
      erw [add]; rfl
    · change natOfBits v * natOfBits b + natOfBits curr * natOfBits r = Q
      rw [vv,hr]; exact inv
    · exact vv ▸ bound
    · simp only [todo,tail,ite_eq_right h,stream.eq_def (natOfBits a) (natOfBits b)]
      split <;> exact vv
    · simp only [todo,tail,ite_eq_right h,stream.eq_def (natOfBits a) (natOfBits b),hr,vv]
      by_cases z : natOfBits a % natOfBits b = 0 <;> simp [pos,z,total,q]

/-- A fixed number of rows stores all convergent denominators and zero padding. -/
@[expose] public proc enumerate {n : ℕ} (size n) (in x d cap : vec n) (var rows : vec (2*n) (vec n)) :=
  var a : vec n
  var b : vec n
  var prev : vec n
  var curr : vec n
  copy x a
  copy d b
  setOne prev
  for row in rows do advance cap a b prev curr row

public theorem poly_enumerate {sig : ℕ → QSig Ω Ξ} {w : ℕ → ℕ} (hw : PolyBd w) :
    Stmt.Poly fun i => enumerate (Θ := sig i) (n := w i) := by
  have := poly_advance (sig := sig) hw
  poly_stmt

public theorem den_enumerate (x d cap : Fin n → Word) (rows : Fin (2*n) → Fin n → Word)
    (hd : 0 < natOfBits d) (room : natOfBits d < natOfBits cap) :
    ∃ out, ⟦enumerate (Θ := Θ)⟧ { x,d,cap } { rows } = .done { rows := out } ∧
      ∀ j, natOfBits (out j) = ((PeriodRecovery.candidates (natOfBits x) (natOfBits d)).map Rat.den).getD j 0 := by
  let zero := fun _ : Fin n => (0 : Word)
  have zeroVal : natOfBits zero = 0 := by simp [zero,natOfBits]
  obtain ⟨one,init,oneVal⟩ := den_setOne (Θ := Θ) zero (by have := natOfBits_lt cap; omega)
  run_proc [enumerate]
  erw [init]
  simp only [ITree.done_bind]
  let source := (PeriodRecovery.candidates (natOfBits x) (natOfBits d)).map Rat.den
  let V := Fin n → Word
  let I := fun (k : ℕ) (s : V × V × V × V × (Fin (2*n) → V) × Unit) =>
    let regs := (s.2.2.2.1,s.2.2.1,s.2.1,s.1,())
    conserved (natOfBits d) regs ∧ todo regs = source.drop k ∧
      ∀ j : Fin (2*n), j.val < k → natOfBits (s.2.2.2.2.1 j) = source.getD j 0
  have start : I 0 (zero,one,d,x,rows,()) := by
    refine ⟨?_,?_,fun _ h => by omega⟩
    · simp [conserved,zeroVal,oneVal]
    · simp [todo,tail,source,hd.ne',zeroVal,oneVal,denominators _ _ hd]
  let step := fun (i : Fin (2*n)) (s : V × V × V × V × (Fin (2*n) → V) × Unit) =>
    ITree.map (fun a => (a.2.2.2.1,a.2.2.1,a.2.1,a.1,Function.update s.2.2.2.2.1 i a.2.2.2.2.1,s.2.2.2.2.2))
      (⟦advance (Θ := Θ)⟧ { cap } { a := s.2.2.2.1,b := s.2.2.1,prev := s.2.1,curr := s.1,out := s.2.2.2.2.1 i })
  obtain ⟨⟨_,_,_,_,out,⟨⟩⟩,loop,_,_,written⟩ := forM_inv (f := step) I start (by
    intro i s hi
    obtain ⟨curr,prev,b,a,old,⟨⟩⟩ := s
    obtain ⟨hc,pending,written⟩ := hi
    obtain ⟨aa,bb,pp,cc,t,den,inv,head,more⟩ := den_advance (Θ := Θ) cap a b prev curr (old i) _ room hc
    refine ⟨(cc,pp,bb,aa,Function.update old i t,()),?_,inv,?_,?_⟩
    · dsimp only [step]; rw [den]; rfl
    · rw [more,pending,List.tail_drop]
    · intro j hj
      change natOfBits (Function.update old i t j) = _
      by_cases h : j=i
      · subst j; rw [Function.update_self,head,pending]
        simp [List.headD_eq_head?_getD,List.getD_eq_getElem?_getD]
      · rw [Function.update_of_ne h]
        exact written j (by have := Fin.val_ne_of_ne h; omega))
  refine ⟨out,?_,fun j => written j j.isLt⟩
  erw [loop]; rfl

end Crypto.Complexity.Factoring.WordConvergents
