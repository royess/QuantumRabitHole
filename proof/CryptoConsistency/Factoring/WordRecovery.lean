module

public import CryptoConsistency.Factoring.WordConvergents

/-! # Native continued-fraction postprocessing of a Shor phase sample -/

namespace Crypto.Complexity.Factoring.WordRecovery
open Crypto.Lang WordCandidate WordConvergents ClassicalTrial PeriodRecovery

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {n m : ℕ}

private def inspect (N a q : ℕ) : Option ℕ :=
  let d := N.gcd (power a (q/2) N - 1)
  if divisor N d then some d else none

private theorem zero_skip (N a : ℕ) (h : 1<N) : inspect N a 0 = none := by
  simp [inspect,power_eq,Nat.mod_eq_of_lt h,divisor]

private theorem recover_list (N a c Q : ℕ) :
    ((candidates c Q).map Rat.den).findSome? (inspect N a) = recover N a c Q := by
  rw [recover,List.find?_eq_findSome?_guard,List.findSome?_map,List.findSome?_map]
  congr 1; funext q; simp [inspect,Option.guard]

/-- Decoding the pair of result registers ignores the data on a failed search. -/
@[expose] public def result (v : Fin n → Word) (flag : Word) : Option ℕ :=
  if flag=0 then none else some (natOfBits v)

@[expose] public proc selectCandidate {n m : ℕ} (size n m) (in d a : vec n) (in q : vec (m+1))
    (var factor : vec n) (var ok : word) :=
  if ok = 0 then checkCandidate d a q factor ok

private theorem den_select (d a t : Fin n → Word) (q : Fin (m+1) → Word) (flag : Word)
    (hd : 1<natOfBits d) (ha : natOfBits a<natOfBits d) :
    ∃ z f, ⟦selectCandidate (Θ := Θ)⟧ { d,a,q } { factor := t,ok := flag } = .done (z,f,()) ∧
      result z f = (result t flag).or (inspect (natOfBits d) (natOfBits a) (natOfBits q)) := by
  by_cases clear : flag=0
  · subst flag
    obtain ⟨z,run,eq⟩ := den_checkCandidate (Θ := Θ) d a t q 0 hd ha
    rw [← eq] at run
    refine ⟨z,bitW (decide (divisor (natOfBits d) (natOfBits z))),?_,?_⟩
    · run_proc [selectCandidate,run]
    · rw [inspect,← eq]
      by_cases good : divisor (natOfBits d) (natOfBits z) <;> simp [result,good]
  · refine ⟨t,flag,?_,?_⟩
    · run_proc [selectCandidate,clear]
    · simp only [result,ite_eq_right clear,Option.some_or]

/-- Decode a phase numerator c over Q, returning the first validated divisor. -/
@[expose] public proc recoverPhase {n m : ℕ} (size n m) (in d a : vec n) (in c Q cap : vec (m+1))
    (var factor : vec n) (var ok : word) :=
  var rows : vec (2*(m+1)) (vec (m+1))
  enumerate c Q cap rows
  ok := 0
  for q in rows do selectCandidate d a q factor ok

public theorem poly_recoverPhase {sig : ℕ → QSig Ω Ξ} {nw mw : ℕ → ℕ} (hn : PolyBd nw) (hm : PolyBd mw) :
    Stmt.Poly fun i => recoverPhase (Θ := sig i) (n := nw i) (m := mw i) := by
  have := poly_enumerate (sig := sig) (hw := hm.add (PolyBd.const 1))
  have := poly_checkCandidate (sig := sig) hn hm
  poly_stmt

public theorem den_recoverPhase (d a t : Fin n → Word) (c Q cap : Fin (m+1) → Word) (flag : Word)
    (hd : 1<natOfBits d) (ha : natOfBits a<natOfBits d) (pos : 0<natOfBits Q) (room : natOfBits Q<natOfBits cap) :
    ∃ z f, ⟦recoverPhase (Θ := Θ)⟧ { d,a,c,Q,cap } { factor := t,ok := flag } = .done (z,f,()) ∧
      result z f = recover (natOfBits d) (natOfBits a) (natOfBits c) (natOfBits Q) := by
  obtain ⟨rows,enum,entry⟩ := den_enumerate (Θ := Θ) c Q cap (fun _ _ => 0) pos room
  run_proc [recoverPhase,enum]
  let src := (candidates (natOfBits c) (natOfBits Q)).map Rat.den
  let check := inspect (natOfBits d) (natOfBits a)
  let answer := recover (natOfBits d) (natOfBits a) (natOfBits c) (natOfBits Q)
  let I := fun k (s : (Fin (2*(m+1)) → Fin (m+1) → Word) × (Fin n → Word) × Word × Unit) =>
    s.1 = rows ∧ (result s.2.1 s.2.2.1).or ((src.drop k).findSome? check) = answer
  let step := fun (i : Fin (2*(m+1))) (s : (Fin (2*(m+1)) → Fin (m+1) → Word) × (Fin n → Word) × Word × Unit) =>
    ITree.map (fun x => (s.1,x.1,x.2.1,s.2.2.2))
      (⟦selectCandidate (Θ := Θ)⟧ { d,a,q := s.1 i } { factor := s.2.1,ok := s.2.2.1 })
  have start : I 0 (rows,t,0,()) := by
    refine ⟨rfl,?_⟩
    simpa [result,src,check,answer] using (recover_list (natOfBits d) (natOfBits a) (natOfBits c) (natOfBits Q))
  obtain ⟨⟨_,z,f,⟨⟩⟩,loop,_,last⟩ := forM_inv (f := step) I start (by
    intro i s hi
    obtain ⟨rs,t,flag,⟨⟩⟩ := s
    obtain ⟨rfl,inv⟩ := hi
    obtain ⟨u,g,sel,got⟩ := den_select (Θ := Θ) d a t (rs i) flag hd ha
    refine ⟨(rs,u,g,()),?_,rfl,?_⟩
    · dsimp only [step]; rw [sel]; rfl
    · change (result u g).or _ = _
      rw [got,entry]
      change ((result t flag).or (check (src.getD i 0))).or _ = _
      rw [Option.or_assoc,← List.tail_drop]
      apply Eq.trans _ inv
      congr 1
      have head : (src.drop i).headD 0 = src.getD i 0 := by
        simp [List.headD_eq_head?_getD,List.getD_eq_getElem?_getD]
      rw [← head]
      cases src.drop i with
      | nil => simp [check,zero_skip _ _ hd]
      | cons h l => cases e : check h <;> simp [e])
  have bound : src.length ≤ 2*(m+1) := by simpa [src] using length_bound _ (natOfBits c) (natOfBits Q) pos (natOfBits_lt _)
  refine ⟨z,f,?_,?_⟩
  · erw [loop]; rfl
  · change (result z f).or ((src.drop _).findSome? check) = _ at last
    simpa [List.drop_eq_nil_of_le bound] using last

end Crypto.Complexity.Factoring.WordRecovery
