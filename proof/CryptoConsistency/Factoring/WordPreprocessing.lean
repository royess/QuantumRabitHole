module

public import CryptoConsistency.Factoring.WordRoots
public import CryptoConsistency.Factoring.WordRecovery
public import CryptoConsistency.Factoring.Preprocessing

/-! # Native preprocessing for even numbers and prime powers -/

namespace Crypto.Complexity.Factoring.WordPreprocessing
open Crypto.Lang WordArithmetic WordModular WordDivision WordCandidate WordRoots WordRecovery ClassicalTrial

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {n : ℕ}

/-- Check all three proper-divisor conditions. Division is reached only
after checking that the proposed divisor is greater than one. -/
@[expose] public proc proper {n : ℕ} (size n) (in N d : vec n) (var ok : word) :=
  var one : vec n
  var zero : vec n
  setOne one
  less one d ok
  if ok ≠ 0 then less d N ok
  if ok ≠ 0 then
    var rem : vec n
    var quo : vec n
    divide d N rem quo
    less zero rem ok
    ok := ok ^^^ 1

public theorem poly_proper {sig : ℕ → QSig Ω Ξ} {w : ℕ → ℕ} (hw : PolyBd w) :
    Stmt.Poly fun i => proper (Θ := sig i) (n := w i) := by
  have := poly_addCarry (sig := sig) hw
  have := poly_divide (sig := sig) hw hw
  poly_stmt

public theorem den_proper (N d : Fin n → Word) (ok : Word) (large : 1<natOfBits N) :
    ⟦proper (Θ := Θ)⟧ { N,d } { ok } = .done { ok := bitW (decide (divisor (natOfBits N) (natOfBits d))) } := by
  let zero := fun _ : Fin n => (0 : Word)
  have zv : natOfBits zero = 0 := by simp [zero,natOfBits]
  obtain ⟨one,init,eq⟩ := den_setOne (Θ := Θ) zero (large.trans (natOfBits_lt N))
  run_proc [proper]
  erw [init]
  simp only [ITree.done_bind,den_less,eq]
  by_cases lb : 1<natOfBits d
  · by_cases ub : natOfBits d<natOfBits N
    · obtain ⟨r,div,hr⟩ := den_divide (Θ := Θ) d zero N zero (by omega)
      simp only [lb,ub,decide_true,bitW_true]
      erw [div]
      simp only [ITree.done_bind,ITree.map_done]
      change ITree.done (bitW (decide (natOfBits zero < natOfBits r)) ^^^ 1, ()) = _
      rw [zv,hr]
      by_cases h : natOfBits d ∣ natOfBits N
      · simp [divisor,lb,ub,h,Nat.mod_eq_zero_of_dvd h]
      · have hp : 0<natOfBits N%natOfBits d := by
          have := mt Nat.dvd_of_mod_eq_zero h; omega
        simp [divisor,lb,ub,h,hp]
    · simp [lb,ub,divisor]
  · simp [lb,divisor]

@[expose] public proc tryRoot {n : ℕ} (size n) (in N : vec n) (in e : idx (n+1)) (var factor : vec n) (var ok : word) :=
  if ok = 0 then
    if 1 < e then
      root N e factor
      proper N factor ok

/-- Return two on even composites, otherwise try integer roots in
increasing exponent order. The register width bounds the exponent loop. -/
@[expose] public proc preprocess {n : ℕ} (size n) (in N : vec (n+2)) (var factor : vec (n+2)) (var ok : word) :=
  fill 0 factor
  factor[1] := 1
  proper N factor ok
  for i in range ((n+2)+1) do tryRoot N i factor ok

public theorem poly_preprocess {sig : ℕ → QSig Ω Ξ} {w : ℕ → ℕ} (hw : PolyBd w) :
    Stmt.Poly fun i => preprocess (Θ := sig i) (n := w i) := by
  have h : PolyBd fun i => w i+2 := hw.add (PolyBd.const 2)
  have := poly_proper (sig := sig) h
  have := poly_root (sig := sig) h
  poly_stmt

private def acceptable (N k : ℕ) : Option ℕ → Prop
  | some f => divisor N f
  | none => ¬divisor N 2 ∧ ∀ e, 2≤e → e<k → ¬divisor N (Nat.nthRoot e N)

private theorem den_try (N t : Fin n → Word) (e : Fin (n+1)) (flag : Word) (large : 1<natOfBits N)
    (before : acceptable (natOfBits N) e (result t flag)) :
    ∃ v f, ⟦tryRoot (Θ := Θ)⟧ { N,e } { factor := t,ok := flag } = .done (v,f,()) ∧
      acceptable (natOfBits N) (e.val+1) (result v f) := by
  by_cases clear : flag=(0 : Word)
  · subst flag
    change ¬divisor _ 2 ∧ _ at before
    by_cases active : 1<e.val
    · obtain ⟨v,calcRoot,vval⟩ := den_root (Θ := Θ) N t e (by omega)
      have check := den_proper (Θ := Θ) N v 0 large
      refine ⟨v,bitW (decide (divisor (natOfBits N) (natOfBits v))),?_,?_⟩
      · run_proc [tryRoot,active,calcRoot,check]
      · by_cases valid : divisor (natOfBits N) (natOfBits v)
        · simp [result,valid,acceptable]
        · have rejected : ¬divisor (natOfBits N) (Nat.nthRoot e (natOfBits N)) := vval ▸ valid
          simp [result,valid,acceptable]
          refine ⟨before.1,?_⟩
          intro j hj lt
          rcases (by omega : j<e.val ∨ j=e.val) with h|rfl
          · exact before.2 j hj h
          · exact rejected
    · refine ⟨t,0,?_,before.1,?_⟩
      · run_proc [tryRoot,active]
      · intro j hj lt; omega
  · refine ⟨t,flag,?_,?_⟩
    · run_proc [tryRoot,clear]
    · simp only [result,ite_eq_right clear,acceptable] at before ⊢
      exact before

/-- A returned word is a proper divisor. If the native search fails, the
precheck used in the success-probability proof also fails. -/
public theorem den_preprocess (N old : Fin (n+2) → Word) (flag : Word) (large : 1<natOfBits N) :
    ∃ z f, ⟦preprocess (Θ := Θ)⟧ { N } { factor := old,ok := flag } = .done (z,f,()) ∧
      (∀ d, result z f = some d → divisor (natOfBits N) d) ∧
      (result z f = none → Preprocessing.preprocess (natOfBits N) = none) := by
  let two : Fin (n+2) → Word := Function.update (fun _ => 0) ⟨1,by omega⟩ 1
  have twoVal : natOfBits two = 2 := by
    have h := digit_update (fun _ : Fin (n+2) => (0 : Word)) ⟨1,by omega⟩ true
    simpa [two,bitW_true,natOfBits] using h
  have initial := den_proper (Θ := Θ) N two flag large
  run_proc [preprocess]
  erw [initial]
  simp only [ITree.done_bind]
  let startFlag := bitW (decide (divisor (natOfBits N) (natOfBits two)))
  let I := fun k (s : (Fin (n+2) → Word) × Word × Unit) => acceptable (natOfBits N) k (result s.1 s.2.1)
  have start : I 0 (two,startFlag,()) := by
    by_cases h : divisor (natOfBits N) 2 <;> simp [I,result,startFlag,twoVal,h,acceptable]
  let step := fun (i : Fin ((n+2)+1)) (s : (Fin (n+2) → Word) × Word × Unit) =>
    ITree.map (fun y => (y.1,y.2.1,s.2.2)) (⟦tryRoot (Θ := Θ)⟧ { N,e := i } { factor := s.1,ok := s.2.1 })
  obtain ⟨⟨z,f,⟨⟩⟩,run,last⟩ := forM_inv (f := step) I start (by
    intro i s hi
    obtain ⟨t,g,⟨⟩⟩ := s
    obtain ⟨v,g',den,inv⟩ := den_try (Θ := Θ) N t i g large hi
    exact ⟨(v,g',()),by dsimp [step]; rw [den]; rfl,inv⟩)
  refine ⟨z,f,run,?_,?_⟩
  · intro d ret
    change acceptable _ _ (result z f) at last
    rw [ret] at last; exact last
  · intro ret
    change acceptable _ _ (result z f) at last
    rw [ret] at last
    cases eq : Preprocessing.preprocess (natOfBits N) with
    | none => rfl
    | some d =>
      exfalso
      rcases Preprocessing.witness eq with ⟨_,h⟩ | ⟨e,he,limit,rfl,h⟩
      · exact last.1 h
      · have cap := (Nat.log2_lt (by omega : natOfBits N ≠ 0)).mpr (natOfBits_lt N)
        exact last.2 e he (by omega) h

end Crypto.Complexity.Factoring.WordPreprocessing
