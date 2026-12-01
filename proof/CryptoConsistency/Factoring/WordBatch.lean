module

public import CryptoConsistency.Factoring.WordProbe
public import CryptoConsistency.Factoring.FlatProbe

/-! # Repeated native probes of a single Fourier quadrature -/

namespace Crypto.Complexity.Factoring.WordBatch
open Crypto.Lang Crypto.Comp Quantum Matrix WordProbe FrequencyDecoder TranslationTest RepeatedProbe

variable {n L : ℕ} {F : noOracle.QOracle}

/-- Record successive measurements on the same work register. -/
@[expose] public proc takeShots {n L : ℕ} (size n L) (in k : idx (n+1)) (in imag : word)
    (var votes : vec L) (wire c : vec (n+1)) (wire x : vec n) using noOracle :=
  for slot in votes do shot k imag slot c x

public theorem poly_takeShots {n L : ℕ → ℕ} (hn : PolyBd n) (hL : PolyBd L) :
    Stmt.Poly fun i => takeShots (n := n i) (L := L i) := by
  have := poly_shot hn
  poly_stmt

private theorem all_updated {α : Type} {L : ℕ} (init v : Fin L → α) :
    Fin.foldl L (fun u i => Function.update u i (v i)) init = v := by
  funext j
  have h (t : ℕ) (f : Fin t → Fin L) (hf : Function.Injective f) (u : Fin L → α) :
      Fin.foldl t (fun u i => Function.update u (f i) (v (f i))) u j =
        if j ∈ Set.range f then v j else u j := by
    induction t generalizing u with
    | zero => simp
    | succ t ih =>
      rw [Fin.foldl_succ,ih (fun i => f i.succ) (hf.comp (Fin.succ_injective _))]
      by_cases rest : j ∈ Set.range (fun i : Fin t => f i.succ)
      · obtain ⟨i,hi⟩ := rest
        simp [← hi]
      · by_cases first : j=f 0
        · subst j; simp [rest]
        · have out : j ∉ Set.range f := by
            rintro ⟨i,rfl⟩; cases i using Fin.cases with
            | zero => exact first rfl
            | succ i => exact rest ⟨i,rfl⟩
          simp [rest,out,Function.update_of_ne first]
  simpa using h L id Function.injective_id init

public theorem actsOn_take (k : Fin (n+1)) (axis : Axis) (old : Fin L → Word) :
    ActsOn F (Bank n) (⟦takeShots⟧ ((),(),k,bitW (axis == .imag),()) (old,()))
      (fun z : Fin L → Bool => prodRev fun i => kraus (F := F) k axis (z i))
      (fun z => (fun i => bitW (z i),())) := by
  unfold takeShots
  refine ActsOn.congr (ActsOn.forM (n := L) (fun u : Fin L → Word => (u,()))
    (K := fun _ => kraus (F := F) k axis) (g := fun i u b => Function.update u i (bitW b)) ?_ old)
    (fun _ => rfl) (fun z => Prod.ext (all_updated old (fun i => bitW (z i))) rfl)
  intro i u
  refine ActsOn.congr (ActsOn.run (by simp [side]) (.invoke (actsOn_shot (F := F) k axis _))) ?_ ?_
  · intro b
    ext ⟨c,x,⟨⟩⟩ ⟨d,y,⟨⟩⟩
    change (if (c,x,())=(c,x,()) then (if (c,x,())=(c,x,()) then _ else _) else _) = _
    simp only [ite_true]
    rfl
  · intro b
    rfl

@[expose] public noncomputable def clean (f : State (2^n)) :=
  embed (fun b x => if b then 0 else f x)

public theorem clean_mass (f : State (2^n)) : nsq (clean f) = nsq f := by
  have inject : Function.Injective (state (n := n) false) := by
    intro x y eq
    have digitsEq := congrArg (fun q : Basis (Bank n) => q.2.1) eq
    apply ZMod.val_injective
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : i<n
    · exact congrFun digitsEq ⟨i,h⟩
    · have bound : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow ((ZMod.val_lt x).trans_le bound),
        Nat.testBit_lt_two_pow ((ZMod.val_lt y).trans_le bound)]
  have eq : clean f = funMatrix (state false) *ᵥ f := by
    ext u
    simp [clean,embed,mulVec,dotProduct,funMatrix_apply,Pi.single_apply]
  rw [eq,nsq_mulVec_of_isometry _ (funMatrix_isometry inject)]

/-- Work state along a transcript, retaining every preceding measurement. -/
@[expose] public noncomputable def path (axis : Axis) (t : ZMod (2^n)) {L : ℕ}
    (z : Fin L → Bool) (f : State (2^n)) := Fin.foldl L (fun g i => branch axis t g (z i)) f

public theorem batch_branch (k : Fin (n+1)) (axis : Axis) (z : Fin L → Bool) (f : State (2^n)) :
    (prodRev fun i => kraus (F := F) k axis (z i)) *ᵥ clean f =
      clean (path axis (2^k.val) z f) := by
  induction L generalizing f with
  | zero => simp [prodRev,clean,path]
  | succ L ih =>
    rw [prodRev_succ,← mulVec_mulVec]
    change _ *ᵥ (kraus k axis (z 0) *ᵥ embed _) = _
    rw [shot_branch]
    exact (ih (fun i => z i.succ) (branch axis (2^k.val) f (z 0))).trans
      (by simp only [path,Fin.foldl_succ])

end Crypto.Complexity.Factoring.WordBatch
