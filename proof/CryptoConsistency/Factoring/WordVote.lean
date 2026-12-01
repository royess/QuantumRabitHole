module

public import CryptoConsistency.Factoring.WordBatch
public import Crypto.Lang.Lib.Shift

/-! # Native majority of an arbitrary-width measurement transcript -/

namespace Crypto.Complexity.Factoring.WordVote
open Crypto.Lang Crypto.Comp WordBatch WordProbe FrequencyDecoder

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {L n : ℕ}

@[expose] public proc addVote {L : ℕ} (size L) (in b : word) (var tally : vec (L+1)) :=
  if b ≠ 0 then shiftIn 1 tally

@[expose] public proc countVotes {L : ℕ} (size L) (in votes : vec L) (var out : word) :=
  var tally : vec (L+1)
  for b in votes do addVote b tally
  out := tally[L/2]

private def tally (k i : ℕ) := bitW (decide (i<k))

private theorem den_add (b : Bool) (k : ℕ) :
    ⟦addVote (Θ := Θ)⟧ { b := bitW b } { tally := fun i : Fin (L+1) => tally k i } =
      .done (fun i : Fin (L+1) => tally (k+b.toNat) i,()) := by
  cases b
  · run_proc [addVote]; rfl
  · run_proc [addVote,den_shiftIn]
    apply congrArg (fun u : Fin (L+1) → Word => ITree.done (u,()))
    funext i
    by_cases h : i.val=0
    · simp [tally,h]
    · simp only [ite_eq_right h,Bool.toNat_true,tally]
      simp only [show (i.val-1<k) ↔ i.val<k+1 by omega]

public def count (z : Fin L → Bool) := ∑ i, (z i).toNat

public theorem den_countVotes (z : Fin L → Bool) (out : Word) :
    ⟦countVotes (Θ := Θ)⟧ { votes := fun i => bitW (z i) } { out } =
      .done (bitW (FlatProbe.vote L (count z)),()) := by
  run_proc [countVotes]
  let e := fun k => (fun i : Fin (L+1) => tally k i,out,())
  let g := fun (i : Fin L) (k : ℕ) => (ITree.done (k+(z i).toNat) : Comp Θ ℕ)
  have eq := forM_map (g := g) e (f := fun (i : Fin L) (s : (Fin (L+1) → Word) × Word × Unit) =>
    ITree.map (fun x => (x.1,s.2)) (⟦addVote (Θ := Θ)⟧ { b := bitW (z i) } (s.1,()))) (by
      intro i k
      rw [den_add]; rfl) 0
  have start : (fun _ : Fin (L+1) => (0 : Word),out,()) = e 0 := by simp [e,tally]
  rw [start]
  erw [eq]
  simp only [g,forM_done,ITree.map_done]
  have h (t : ℕ) (y : Fin t → Bool) (k : ℕ) :
      Fin.foldl t (fun j i => j+(y i).toNat) k = k+count y := by
    induction t generalizing k with
    | zero => simp [count]
    | succ t ih => rw [Fin.foldl_succ,ih]; simp [count,Fin.sum_univ_succ,Nat.add_assoc]
  rw [h]
  change ITree.done (tally (0+count z) (L/2),()) = _
  simp only [Nat.zero_add,tally,FlatProbe.vote]
  simp only [show L/2<count z ↔ L<2*count z by omega]

/-- An amplified native quadrature observation with a linear number of
shots. Each outcome is recorded before the same control wire is reused. -/
@[expose] public proc majorityShot {n : ℕ} (size n) (in k : idx (n+1)) (in imag : word) (var out : word)
    (wire c : vec (n+1)) (wire x : vec n) using noOracle :=
  var votes : vec (8*n+1)
  takeShots k imag votes c x
  countVotes votes out

public theorem poly_majorityShot {w : ℕ → ℕ} (hw : PolyBd w) :
    Stmt.Poly fun i => majorityShot (n := w i) := by
  have len := ((PolyBd.const 8).mul hw).add (PolyBd.const 1)
  have := poly_takeShots hw len
  poly_stmt

public theorem actsOn_majorityShot (F : noOracle.QOracle) (k : Fin (n+1)) (axis : Axis) (out : Word) :
    ActsOn F (Bank n) (⟦majorityShot⟧ ((),k,bitW (axis == .imag),()) (out,()))
      (fun z : Fin (8*n+1) → Bool => prodRev fun i => kraus (F := F) k axis (z i))
      (fun z => (bitW (FlatProbe.vote (8*n+1) (count z)),())) := by
  unfold majorityShot
  refine ActsOn.map (a := fun z => (fun i => bitW (z i),bitW (FlatProbe.vote (8*n+1) (count z)),())) ?_ Prod.snd
  apply ActsOn.congr ((ActsOn.invoke (actsOn_take (F := F) k axis _)).bind_applies
    (U := fun _ => 1) (b := fun z => (fun i => bitW (z i),bitW (FlatProbe.vote (8*n+1) (count z)),())) ?_)
  · intro z
    rw [Matrix.one_mul]
    ext ⟨a,x,⟨⟩⟩ ⟨b,y,⟨⟩⟩
    change (if (a,x,())=(a,x,()) then _ else 0) = _
    simp only [ite_true]
    rfl
  · intro z; rfl
  · intro z
    run_proc [den_countVotes]
    exact ActsOn.done _

private theorem single_weight (k : Fin (n+1)) (axis : Axis) (b : Bool) (f : RepeatedProbe.State (2^n))
    (w : ZMod (2^n) → ℝ) :
    RepeatedProbe.diagonal (TranslationTest.branch axis (2^k.val) f b) w =
      RepeatedProbe.diagonal f (fun c => ‖TranslationTest.factor axis (2^k.val) c b‖^2*w c) := by
  simp only [RepeatedProbe.diagonal,TranslationTest.spectrum,norm_mul,mul_pow]
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- For an arbitrary superposition, the empirical count has a binomial law
conditional on a Fourier frequency. No independence of the work states is assumed. -/
public theorem transcript_weight (k : Fin (n+1)) (axis : Axis) (L a : ℕ)
    (f : RepeatedProbe.State (2^n)) (w : ℕ → ZMod (2^n) → ℝ) :
    (∑ z : Fin L → Bool, RepeatedProbe.diagonal (path axis (2^k.val) z f) (w (a+count z))) =
      RepeatedProbe.diagonal f (fun c => FlatProbe.expect (‖TranslationTest.factor axis (2^k.val) c true‖^2)
        (fun j => w j c) L a) := by
  induction L generalizing f a with
  | zero => simp [count,path,FlatProbe.expect]
  | succ L ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (L+1) => Bool)).sum_comp,Fintype.sum_prod_type]
    have split (b : Bool) (z : Fin L → Bool) :
        a+count (Fin.cons b z) = a+b.toNat+count z := by
      simp [count,Fin.sum_univ_succ,Nat.add_assoc]
    change (∑ b : Bool, ∑ z : Fin L → Bool, RepeatedProbe.diagonal (path axis (2^k.val) (Fin.cons b z) f) (w (a+count (Fin.cons b z)))) = _
    simp only [split]
    have step (b : Bool) (z : Fin L → Bool) : path axis (2^k.val) (Fin.cons b z) f =
        path axis (2^k.val) z (TranslationTest.branch axis (2^k.val) f b) := by
      simp [path,Fin.foldl_succ]
    simp only [step,ih,single_weight]
    rw [Fintype.sum_bool]
    simp only [Bool.toNat_true,Bool.toNat_false,Nat.add_zero,RepeatedProbe.diagonal,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    have h := TranslationTest.factor_sum axis (2^k.val : ZMod (2^n)) c
    simp only [FlatProbe.expect.eq_2]
    rw [show 1-‖TranslationTest.factor axis (2^k.val) c true‖^2 =
      ‖TranslationTest.factor axis (2^k.val) c false‖^2 by linarith]
    ring

end Crypto.Complexity.Factoring.WordVote
