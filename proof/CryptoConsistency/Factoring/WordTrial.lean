module

public import CryptoConsistency.Factoring.WordDecode
public import Crypto.World.Density
public import Crypto.Lang.Behaves

/-! # Native sampling and divisor recovery for a runtime base -/

namespace Crypto.Complexity.Factoring.WordTrial
open Crypto.Lang Crypto.Comp Quantum WordSeed WordDecode WordRecovery ClassicalTrial

variable {w B : ℕ}

@[expose] public def emptyOracle : noOracle.QOracle := nofun

public abbrev Phase (B w : ℕ) := Stmt noOracle [.nat B,.nat w,.vec w,.vec w] [.vec w] (Work B)

@[expose] public noncomputable def score {α : Type} (t : Comp noOracle α) (g : α → ℝ) :=
  val ((close emptyOracle t).map g) (Ket.zero 0)

public theorem score_map {α β : Type} (t : Comp noOracle α) (f : α → β) (g : β → ℝ) :
    score (t.map f) g = score t (fun a => g (f a)) := by simp [score]

public theorem score_done {α : Type} (a : α) (g : α → ℝ) : score (.done a) g = g a := by
  simp [score,nsq_pi_single]

public theorem score_mono {α : Type} (t : Comp noOracle α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    score t f ≤ score t g := val_map_mono (fun _ a _ => h a) _

/-- A procedure on an empty quantum bank can be composed by taking the
expectation of its continuation on a fresh zero-qubit state. -/
public theorem score_bind {α β : Type} (t : Comp noOracle α) (scope : t.Scoped 0)
    (s : α → Comp noOracle β) (g : β → ℝ) :
    score (t.bind s) g = score t (fun a => score (s a) g) := by
  simp only [score,close_bind,ITree.map_bind]
  simpa only [rename_id] using (scope.close emptyOracle).val_bind_zero (isPlacement_id 0)
    (fun a => (close emptyOracle (s a)).map g) (Ket.zero 0)

@[expose] public proc drawPhase {B w : ℕ} (phase : Phase B w) (size B w) (in d a : vec w)
    (var c : vec w) (wire idle : vec 0) using noOracle :=
  fresh q : vec (B+3) do phase d a c q

@[expose] public proc atBase {B w : ℕ} (phase : Phase B w) (size B w) (in d a : vec w)
    (var factor : vec w) (wire idle : vec 0) using noOracle :=
  var c : vec w
  var ok : word
  drawPhase phase d a c idle
  decode d a c factor ok

public theorem poly_atBase {B w : ℕ → ℕ} {phase : ∀ i, Phase (B i) (w i)} (hw : PolyBd w)
    (hB : PolyBd B) (hp : Stmt.Poly phase) : Stmt.Poly fun i => atBase (phase i) := by
  have := poly_decode (sig := fun _ => noOracle) hw
  poly_stmt

public abbrev GoodPhase (phase : Phase B w) (d a : BitVec w) := ∀ (c : Fin w → Word) (accept : ℕ → Bool),
  (∑ j ∈ (Finset.range (2^w)).filter (fun j => accept j), ModularSpectrum.marginal (2^w) j d.toNat a.toNat)/2 ≤
    val ((close emptyOracle (⟦phase⟧ ((),(),parameters d,parameters a,()) (c,()))).map
      fun s => if accept (natOfBits s.1) then 1 else 0) (Ket.zero (B+3))

private theorem draw_score (phase : Phase B w) (d a : BitVec w) (good : GoodPhase phase d a)
    (c : Fin w → Word) (accept : ℕ → Bool) :
    (∑ j ∈ (Finset.range (2^w)).filter (fun j => accept j), ModularSpectrum.marginal (2^w) j d.toNat a.toNat)/2 ≤
    score (⟦drawPhase phase⟧ ((),(),parameters d,parameters a,()) (c,()))
      (fun s => if accept (natOfBits s.1) then 1 else 0) := by
  unfold score
  run_proc [drawPhase]
  rw [val_close_withFresh]
  simpa only [close_map,ITree.map_map] using good c accept

public theorem atBase_score (phase : Phase B w) (d a : BitVec w) (hw : 0<w) (hd : 1<d.toNat)
    (ha : a.toNat<d.toNat) (good : GoodPhase phase d a) (old : Fin w → Word) :
    IdealFactoring.perBase d.toNat (2^w) a.toNat / 2 ≤
      score (⟦atBase phase⟧ ((),(),parameters d,parameters a,()) (old,()))
        (fun s => if divisor d.toNat (natOfBits s.1) then 1 else 0) := by
  let accept := fun j => (recover d.toNat a.toNat j (2^w)).isSome
  have lower := draw_score phase d a good (fun _ => 0) accept
  apply lower.trans
  run_proc [atBase]
  rw [score_bind _ ((drawPhase phase).isScoped ..)]
  apply score_mono
  intro s
  obtain ⟨z,f,run,eq⟩ := den_decode (Θ := noOracle) (parameters d) (parameters a) s.1 old 0 hw
    ((params_value d).symm ▸ hd) (by simpa only [params_value] using ha)
  simp only [params_value] at eq
  rw [run,ITree.map_done,score_done]
  cases h : recover d.toNat a.toNat (natOfBits s.1) (2^w) with
  | none => simp [accept,h]; split <;> norm_num
  | some v =>
    have valid := recover_sound h
    rw [h] at eq
    unfold result at eq
    split at eq <;> simp_all [accept]

end Crypto.Complexity.Factoring.WordTrial
