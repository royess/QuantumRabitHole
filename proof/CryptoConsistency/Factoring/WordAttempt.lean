module

public import CryptoConsistency.Factoring.WordDraw

/-! # One full trial with a uniformly sampled base -/

namespace Crypto.Complexity.Factoring.WordAttempt
open Crypto.Lang Crypto.Comp Quantum WordTrial WordDraw WordDecode WordSeed WordCandidate WordArithmetic ClassicalTrial

variable {B b : ℕ}

/-- One for a proper output and zero otherwise. -/
@[expose] public noncomputable def win {w : ℕ} (N : ℕ) (v : Fin w → Word) : ℝ :=
  if divisor N (natOfBits v) then 1 else 0

@[expose] public proc checkBase {B b : ℕ} (phase : Phase B (2*b)) (size B b) (in d : vec (2*b))
    (in z : vec b) (var factor : vec (2*b)) (wire idle : vec 0) using noOracle :=
  var a : vec (2*b)
  var ok : word
  copy z a[0 ..+ b]
  less a d ok
  if ok ≠ 0 then atBase phase d a factor idle

@[expose] public proc attempt {B b : ℕ} (phase : Phase B (2*b)) (pos : 0<b) (size B b)
    (in d : vec (2*b)) (var factor : vec (2*b)) (wire idle : vec 0) using noOracle :=
  var z : vec b
  draw pos z idle
  checkBase phase d z factor idle

public theorem poly_attempt {B b : ℕ → ℕ} {phase : ∀ i, Phase (B i) (2*b i)}
    (pos : ∀ i, 0<b i) (hb : PolyBd b) (hB : PolyBd B) (hp : Stmt.Poly phase) :
    Stmt.Poly fun i => attempt (phase i) (pos i) := by
  have hw := (PolyBd.const 2).mul hb
  have := poly_atBase hw hB hp
  have := poly_addCarry (sig := fun _ => noOracle) hw
  have := poly_draw hb pos
  poly_stmt

private noncomputable def baseMass (N Q a : ℕ) : ℝ := if a<N then IdealFactoring.perBase N Q a / 2 else 0

private theorem checkBase_score (phase : Phase B (2*b)) (pos : 0<b) (d : BitVec (2*b)) (z : Fin b → Bool)
    (hd : 1<d.toNat) (good : ∀ a : BitVec (2*b), a.toNat<d.toNat → GoodPhase phase d a)
    (old : Fin (2*b) → Word) :
    baseMass d.toNat (2^(2*b)) (toBV z).toNat ≤
      score (⟦checkBase phase⟧ ((),(),parameters d,(fun i => bitW (z i)),()) (old,()))
        (fun s => win d.toNat s.1) := by
  let a := (toBV z).setWidth (2*b)
  have aval : a.toNat = (toBV z).toNat := BitVec.toNat_setWidth_of_le (by omega)
  run_proc [checkBase,den_less]
  rw [padded,params_value,params_value]
  rw [aval]
  by_cases valid : (toBV z).toNat<d.toNat
  · have yes : a.toNat<d.toNat := aval ▸ valid
    simp [valid,baseMass,score_map]
    simpa only [win,aval,a] using atBase_score phase d a (by omega) hd yes (good a yes) old
  · simp [valid,baseMass,score_done,win]
    split <;> norm_num

public theorem attempt_score (phase : Phase B (2*b)) (pos : 0<b) (d : BitVec (2*b))
    (hd : 1<d.toNat) (fits : d.toNat≤2^b) (good : ∀ a : BitVec (2*b), a.toNat<d.toNat → GoodPhase phase d a)
    (old : Fin (2*b) → Word) :
    (∑ a ∈ Finset.range d.toNat, IdealFactoring.perBase d.toNat (2^(2*b)) a) / (2^b:ℕ) / 2 ≤
      score (⟦attempt phase pos⟧ ((),(),parameters d,()) (old,())) (fun s => win d.toNat s.1) := by
  run_proc [attempt]
  rw [score_bind _ ((draw pos).isScoped ..)]
  simp only [score_map]
  rw [draw_score pos _ (fun z => score (⟦checkBase phase⟧ ((),(),parameters d,z,()) (old,())) (fun s => win d.toNat s.1))]
  rw [div_right_comm,Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have filter : (Finset.range (2^b)).filter (fun a => a<d.toNat) = Finset.range d.toNat := by
    ext j; simp; omega
  calc
    _ = ∑ j ∈ Finset.range (2^b), baseMass d.toNat (2^(2*b)) j := by
      rw [← filter,Finset.sum_filter]
      rfl
    _ = ∑ z : Fin b → Bool, baseMass d.toNat (2^(2*b)) (toBV z).toNat := (sum_draw _).symm
    _ ≤ _ := Finset.sum_le_sum fun z _ => checkBase_score phase pos d z hd good old

end Crypto.Complexity.Factoring.WordAttempt
