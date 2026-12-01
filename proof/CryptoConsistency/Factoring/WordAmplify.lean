module

public import CryptoConsistency.Factoring.WordAttempt
public import CryptoConsistency.Factoring.WordPreprocessing

/-! # Repetitions, with successful factors retained between trials -/

namespace Crypto.Complexity.Factoring.WordAmplify
open Crypto.Lang Crypto.Comp Quantum WordTrial WordAttempt WordPreprocessing WordSeed WordDecode ClassicalTrial
open scoped BigOperators

variable {B b : ℕ}

@[expose] public noncomputable def miss {w : ℕ} (N : ℕ) (v : Fin w → Word) : ℝ := if divisor N (natOfBits v) then 0 else 1
private noncomputable def p (b : ℕ) : ℝ := 1/(32*(b:ℝ)^2)

private theorem p_le (hb : 0<b) : p b ≤ 1 := by
  have h : (1:ℝ)≤b := by exact_mod_cast hb
  apply (div_le_one (by positivity : 0<32*(b:ℝ)^2)).mpr
  nlinarith [sq_nonneg ((b:ℝ)-1)]

public theorem complement {w : ℕ} (N : ℕ) (t : Comp noOracle ((Fin w → Word) × Unit)) (ht : t.Total) :
    score t (fun s => win N s.1) + score t (fun s => miss N s.1) = 1 := by
  unfold score
  rw [← val_map_add]
  have eq : (fun s : (Fin w → Word) × Unit => win N s.1 + miss N s.1) = fun _ => 1 := by
    funext s; unfold win miss; split <;> norm_num
  rw [eq,val_one (ht.close emptyOracle),nsq_pi_single]

/-- Retry only when the current candidate fails the deterministic divisor test. -/
@[expose] public proc turn {B b : ℕ} (phase : Phase B (2*b)) (pos : 0<b) (size B b) (in d : vec (2*b))
    (var candidate : vec (2*b)) (wire idle : vec 0) using noOracle :=
  var ok : word
  proper d candidate ok
  if ok = 0 then attempt phase pos d candidate idle

@[expose] public proc repeats {B b : ℕ} (phase : Phase B (2*b)) (pos : 0<b) (size B b) (in d : vec (2*b))
    (var candidate : vec (2*b)) (wire idle : vec 0) using noOracle :=
  for i in range (64*b^2) do turn phase pos d candidate idle

public theorem poly_repeats {B b : ℕ → ℕ} {phase : ∀ i, Phase (B i) (2*b i)}
    (pos : ∀ i, 0<b i) (hb : PolyBd b) (hB : PolyBd B) (hp : Stmt.Poly phase) :
    Stmt.Poly fun i => repeats (phase i) (pos i) := by
  have := poly_attempt pos hb hB hp
  have := poly_proper (sig := fun _ => noOracle) ((PolyBd.const 2).mul hb)
  poly_stmt

private theorem turn_score (phase : Phase B (2*b)) (pos : 0<b) (d : BitVec (2*b)) (sz : d.toNat.log2+1=b)
    (hd : 1<d.toNat) (comp : ¬d.toNat.Prime) (pre : Preprocessing.preprocess d.toNat=none)
    (good : ∀ a : BitVec (2*b), a.toNat<d.toNat → GoodPhase phase d a) (old : Fin (2*b) → Word) :
    score (⟦turn phase pos⟧ ((),(),parameters d,()) (old,())) (fun s => miss d.toNat s.1) ≤
      (1-p b)*miss d.toNat old := by
  run_proc [turn,den_proper (Θ := noOracle) (parameters d) old 0 (by simpa [params_value] using hd)]
  rw [params_value]
  by_cases hit : divisor d.toNat (natOfBits old)
  · simp [hit,miss,score_done]
  · have h := IdealFactoring.trial_lower hd comp
    simp only [IdealFactoring.trial,pre,Option.isSome_none,Bool.false_eq_true,ite_false,sz] at h
    have bound := attempt_score phase pos d hd (by simpa only [sz] using (Nat.lt_log2_self (n := d.toNat)).le) good old
    have lower : p b ≤ score (⟦attempt phase pos⟧ ((),(),parameters d,()) (old,())) (fun s => win d.toNat s.1) := by
      apply le_trans _ bound
      apply le_trans _ (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤2))
      have angle : (1:ℝ)/2 ≤ 2/Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
      have square := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) angle 2
      unfold p
      rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right square (sq_nonneg (b:ℝ))]
    have both := complement d.toNat _ ((attempt phase pos).total ((),(),parameters d,()) (old,()))
    simp only [hit,decide_false,bitW_false,ite_true,score_map,miss,ite_false,mul_one]
    exact (show ∀ x y : ℝ, x+y=1 → p b≤x → y≤1-p b by intros; linarith) _ _ both lower

private theorem repeat_bound {n : ℕ} {α : Type} (f : Fin n → α → Comp noOracle α) (m : α → ℝ) (r : ℝ) (hr : 0≤r)
    (scope : ∀ i s, (f i s).Scoped 0) (step : ∀ i s, score (f i s) m ≤ r*m s) (s : α) :
    score (forM f s) m ≤ r^n*m s := by
  induction n generalizing s with
  | zero => simp [forM,score_done]
  | succ n ih =>
    rw [forM_succ,score_bind _ (scope 0 s)]
    calc
      _ ≤ score (f 0 s) (fun t => r^n*m t) := score_mono _ (fun t => ih (fun i => f i.succ)
        (fun i => scope i.succ) (fun i => step i.succ) t)
      _ = r^n * score (f 0 s) m := val_map_const_mul _ _ _ _
      _ ≤ _ := by rw [pow_succ,mul_assoc]; exact mul_le_mul_of_nonneg_left (step 0 s) (pow_nonneg hr _)

private theorem geometric (p : ℝ) (hp : p≤1) (t : ℕ) : (1+t*p)*(1-p)^t ≤ 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ,pow_succ]
    have h := pow_nonneg (sub_nonneg.mpr hp) t
    nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ (t:ℝ)+1) (sq_nonneg p)) h]

private theorem empty_scope {R W : Ctx} (S : Stmt noOracle R W [.bits 0])
    (r : R.Val) (w : W.Val) : Scoped (Θ := noOracle) 0 (⟦S⟧ r w) := S.isScoped r w

attribute [local irreducible] turn

public theorem repeats_score (phase : Phase B (2*b)) (pos : 0<b) (d : BitVec (2*b)) (sz : d.toNat.log2+1=b)
    (hd : 1<d.toNat) (comp : ¬d.toNat.Prime) (pre : Preprocessing.preprocess d.toNat=none)
    (good : ∀ a : BitVec (2*b), a.toNat<d.toNat → GoodPhase phase d a) (old : Fin (2*b) → Word) :
    score (⟦repeats phase pos⟧ ((),(),parameters d,()) (old,())) (fun s => win d.toNat s.1) ≥ 2/3 := by
  have total := complement d.toNat _ ((repeats phase pos).total ((),(),parameters d,()) (old,()))
  have bad : score (⟦repeats phase pos⟧ ((),(),parameters d,()) (old,())) (fun s => miss d.toNat s.1) ≤ 1/3 := by
    let R := (Fin (2*b) → Word) × Unit
    let body : Fin (64*b^2) → R → Comp noOracle R := fun (_ : Fin (64*b^2)) (s : R) => ⟦turn phase pos⟧ ((),(),parameters d,()) (s.1,())
    have scope (i : Fin (64*b^2)) (s : R) : Scoped (Θ := noOracle) 0 (body i s) := by
      dsimp only [body]
      exact empty_scope (turn phase pos) ((),(),parameters d,()) (s.1,())
    have step (i : Fin (64*b^2)) (s : R) :
        score (body i s) (fun x => miss d.toNat x.1) ≤ (1-p b)*miss d.toNat s.1 := by
      dsimp only [body]
      exact turn_score phase pos d sz hd comp pre good s.1
    have nonneg := sub_nonneg.mpr (p_le pos)
    have h := repeat_bound body (fun x => miss d.toNat x.1) _ nonneg scope step (old,())
    have geo := geometric (p b) (p_le pos) (64*b^2)
    have coeff : 1+((64*b^2:ℕ):ℝ)*p b=3 := by dsimp [p]; push_cast; field_simp; ring
    rw [coeff] at geo
    have hm : miss d.toNat old ≤ 1 := by unfold miss; split <;> norm_num
    have q := mul_le_mul_of_nonneg_left hm (pow_nonneg nonneg (64*b^2))
    rw [mul_one] at q
    apply le_trans _ (h.trans (q.trans (by linarith only [geo])))
    apply le_of_eq
    congr 1
    run_proc [repeats]
    congr 1
    funext i ⟨v,⟨⟩⟩
    exact ITree.map_id' _
  exact (show ∀ x y : ℝ, x+y=1 → y≤1/3 → 2/3≤x by intros; linarith) _ _ total bad

end Crypto.Complexity.Factoring.WordAmplify
