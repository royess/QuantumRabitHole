module

public import CryptoConsistency.Factoring.WordAmplify

/-! # Native bounded-error factoring for every composite -/

namespace Crypto.Complexity.Factoring.WordFactor
open Crypto.Lang Crypto.Comp Quantum WordTrial WordAttempt WordAmplify WordSeed WordDecode WordPreprocessing

variable {n B : ℕ}

/-- The machine parameter n is the index of the most significant input bit.
The modulus and candidate use the same precision as the exponent register. -/
@[expose] public proc factor {B n : ℕ} (phase : Phase B (2*(n+1))) (size B n) (in d : vec (2*(n+1)))
    (var f : vec (2*(n+1))) (wire idle : vec 0) using noOracle :=
  var ok : word
  preprocess (n := 2*n) d f ok
  if ok = 0 then repeats phase (Nat.succ_pos n) d f idle

public theorem poly_factor {B : ℕ → ℕ} {phase : ∀ n, Phase (B n) (2*(n+1))}
    (hB : PolyBd B) (hp : Stmt.Poly phase) : Stmt.Poly fun i => factor (phase i) := by
  have := poly_preprocess (sig := fun _ => noOracle) ((PolyBd.const 2).mul PolyBd.var)
  have := poly_repeats (fun n => Nat.succ_pos n) (PolyBd.var.add (PolyBd.const 1)) hB hp
  poly_stmt

public theorem factor_score (phase : Phase B (2*(n+1))) (d : BitVec (2*(n+1))) (len : d.toNat.log2=n)
    (hd : 1<d.toNat) (comp : ¬d.toNat.Prime)
    (good : ∀ a : BitVec (2*(n+1)), a.toNat<d.toNat → GoodPhase phase d a) (old : Fin (2*(n+1)) → Word) :
    2/3 ≤ score (⟦factor phase⟧ ((),(),parameters d,()) (old,())) (fun s => win d.toNat s.1) := by
  obtain ⟨v,f,pre,sound,none⟩ := den_preprocess (Θ := noOracle) (n := 2*n) (parameters d) old 0
    (by rw [params_value]; exact hd)
  run_proc [factor]
  erw [pre]
  simp only [ITree.done_bind]
  by_cases clear : f=(0 : Word)
  · have none' := none (by simp [WordRecovery.result,clear])
    rw [params_value] at none'
    simp only [clear,ite_true,score_map]
    exact repeats_score phase _ d (by omega) hd comp none' good v
  · have valid := sound (natOfBits v) (by simp only [WordRecovery.result,ite_eq_right clear])
    rw [params_value] at valid
    simp only [ite_eq_right clear,ITree.map_done,score_done,win,ite_eq_left valid]; norm_num

/-- Substituting a polynomial-size index preserves the fixed statement text
and every polynomial time and space bound. -/
public theorem reindex_poly {R W : ℕ → Ctx} {Q : ℕ → List Shape} {S : ∀ n, Stmt noOracle (R n) (W n) (Q n)}
    (hp : Stmt.Poly S) {w : ℕ → ℕ} (hw : PolyBd w) : Stmt.Poly (fun i => S (w i)) := by
  obtain ⟨b,hb,bound⟩ := hp.bounded
  exact ⟨fun n => (hp.code _).trans (hp.code _).symm,⟨_,hb.comp hw,fun i => bound (w i)⟩,fun _ => le_top⟩

end Crypto.Complexity.Factoring.WordFactor
