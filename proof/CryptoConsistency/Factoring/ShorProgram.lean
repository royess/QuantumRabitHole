module

public import CryptoConsistency.Factoring.WordFactor
public import Crypto.Machine.Resources
public import Crypto.World.Payoff
import CryptoConsistency.Languages.Chance

/-! # Shor factoring as one bounded-error, polynomial-time quantum word RAM program -/

namespace Crypto.Complexity.Factoring.ShorProgram
open Crypto.Lang Crypto.Comp Quantum WordTrial WordAttempt WordFactor WordSeed WordPhase ClassicalTrial

/-- Packed word input and packed factor output. The Fourier precision uses
twice the input bit length. -/
@[expose] public proc packed {B n : ℕ} (phase : Phase B (2*(n+1))) (size B n)
    (in x : vec (words (2*(n+1)))) (var out : vec (words (2*(n+1)))) (wire idle : vec 0) using noOracle :=
  var d : vec (2*(n+1))
  var f : vec (2*(n+1))
  unpackBits (le_words_mul _) x d
  factor phase d f idle
  PowerProgram.packLow f out

private theorem packed_score {B n : ℕ} (phase : Phase B (2*(n+1)))
    (x out : Fin (words (2*(n+1))) → Word) :
    let d := bitsOfWords (2*(n+1)) x
    d.toNat.log2=n → 1<d.toNat → ¬d.toNat.Prime →
    (∀ a : BitVec (2*(n+1)), a.toNat<d.toNat → GoodPhase phase d a) →
    2/3 ≤ score (⟦packed phase⟧ ((),(),x,()) (out,())) (fun s =>
      if divisor d.toNat (bitsOfWords (2*(n+1)) s.1).toNat then 1 else 0) := by
  intro d len hd comp good
  have bits : (fun i : Fin (2*(n+1)) => bitW ((natOfWords x).testBit i)) = parameters d := by
    funext i; simp [parameters,d,getLsbD_bitsOfWords,i.isLt,-BitVec.getLsbD_eq_getElem]
  run_proc [packed,den_unpackBits,bits,PowerProgram.den_packLow]
  rw [score_map]
  have room : min (2*(n+1)) (2*(n+1)) ≤ 64*words (2*(n+1)) := by simpa [Nat.mul_comm] using le_words_mul (2*(n+1))
  simp only [bitsOfWords_wordsOfBits _ room,BitVec.setWidth_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (natOfBits_lt _)]
  exact factor_score phase d len hd comp good _

private def algorithm (cap : LenExpr) (S : ∀ n, Phase (cap.eval n) (2*(n+1))) (hS : Stmt.Poly S) :
    PolyProgram (fun _ => noOracle) (fun _ => [.bits 0]) (fun n => words (2*(n+1))) where
  main n :=
    { layout := layout%
      body := packed (S n)
      result := place% (var out) => out }
  poly := by
    have hp := poly_factor cap.polyBd hS
    poly_stmt

/-- Canonical little-endian word input for a natural number. -/
@[expose] public def encode (N : ℕ) : List Word :=
  let w := 2*(N.log2+1)
  List.ofFn (wordsOfBits (words w) (BitVec.ofNat w N))

/-- Probability that a halted machine branch outputs a proper divisor. -/
@[expose] public noncomputable def success (P : Prog Empty Empty) (N T : ℕ) : ℝ :=
  Prog.haltedPayoff (fun o => if divisor N o.out.toNat then 1 else 0)
    (P.run .empty nofun nofun [N.log2] T (encode N) (2*(N.log2+1)))

private theorem success_eq (P : Prog Empty Empty) (N T : ℕ) :
    success P N T = meanUnder noAnswers []
      (P.timed .empty [N.log2] 0 T (encode N) (2*(N.log2+1)))
      (fun y => if divisor N y.toNat then 1 else 0) :=
  Prog.haltedPayoff_run_eq (pay := fun r => if divisor N r.1.toNat then 1 else 0) ..

/-- A single clock bounds the program on all branches and all input memories. -/
public def Correct (P : Prog Empty Empty) : Prop := ∃ c : ℕ,
    (∀ n, P.Uses .empty [n] { time := poly c n }) ∧
    ∀ N, 1<N → ¬N.Prime → 2/3 ≤ success P N (poly c N.log2)

private theorem assemble {B : ℕ → ℕ} (S : ∀ n, Phase (B n) (2*(n+1))) (hp : Stmt.Poly S)
    (cap : LenExpr) (E : B=cap.eval)
    (good : ∀ n (d a : BitVec (2*(n+1))), 1<d.toNat → a.toNat<d.toNat → GoodPhase (S n) d a) :
    ∃ P, Correct P := by
  subst B
  let A := algorithm cap S hp
  obtain ⟨c,time⟩ := A.exists_timed (ar := fun _ => .empty) (fun _ => rfl) fun _ => Subsingleton.elim ..
  refine ⟨A.program.prog,c,fun n => Prog.uses_time_iff.2 (time n).1,?_⟩
  intro N hd comp
  let n := N.log2
  let w := 2*(n+1)
  let d := BitVec.ofNat w N
  let x := wordsOfBits (words w) d
  have fits : N<2^w := (Nat.lt_log2_self (n:=N)).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [w,n]; omega))
  have valD : d.toNat=N := Nat.mod_eq_of_lt fits
  have room : min w w ≤ 64*words w := by simpa [Nat.mul_comm] using le_words_mul w
  have readD : bitsOfWords w x = d := by simp only [x,bitsOfWords_wordsOfBits _ room,BitVec.setWidth_eq]
  have input : Shape.read (memOf (encode N)) (.vec (words w) .one) 0 = x := by
    funext i
    simp only [Shape.read, Shape.size,Nat.mul_one,Nat.zero_add]
    change (List.ofFn x).getD i 0 = x i
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  rw [success_eq,(time _).2 _ _ le_rfl,meanUnder_map,meanUnder_noAnswers emptyOracle,Main.den,close_map,ITree.map_map]
  simp only [A,algorithm,Layout.readR,Homes.read,Home.read,Home.cells,memFrom_zero]
  rw [input]
  let old := (A.main n).layout.readW (memOf (encode N))
  have h := packed_score (S n) x old.1
  dsimp only at h
  rw [readD,valD] at h
  exact h rfl hd comp (fun a ha => good n d a (valD.symm ▸ hd) (valD.symm ▸ ha))

private theorem exists_program : ∃ P, Correct P := by
  obtain ⟨cap,S,hp,act⟩ := exists_phase
  let prec : LenExpr := .mul (.const 2) (.add .var (.const 1))
  apply assemble (fun n => S (2*(n+1))) (reindex_poly hp ((PolyBd.const 2).mul (PolyBd.var.add (PolyBd.const 1)))) (cap.subst prec)
  · exact funext fun n => (LenExpr.eval_subst prec n cap).symm
  · intro n d a hd ha
    exact act _ (by omega) emptyOracle d a hd ha

/-- Fixed oracle-free Shor program, selected from the verified uniform construction. -/
public noncomputable def program : Prog Empty Empty := exists_program.choose

/-- Every composite input yields a proper divisor with probability at least
two thirds within the same polynomial machine clock in its binary length. -/
public theorem native_factoring : Correct program := exists_program.choose_spec

end Crypto.Complexity.Factoring.ShorProgram
