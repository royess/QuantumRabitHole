module

public import CryptoConsistency.Factoring.WordModular
public import CryptoConsistency.Factoring.WordGCD
public import CryptoConsistency.Factoring.ClassicalTrial

/-! # Checking a continued-fraction denominator on the native RAM -/

namespace Crypto.Complexity.Factoring.WordCandidate
open Crypto.Lang WordArithmetic WordModular

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {n m : ℕ}

@[expose] public proc less {n : ℕ} (size n) (in a b : vec n) (var flag : word) :=
  var tmp : vec n
  copy a tmp
  flag := 1
  addCarry b 1 tmp flag
  flag := flag ^^^ 1

public theorem den_less (a b : Fin n → Word) (flag : Word) :
    ⟦less (Θ := Θ)⟧ { a,b } { flag } = .done { flag := bitW (decide (natOfBits a < natOfBits b)) } := by
  obtain ⟨z,sub,_,_⟩ := den_subtract (Θ := Θ) a b
  run_proc [less]
  erw [sub]
  by_cases h : natOfBits a < natOfBits b
  · simp [h,not_le.mpr h]
  · simp [h,le_of_not_gt h]

/-- Compute gcd(N, (a^(q/2) mod N) - 1) and verify it is proper. The
subtraction saturates at zero even for a nonunit base. -/
@[expose] public proc checkCandidate {n m : ℕ} (size n m) (in d a : vec n) (in q : vec (m+1))
    (var factor : vec n) (var ok : word) :=
  var one : vec n
  var p : vec n
  setOne one
  powMod d a q[1 ..+ m] p
  ok := 1
  addCarry one 1 p ok
  if ok = 0 then fill 0 p
  copy d factor
  WordGCD.gcd factor p
  less one factor ok
  if ok ≠ 0 then less factor d ok

public theorem poly_checkCandidate {sig : ℕ → QSig Ω Ξ} {nw mw : ℕ → ℕ} (hn : PolyBd nw) (hm : PolyBd mw) :
    Stmt.Poly fun i => checkCandidate (Θ := sig i) (n := nw i) (m := mw i) := by
  have := poly_addCarry (sig := sig) hn
  have := poly_powMod (sig := sig) hn hm
  have := WordGCD.poly_gcd (sig := sig) hn
  poly_stmt

private theorem half (q : Fin (m+1) → Word) :
    natOfBits (slice 1 m (by omega) q) = natOfBits q/2 := by
  rw [value_cons q]
  have eq : slice 1 m (by omega) q = fun i => q i.succ := by
    funext i; simp [slice,Nat.add_comm]; rfl
  rw [eq]
  have := Bool.toNat_le ((q 0).getLsbD 0)
  omega

public theorem den_checkCandidate (d a old : Fin n → Word) (q : Fin (m+1) → Word) (ok : Word)
    (hd : 1 < natOfBits d) (ha : natOfBits a < natOfBits d) :
    let N := natOfBits d
    let f := N.gcd (ClassicalTrial.power (natOfBits a) (natOfBits q/2) N - 1)
    ∃ v, ⟦checkCandidate (Θ := Θ)⟧ { d,a,q } { factor := old,ok } =
      .done { factor := v, ok := bitW (decide (ClassicalTrial.divisor N f)) } ∧ natOfBits v = f := by
  intro N f
  let zero : Fin n → Word := fun _ => 0
  obtain ⟨one,init,oneVal⟩ := den_setOne (Θ := Θ) zero (hd.trans (natOfBits_lt d))
  obtain ⟨p,pow,pval⟩ := den_powMod (Θ := Θ) d a zero (slice 1 m (by omega) q) hd ha
  rw [half] at pval
  obtain ⟨diff,sub,_,val⟩ := den_subtract (Θ := Θ) p one
  have subflag : decide (natOfBits one ≤ natOfBits p) = decide (1 ≤ natOfBits p) := by rw [oneVal]
  rw [subflag] at sub
  let v := if natOfBits p = 0 then zero else diff
  have vval : natOfBits v = natOfBits p-1 := by
    dsimp only [v]
    split
    · rename_i h; rw [h]; simp [zero,natOfBits]
    · rename_i h
      have bound := natOfBits_lt p
      rw [val,oneVal,show natOfBits p+2^n-1=natOfBits p-1+2^n by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  obtain ⟨t,rem,gcd,gt,_⟩ := WordGCD.den_gcd (Θ := Θ) d v
  have ft : natOfBits t = f := by rw [gt,vval,pval]; simp [f,N,ClassicalTrial.power_eq]
  have dvd : f ∣ N := Nat.gcd_dvd_left ..
  refine ⟨t,?_,ft⟩
  run_proc [checkCandidate]
  erw [init]
  simp only [ITree.done_bind]
  erw [pow]
  simp only [ITree.done_bind]
  erw [sub]
  simp only [ITree.done_bind]
  by_cases h : natOfBits p = 0
  · have ev : v=zero := ite_eq_left h
    rw [ev] at gcd
    simp only [h]
    erw [gcd]
    simp [den_less,ft,oneVal,ClassicalTrial.divisor,dvd,N]
    split <;> rename_i c <;> simp [show (1 < f) ↔ ¬ f ≤ 1 by omega,c]
  · have hp : 1 ≤ natOfBits p := by omega
    have ev : v=diff := ite_eq_right h
    rw [ev] at gcd
    simp only [hp,decide_true,bitW_true]
    erw [gcd]
    simp [den_less,ft,oneVal,ClassicalTrial.divisor,dvd,N]
    split <;> rename_i c <;> simp [show (1 < f) ↔ ¬ f ≤ 1 by omega,c]

end Crypto.Complexity.Factoring.WordCandidate
