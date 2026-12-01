module

public import CryptoConsistency.Factoring.WordDivision

/-! # Euclid's algorithm on binary word RAM registers -/

namespace Crypto.Complexity.Factoring.WordGCD
open Crypto.Lang WordArithmetic WordDivision

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {n : ℕ}

/-- A completed Euclidean computation leaves both registers in place. -/
@[expose] public proc round {n : ℕ} (size n) (var a : vec n) (var b : vec n) :=
  var tmp : vec n
  var quo : vec n
  var carry : word
  carry := 1
  addCarry b 1 tmp carry
  if carry = 0 then
    divide b a tmp quo
    copy b a
    copy tmp b

@[expose] public proc gcd {n : ℕ} (size n) (var a : vec n) (var b : vec n) :=
  for i in range n do
    round a b
    round a b

public theorem poly_gcd {sig : ℕ → QSig Ω Ξ} {width : ℕ → ℕ} (bound : PolyBd width) :
    Stmt.Poly fun i => gcd (Θ := sig i) (n := width i) := by
  have := poly_addCarry (sig := sig) bound
  have := poly_divide (sig := sig) bound bound
  have : Stmt.Poly fun i => round (Θ := sig i) (n := width i) := by poly_stmt
  poly_stmt

private def next (a b : ℕ) := if b=0 then (a,b) else (b,a%b)

private theorem den_round (a b : Fin n → Word) :
    ∃ u v, ⟦round (Θ := Θ)⟧ {} { a, b } = .done { a := u, b := v } ∧
      (natOfBits u, natOfBits v) = next (natOfBits a) (natOfBits b) := by
  let z : Fin n → Word := fun _ => 0
  obtain ⟨t,sub,_,_⟩ := den_subtract (Θ := Θ) z b
  have zero : natOfBits z = 0 := by simp [z,natOfBits]
  rw [zero] at sub
  simp only [bitW_true, Nat.le_zero] at sub
  by_cases h : natOfBits b = 0
  · simp [h] at sub
    refine ⟨a,b,?_,by simp [next,h]⟩
    run_proc [round]
    erw [sub]; rfl
  · obtain ⟨v,div,hr⟩ := den_divide (Θ := Θ) b t a z (by omega)
    simp [h] at sub
    refine ⟨b,v,?_,by simp [next,h,hr]⟩
    run_proc [round]
    erw [sub]; simp; erw [div]; rfl

private theorem preserves (a b : ℕ) :
    Nat.gcd (next a b).1 (next a b).2 = Nat.gcd a b := by
  by_cases h : b=0
  · simp [next,h]
  · simp only [next,ite_eq_right h]
    rw [Nat.gcd_comm a b,Nat.gcd_rec b a,Nat.gcd_comm]

private theorem shrink (a b k : ℕ) (small : b < 2^(k+1)) :
    (next (next a b).1 (next a b).2).2 < 2^k := by
  rw [pow_succ] at small
  by_cases hb : b=0
  · simp [next,hb]
  by_cases hr : a%b=0
  · simp [next,hb,hr]
  simp only [next,ite_eq_right hb,ite_eq_right hr]
  have bound := Nat.mod_lt a (by omega : 0<b)
  have bound' := Nat.mod_lt b (by omega : 0<a%b)
  by_cases h : a%b ≤ 2^k
  · omega
  rw [Nat.mod_eq_sub_mod bound.le, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Every pair of n-bit integers reaches its gcd in at most 2n Euclidean
rounds. The second register is zero on return, including on zero inputs. -/
public theorem den_gcd (a b : Fin n → Word) :
    ∃ u v, ⟦gcd (Θ := Θ)⟧ {} { a,b } = .done { a := u,b := v } ∧
      natOfBits u = Nat.gcd (natOfBits a) (natOfBits b) ∧ natOfBits v = 0 := by
  run_proc [gcd]
  let I := fun (i : ℕ) (s : (Fin n → Word) × (Fin n → Word) × Unit) =>
    Nat.gcd (natOfBits s.1) (natOfBits s.2.1) = Nat.gcd (natOfBits a) (natOfBits b) ∧
    natOfBits s.2.1 < 2^(n-i)
  have start : I 0 (a,b,()) := ⟨rfl,natOfBits_lt _⟩
  obtain ⟨⟨u,v,⟨⟩⟩,done,eq,small⟩ := forM_inv (f := fun (_ : Fin n) s =>
    ITree.bind (⟦round (Θ := Θ)⟧ {} { a := s.1,b := s.2.1 }) fun y =>
      ITree.map (fun x => (x.1,x.2.1,s.2.2))
        (⟦round (Θ := Θ)⟧ {} { a := y.1,b := y.2.1 }))
    I start (by
      intro i st hi
      obtain ⟨a',b',⟨⟩⟩ := st
      obtain ⟨eq,small⟩ := hi
      obtain ⟨u,v,first,h⟩ := den_round (Θ := Θ) a' b'
      obtain ⟨z,w,second,h'⟩ := den_round (Θ := Θ) u v
      refine ⟨(z,w,()),?_,?_,?_⟩
      · rw [first]; change ITree.map _ _ = _; rw [second]; rfl
      · change Nat.gcd (natOfBits z) (natOfBits w) = _
        calc
          _ = Nat.gcd (natOfBits u) (natOfBits v) :=
            (congrArg (fun p => Nat.gcd p.1 p.2) h').trans (preserves _ _)
          _ = Nat.gcd (natOfBits a') (natOfBits b') :=
            (congrArg (fun p => Nat.gcd p.1 p.2) h).trans (preserves _ _)
          _ = _ := eq
      · have hk : n-i.val = (n-(i.val+1))+1 := by omega
        have hs := shrink (natOfBits a') (natOfBits b') (n-(i.val+1)) (hk ▸ small)
        rw [← h, ← h'] at hs
        exact hs)
  change natOfBits v < 2^(n-n) at small
  have zero : natOfBits v = 0 := by simpa using small
  exact ⟨u,v,done,by simpa [zero] using eq,zero⟩

end Crypto.Complexity.Factoring.WordGCD
