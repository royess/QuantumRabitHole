module

public import CryptoConsistency.Factoring.WordDivision

/-! # Modular multiplication and powering on arbitrary-width word registers -/

namespace Crypto.Complexity.Factoring.WordModular
open Crypto.Lang WordDivision WordArithmetic

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {n m : ℕ}

/-- Process one multiplier bit by doubling the partial product and optionally
adding the multiplicand. Both operations reduce immediately. -/
@[expose] public proc mulBit {n : ℕ} (size n) (in d a : vec n) (in b : word) (var r : vec n) :=
  var q : word
  digit d 0 r q
  if (b &&& 1) ≠ 0 then addReduce d a 0 r q

@[expose] public proc mulMod {n m : ℕ} (size n m) (in d a : vec n) (in x : vec m) (var r : vec n) :=
  fill 0 r
  for b in rev x do mulBit d a b r

public theorem poly_mulMod {sig : ℕ → QSig Ω Ξ} {nw mw : ℕ → ℕ} (hn : PolyBd nw) (hm : PolyBd mw) :
    Stmt.Poly fun i => mulMod (Θ := sig i) (n := nw i) (m := mw i) := by
  have := poly_digit (sig := sig) hn
  have := poly_addReduce (sig := sig) hn
  have : Stmt.Poly fun i => mulBit (Θ := sig i) (n := nw i) := by poly_stmt
  poly_stmt

private theorem den_mulBit (d a r : Fin n → Word) (b : Word)
    (ha : natOfBits a < natOfBits d) (hr : natOfBits r < natOfBits d) :
    ∃ z, ⟦mulBit (Θ := Θ)⟧ { d,a,b } { r } = .done { r := z } ∧
      natOfBits z = (2*natOfBits r+(b.getLsbD 0).toNat*natOfBits a)%natOfBits d := by
  obtain ⟨u,hd,hu⟩ := den_digit (Θ := Θ) r d false 0 hr
  simp only [Bool.toNat_false,Nat.add_zero,bitW_false] at hd hu
  have mask : b &&& 1 = bitW (b.getLsbD 0) := by simpa using shiftRight_and_one b 0
  cases hb : b.getLsbD 0
  · refine ⟨u,?_,by simpa using hu⟩
    run_proc [mulBit,hd,mask,hb]
    rfl
  · have small : natOfBits u < natOfBits d := hu ▸ Nat.mod_lt _ (by omega)
    obtain ⟨z,add,hz⟩ := den_addReduce (Θ := Θ) u a d false _ (by simp; omega)
    refine ⟨z,?_,?_⟩
    · run_proc [mulBit,hd,mask,hb]
      erw [add]; rfl
    · simpa [hu,Nat.mod_add_mod] using hz

private theorem scan {F : Fin m → (Fin n → Word) → Comp Θ ((Fin n → Word) × Unit)}
    (x : Fin m → Word) (r : Fin n → Word) (value : ℕ → ℕ) (start : natOfBits r = value 0)
    (step : ∀ i z, natOfBits z = value (natOfBits x / 2^(i.rev.val+1)) →
      ∃ u, F i z = .done (u,()) ∧ natOfBits u = value (natOfBits x/2^i.rev.val)) :
    ∃ z, forM (fun i (s : (Fin n → Word) × Unit) => F i s.1) (r,()) = .done (z,()) ∧
      natOfBits z = value (natOfBits x) := by
  obtain ⟨⟨z,⟨⟩⟩,hd,hr⟩ := forM_inv (f := fun i (s : (Fin n → Word) × Unit) => F i s.1)
    (fun k s => natOfBits s.1 = value (natOfBits x/2^(m-k)))
    (s := (r,())) (by simpa [Nat.div_eq_of_lt (natOfBits_lt x)] using start) (by
      intro i s h
      have e : m-i.val = i.rev.val+1 := by dsimp [Fin.rev]; omega
      obtain ⟨z,hd,hr⟩ := step i s.1 (e ▸ h)
      exact ⟨(z,()),hd,hr⟩)
  exact ⟨z,hd,by simpa using hr⟩

public theorem den_mulMod (d a r : Fin n → Word) (x : Fin m → Word) (ha : natOfBits a < natOfBits d) :
    ∃ z, ⟦mulMod (Θ := Θ)⟧ { d,a,x } { r } = .done { r := z } ∧
      natOfBits z = (natOfBits x*natOfBits a)%natOfBits d := by
  run_proc [mulMod]
  apply scan (Θ := Θ) (F := fun i z => ITree.map (fun a => (a.1,())) (⟦mulBit⟧ { d,a,b := x i.rev } { r := z })) x (fun _ => 0) (fun t => (t*natOfBits a)%natOfBits d) (by simp [natOfBits])
  intro i z h
  obtain ⟨u,hd,hu⟩ := den_mulBit (Θ := Θ) d a z (x i.rev) ha (h ▸ Nat.mod_lt _ (by omega))
  refine ⟨u,?_,?_⟩
  · rw [hd]; rfl
  · rw [split_digit (natOfBits x) i.rev.val,value_bit,Nat.add_mul,Nat.mul_assoc]
    rw [hu,h]
    exact ((Nat.mod_modEq _ _).mul_left 2).add_right _

/-- Square the current residue, then multiply by the base for a set exponent bit. -/
@[expose] public proc powBit {n : ℕ} (size n) (in d a : vec n) (in b : word) (var r : vec n) :=
  var tmp : vec n
  mulMod d r r tmp
  if (b &&& 1) ≠ 0 then mulMod d a tmp r
  else copy tmp r

@[expose] public proc setOne {n : ℕ} (size n) (var r : vec n) :=
  var carry : word
  fill 0 r
  increment r carry

@[expose] public proc powMod {n m : ℕ} (size n m) (in d a : vec n) (in x : vec m) (var r : vec n) :=
  setOne r
  for b in rev x do powBit d a b r

public theorem poly_powMod {sig : ℕ → QSig Ω Ξ} {nw mw : ℕ → ℕ} (hn : PolyBd nw) (hm : PolyBd mw) :
    Stmt.Poly fun i => powMod (Θ := sig i) (n := nw i) (m := mw i) := by
  have := poly_mulMod (sig := sig) hn hn
  have : Stmt.Poly fun i => powBit (Θ := sig i) (n := nw i) := by poly_stmt
  poly_stmt

private theorem den_powBit (d a r : Fin n → Word) (b : Word)
    (ha : natOfBits a < natOfBits d) (hr : natOfBits r < natOfBits d) :
    ∃ z, ⟦powBit (Θ := Θ)⟧ { d,a,b } { r } = .done { r := z } ∧
      natOfBits z = (natOfBits r^2 * natOfBits a^(b.getLsbD 0).toNat)%natOfBits d := by
  let zero : Fin n → Word := fun _ => 0
  obtain ⟨u,square,hu⟩ := den_mulMod (Θ := Θ) d r zero r hr
  have mask : b &&& 1 = bitW (b.getLsbD 0) := by simpa using shiftRight_and_one b 0
  cases hb : b.getLsbD 0
  · refine ⟨u,?_,by simpa [pow_two] using hu⟩
    run_proc [powBit,mask,hb]
    erw [square]; rfl
  · obtain ⟨z,prod,hz⟩ := den_mulMod (Θ := Θ) d a r u ha
    refine ⟨z,?_,by simpa [hu,Nat.mod_mul_mod,pow_two] using hz⟩
    run_proc [powBit,mask,hb]
    erw [square]; change ITree.map _ (ITree.map _ _) = _; erw [prod]; rfl

public theorem den_setOne (r : Fin n → Word) (room : 1 < 2^n) :
    ∃ one, ⟦setOne (Θ := Θ)⟧ {} { r } = .done { r := one } ∧ natOfBits one = 1 := by
  let zero : Fin n → Word := fun _ => 0
  obtain ⟨one,c,init,sum⟩ := den_increment (Θ := Θ) zero 0
  have empty : natOfBits zero = 0 := by simp [zero,natOfBits]
  rw [empty] at sum
  have oneVal : natOfBits one = 1 := by cases c <;> simp only [Bool.toNat_false,Bool.toNat_true,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero] at sum <;> omega
  have setup : ⟦setOne (Θ := Θ)⟧ {} { r } = .done { r := one } := by
    run_proc [setOne]; erw [init]; rfl
  exact ⟨one,setup,oneVal⟩

/-- The binary exponent, base and modulus are all runtime inputs. -/
public theorem den_powMod (d a r : Fin n → Word) (x : Fin m → Word)
    (hd : 1 < natOfBits d) (ha : natOfBits a < natOfBits d) :
    ∃ z, ⟦powMod (Θ := Θ)⟧ { d,a,x } { r } = .done { r := z } ∧
      natOfBits z = natOfBits a^natOfBits x % natOfBits d := by
  obtain ⟨one,setup,oneVal⟩ := den_setOne (Θ := Θ) r (hd.trans (natOfBits_lt d))
  run_proc [powMod,setup]
  apply scan (Θ := Θ) (F := fun i z => ITree.map (fun a => (a.1,()))
    (⟦powBit⟧ { d,a,b := x i.rev } { r := z })) x one
    (fun t => natOfBits a^t % natOfBits d) (by simpa [Nat.mod_eq_of_lt hd] using oneVal)
  intro i z h
  obtain ⟨u,step,hu⟩ := den_powBit (Θ := Θ) d a z (x i.rev) ha (h ▸ Nat.mod_lt _ (by omega))
  refine ⟨u,?_,?_⟩
  · rw [step]; rfl
  · rw [split_digit (natOfBits x) i.rev.val,value_bit,pow_add,Nat.mul_comm 2, pow_mul,hu,h]
    exact (((Nat.mod_modEq _ _).pow 2).mul_right _)

end Crypto.Complexity.Factoring.WordModular
