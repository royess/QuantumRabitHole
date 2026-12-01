module

public import CryptoConsistency.Factoring.WordModular
public import Crypto.Lang.Program.Surface
public import Crypto.Words.Memory
import Batteries.Data.BitVec.Lemmas
public import Crypto.Lang.Program.Poly
public import CryptoConsistency.MachineToCircuit.Family
import CryptoConsistency.Strings.Input
import CryptoConsistency.Languages.Chance
import CryptoConsistency.Models.Circuits
import CryptoConsistency.UniformFamilies

/-! # A single polynomial-time program for modular powers on packed inputs

The input is a little-endian bit string containing three equal-width fields:
modulus, base, and exponent. Any trailing bits are ignored. -/

namespace Crypto.Complexity.Factoring.PowerProgram
open Crypto.Lang WordModular WordArithmetic

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {n : ℕ}

@[expose] public proc packLow {n : ℕ} (size n) (in x : vec n) (var out : vec (words n)) :=
  var norm : vec n
  for b in x, t in norm do t := b &&& 1
  packBits (le_words_mul n) norm out

private theorem den_packLow (v : Fin n → Word) (out : Fin (words n) → Word) :
    ⟦packLow (Θ := Θ)⟧ { x := v } { out } =
      .done { out := wordsOfBits (words n) (BitVec.ofNat n (natOfBits v)) } := by
  run_proc [packLow]
  have hd (i : Fin n) : v i &&& 1 = bitW ((natOfBits v).testBit i) := by
    rw [value_bit]; simpa using shiftRight_and_one (v i) 0
  rw [den_packBits_of _ _ hd]
  have e : (BitVec.ofFnLE fun i : Fin n => (natOfBits v).testBit i) = BitVec.ofNat n (natOfBits v) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi,BitVec.getLsbD_ofFnLE,-BitVec.getLsbD_eq_getElem]
    change _ = ((natOfBits v) % 2^n).testBit i
    rw [Nat.mod_eq_of_lt (natOfBits_lt v)]
  rw [e]; rfl

@[expose] public proc power {n : ℕ} (size n) (in x : vec (words n)) (var out : vec (words (n/3))) using noOracle :=
  var bits : vec n
  var result : vec (n/3)
  unpackBits (le_words_mul n) x bits
  powMod bits[0 ..+ n/3] bits[n/3 ..+ n/3] bits[2*(n/3) ..+ n/3] result
  packLow result out

/-- The integer represented by the selected input field. -/
@[expose] public def field (w offset X : ℕ) :=
  natOfBits (fun i : Fin w => bitW (X.testBit (offset+i)))

private theorem den_power (x : Fin (words n) → Word) (out : Fin (words (n/3)) → Word) :
    let f := fun j => field (n/3) (j*(n/3)) (natOfWords x)
    1 < f 0 → f 1 < f 0 →
    ⟦power⟧ { x } { out } = .done { out := wordsOfBits (words (n/3)) (BitVec.ofNat (n/3) ((f 1)^(f 2) % f 0)) } := by
  intro f hd ha
  run_proc [power,den_unpackBits]
  let bits := fun j (i : Fin (n/3)) => bitW ((natOfWords x).testBit (j+i))
  have D : 1 < natOfBits (bits 0) := by simpa [bits,f,field] using hd
  have A : natOfBits (bits (n/3)) < natOfBits (bits 0) := by simpa [bits,f,field] using ha
  obtain ⟨z,hz,eq⟩ := den_powMod (Θ := noOracle) _ _ (fun _ => 0) (bits (2*(n/3))) D A
  erw [hz]
  change ITree.map _ (⟦packLow⟧ { x := z } { out }) = _
  rw [den_packLow,eq]
  simp [f,field,bits]

@[expose] public def algorithm : PolyProgram (fun _ => noOracle) (fun _ => []) (fun n => words (n/3)) where
  main n :=
    { layout := layout%
      body := power (n := n)
      result := place% (var out) => out }
  poly := by
    have width : PolyBd (fun n => n/3) := PolyBd.var.of_le fun _ => Nat.div_le_self _ _
    have := poly_powMod (sig := fun _ => noOracle) width width
    poly_stmt

/-- Fixed oracle-free machine text for the modular power computation. -/
@[expose] public def program : Prog Empty Empty := algorithm.program.prog

public theorem timed : ∃ c, (∀ n, program.Uses .empty [n] { time := poly c n }) ∧
    ∀ n (l : List Word),
    let x := fun i : Fin (words n) => (memOf l) i
    let f := fun j => field (n/3) (j*(n/3)) (natOfWords x)
    1 < f 0 → f 1 < f 0 →
    program.timed .empty [n] 0 (poly c n) l (n/3) =
      .done (BitVec.ofNat (n/3) ((f 1)^(f 2) % f 0)) := by
  obtain ⟨c,h⟩ := algorithm.exists_timed (ar := fun _ => .empty) (fun _ => rfl) fun _ => Subsingleton.elim ..
  refine ⟨c,fun n => Prog.uses_time_iff.2 (h n).1,?_⟩
  intro n l x f hd ha
  rw [program,(h n).2 _ _ le_rfl]
  simp only [Main.den,algorithm,Layout.readR,Homes.read,Home.read,Home.cells,memFrom_zero]
  let old := (algorithm.main n).layout.readW (memOf l)
  have input : Shape.read (memOf l) (.vec (words n) .one) 0 = x := by
    funext i; simp [Shape.read,x]
  rw [input]
  change ITree.map _ (ITree.map _ (⟦power⟧ { x } { out := old.1 })) = _
  rw [den_power x _ hd ha]
  change ITree.done (bitsOfWords _ (wordsOfBits _ _)) = _
  rw [bitsOfWords_wordsOfBits]
  · rw [BitVec.setWidth_eq]
  · simpa [Nat.mul_comm] using le_words_mul (n/3)

/-- Interpret the packed input to the circuit as three little-endian fields. -/
@[expose] public def inputField (x : List Bool) (j : ℕ) :=
  field (x.length/3) (j*(x.length/3))
    (natOfWords fun i : Fin (words x.length) => memOf (inputWords x) i)

/-- Three equal-width fields in little-endian order. -/
@[expose] public def encode {w : ℕ} (d a x : BitVec w) : List Bool := bitList ((x ++ a) ++ d)

@[simp] public theorem length_encode {w : ℕ} (d a x : BitVec w) : (encode d a x).length = 3*w := by
  simp [encode,length_bitList]; omega

private theorem inputField_eq {w : ℕ} {x : List Bool} (len : x.length/3 = w) (j : ℕ) (v : BitVec w)
    (bits : ∀ i : Fin w, x.getD (j*w+i) false = v.getLsbD i) : inputField x j = v.toNat := by
  unfold inputField field
  rw [len]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · let k : Fin w := ⟨i,hi⟩
    rw [show i = k.val from rfl,value_bit]
    rw [testBit_natOfWords_input x le_rfl,bits]
    change (bitW (v.getLsbD k)).getLsbD 0 = v.getLsbD k
    cases v.getLsbD k <;> decide
  · have high : 2^w ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((natOfBits_lt _).trans_le high),Nat.testBit_lt_two_pow (v.isLt.trans_le high)]

public theorem fields_encode {w : ℕ} (d a x : BitVec w) :
    inputField (encode d a x) 0 = d.toNat ∧ inputField (encode d a x) 1 = a.toNat ∧
    inputField (encode d a x) 2 = x.toNat := by
  have len : (encode d a x).length/3=w := by simp
  have read (i : ℕ) (hi : i<3*w) :
      (encode d a x).getD i false = ((x++a)++d).getLsbD i := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp [encode,bitList]
  refine ⟨inputField_eq len 0 d ?_,inputField_eq len 1 a ?_,inputField_eq len 2 x ?_⟩
  all_goals intro i; rw [read _ (by omega)]
  · simp [BitVec.getLsbD_append,i.isLt]
  · simp [BitVec.getLsbD_append,i.isLt]
  · simp [BitVec.getLsbD_append,-BitVec.getLsbD_eq_getElem, show ¬ 2*w+i.val < w by omega,
      show 2*w+i.val-w = w+i.val by omega]

/-- A polynomial-size uniform circuit family computes the whole modular
power deterministically on basis inputs. This family is obtained from the
verified RAM algorithm via the upstream uniform machine simulation. -/
public theorem exists_circuits : ∃ C : ℕ → QCirc, TM2.Uniform C ∧
    (∃ c, ∀ n, (C n).size ≤ poly c n) ∧
    ∀ (x : List Bool) (y : BitVec (x.length/3)), 1 < inputField x 0 → inputField x 1 < inputField x 0 →
      (C x.length).outProb x y =
        if BitVec.ofNat (x.length/3) ((inputField x 1)^(inputField x 2)%inputField x 0) = y then 1 else 0 := by
  obtain ⟨c,within,run⟩ := timed
  obtain ⟨C,uniform,_,sim⟩ := MachineToCircuit.exists_family program .var (.poly c) (.div .var 3)
  refine ⟨C,uniform,uniform.exists_size_le,?_⟩
  intro x y hd ha
  have total : ∑ z : BitVec (x.length/3), (C x.length).outProb x z = 1 :=
    (Finset.sum_fiberwise ..).trans ((C x.length).nsq_final x)
  have e := outProb_eq_of_le (Prog.uses_time_iff.1 (within x.length)) total
    (fun z => sim (N := x.length) (T := poly c x.length) (x := x) rfl le_rfl z) y
  rw [← e,outProb_eq_mean,run _ _ hd ha]
  simp [inputField]

/-- Uniform circuits indexed by total input length; the same circuit handles
every modulus, base and exponent of the indicated width. -/
public theorem exists_encoded : ∃ C : ℕ → QCirc, TM2.Uniform C ∧
    (∃ c, ∀ n, (C n).size ≤ poly c n) ∧
    ∀ w (d a e y : BitVec w), 1 < d.toNat → a.toNat < d.toNat →
      (C (3*w)).outProb (encode d a e) y =
        if BitVec.ofNat w (a.toNat^e.toNat%d.toNat) = y then 1 else 0 := by
  obtain ⟨C,uniform,size,run⟩ := exists_circuits
  refine ⟨C,uniform,size,?_⟩
  intro w d a e y hd ha
  let x := encode d a e
  obtain ⟨h₀,h₁,h₂⟩ := fields_encode d a e
  have time {k : ℕ} (hk : k=x.length/3) (z : BitVec k) :
      (C x.length).outProb x z =
        if BitVec.ofNat k (a.toNat^e.toNat%d.toNat) = z then 1 else 0 := by
    subst k
    simpa only [x,h₀,h₁,h₂] using run x z (h₀ ▸ hd) (h₁ ▸ h₀ ▸ ha)
  simpa only [x,length_encode] using time (by simp [x]) y

/-- The simulator must read even the last exponent bit: with base zero,
a zero exponent gives one while a single high exponent bit gives zero. -/
public theorem full_width {C : QCirc} {w : ℕ} (hw : 2 ≤ w)
    (correct : ∀ d a e y : BitVec w, 1 < d.toNat → a.toNat < d.toNat →
      C.outProb (encode d a e) y = if BitVec.ofNat w (a.toNat^e.toNat%d.toNat) = y then 1 else 0) :
    3*w ≤ C.width := by
  by_contra! small
  let d := BitVec.ofNat w 2
  let e := BitVec.ofNat w (2^(w-1))
  have cap : 2<2^w := by have := Nat.pow_le_pow_right (n := 2) (by decide) hw; omega
  have cap' : 2^(w-1)<2^w := Nat.pow_lt_pow_right (by decide) (by omega)
  have dv : d.toNat=2 := Nat.mod_eq_of_lt cap
  have ev : e.toNat=2^(w-1) := Nat.mod_eq_of_lt cap'
  have zero := correct d 0 0 1 (by omega) (by simp [dv])
  have high := correct d 0 e 1 (by omega) (by simp [dv])
  have one : (0 : BitVec w) ≠ 1 := by
    intro eq
    have h := congrArg BitVec.toNat eq
    simp [Nat.mod_eq_of_lt (by omega : 1<2^w)] at h
  have lo : C.outProb (encode d 0 0) (1 : BitVec w) = 1 := by simpa [dv] using zero
  have hi : C.outProb (encode d 0 e) (1 : BitVec w) = 0 := by
    simpa [ev,dv,zero_pow (by positivity : 2^(w-1) ≠ 0),show w ≠ 0 by omega] using high
  have input : QCirc.inputWord C.width (encode d 0 0) = QCirc.inputWord C.width (encode d 0 e) := by
    apply congrArg BitVec.ofFnLE
    funext i
    have h : i.val < 3*w := by omega
    rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h)]
    simp only [encode,bitList,List.getElem_map,List.getElem_range,BitVec.getLsbD_append]
    by_cases h₀ : i.val < w
    · simp [h₀]
    by_cases h₁ : i.val-w < w
    · simp [h₀,h₁]
    · have diff : i.val-w-w ≠ w-1 := by omega
      simp [h₀,h₁,BitVec.getLsbD,ev,Nat.testBit_two_pow_of_ne (Ne.symm diff)]
  simp only [QCirc.outProb,QCirc.final,input] at lo hi
  linarith

end Crypto.Complexity.Factoring.PowerProgram
