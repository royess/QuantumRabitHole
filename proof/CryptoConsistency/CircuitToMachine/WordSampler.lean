/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/- Adapted for an input-length output string and joint readout. -/
module

public import CryptoConsistency.CircuitToMachine.Sampling
public import CryptoConsistency.CircuitToMachine.Describer
public import CryptoConsistency.Languages.Chance
import Crypto.Machine.Resources
import CryptoConsistency.Strings.Input
import Batteries.Data.BitVec.Lemmas
import Crypto.Lang.Program.Surface
public import Crypto.Words.Memory

namespace Crypto.Complexity.CircuitToMachine

open Crypto.Lang ITree Crypto.Comp Matrix Quantum

variable {n B : ℕ} {F : noOracle.QOracle} {d : Fin B → Word} {C : QCirc} {rest : List Word}

/-- Load the input on zero wires, apply the described circuit, and read the bank. -/
@[expose] public proc loadAndSample {n B : ℕ} (room : n ≤ B) (size n B) (in d : vec B)
    (in bits : vec n) (var out : vec (B + 3)) (wire q : vec (B + 3)) using noOracle :=
  flipBits bits q[0 ..+ n]
  sampleRegister d out q

private def loadBits (x : List Bool) (q : Basis [.bits (B + 3)]) : Basis [.bits (B + 3)] :=
  (fun i => q.1 i ^^ x.getD i false, ())

private theorem actsOn_loadAndSample (hd : List.ofFn d = C.words ++ rest) (room : n ≤ B)
    {x : List Bool} (hx : x.length = n) (out : Fin (B + 3) → Word) :
    ActsOn F [.bits (B + 3)] (⟦loadAndSample room⟧ { d, bits := fun i => bitW (x.getD i false) } { out })
      (fun z : Fin (B + 3) → Bool => (Basis.head (.bits (B + 3)) []).lift (single z z 1) *
        register C (width_le_of_words hd) * funMatrix (loadBits x))
      fun z => (fun i => bitW (z i), ()) := by
  refine ActsOn.congr (AppliesOn.bind (.invoke (Circ.Reversible.of_plain F _ (C := flipBits (n := n)) rfl).appliesOn)
    (.invoke (actsOn_sampleRegister hd out))) (fun z => ?_) fun _ => rfl
  rw [Args.Distinct.lift_var, Lens.lift_funMatrix]
  congr 2
  refine funext fun q => Prod.ext (funext fun j => ?_) rfl
  have past (h : ¬j < n) : x[j.1]? = none := List.getElem?_eq_none (by omega)
  have set := @bitW_eq_zero
  by_cases j < n <;> simp [loadBits, Lens.modify, splice, slice, *]

private def lowBits {n B : ℕ} (room : n ≤ B) (z : Fin (B + 3) → Bool) (i : Fin n) :=
  z (i.castLE (room.trans (Nat.le_add_right B 3)))

proc loadAndPack {n B : ℕ} (room : n ≤ B) (size n B) (in d : vec B)
    (in bits : vec n) (var out : vec (words n)) (wire q : vec (B + 3)) using noOracle :=
  var measured : vec (B + 3)
  loadAndSample room d bits measured q
  packBits (le_words_mul n) measured[0 ..+ n] out

private theorem actsOn_loadAndPack (hd : List.ofFn d = C.words ++ rest) (room : n ≤ B)
    {x : List Bool} (hx : x.length = n) (out : Fin (words n) → Word) :
    ActsOn F [.bits (B + 3)] (⟦loadAndPack room⟧ { d, bits := fun i => bitW (x.getD i false) } { out })
      (fun z : Fin (B + 3) → Bool => (Basis.head (.bits (B + 3)) []).lift (single z z 1) *
        register C (width_le_of_words hd) * funMatrix (loadBits x))
      fun z => (wordsOfBits (words n) (toBV (lowBits room z)), ()) := by
  run_proc [loadAndPack]
  refine ActsOn.congr ((actsOn_loadAndSample hd room hx _).bind_applies (U := fun _ => 1) fun z => ?_) (fun z => ?_) (fun _ => rfl)
  · have hs (h : 0 + n ≤ B + 3) : slice 0 n h (fun i => bitW (z i)) = fun i => bitW (lowBits room z i) := by
      funext i
      simp [slice, lowBits, Fin.castLE]
    simp only [hs, den_packBits]
    exact .done _
  · simp

/-- Compute the description inside the machine, unpack the input, and pack the
low n measured bits back into the word representation. -/
proc sampleWords {n B : ℕ} (describe : Filling n B) (room : n ≤ B)
    (size n B) (in x : vec (words n)) (var out : vec (words n)) (wire idle : vec 0) using noOracle :=
  var bits : vec n
  var d : vec B
  describe d
  unpackBits (le_words_mul n) x bits
  fresh q : vec (B + 3) do loadAndPack room d bits out q

private theorem val_loadAndPack (hd : List.ofFn d = C.words ++ rest) (room : n ≤ B)
    (wide : n ≤ C.width) {x : List Bool} (hx : x.length = n) (out : Fin (words n) → Word) (y : BitVec n) :
    val ((close F (⟦loadAndPack room⟧ { d, bits := fun i => bitW (x.getD i false) } { out })).map
      fun s => if bitsOfWords n s.1 = y then 1 else 0) (Ket.zero (B + 3)) = C.outProb x y := by
  let start := loadBits (B := B) x (Basis.zero [.bits (B + 3)])
  have loaded : start = (fun i : Fin (B + 3) => x.getD i false, ()) :=
    Prod.ext (funext fun i => Bool.false_xor _) rfl
  have hC := (width_le_of_words hd).trans (Nat.le_add_right B 3)
  have input : (Basis.low hC).get start = QCirc.inputWord C.width x := by rw [loaded]; rfl
  have project (u : Basis [.bits (B + 3)]) :
      ((Basis.low hC).get u).setWidth n = toBV (lowBits room u.1) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [Basis.low_get, toBV, -BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofFnLE, lowBits, hi, hi.trans_le wide, Fin.castLE]
  have fit : min n n ≤ 64 * words n := by simpa [Nat.mul_comm] using le_words_mul n
  rw [(actsOn_loadAndPack hd room hx out).val_zero _, ← sum_register_bits (width_le_of_words hd) input y]
  simp only [← mulVec_mulVec, funMatrix_mulVec_single, Lens.nsq_lift_single, Finset.sum_filter,
    bitsOfWords_wordsOfBits _ fit, BitVec.setWidth_eq, Finset.mul_sum, project]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [start, mul_comm]

private theorem val_sampleWords (hd : List.ofFn d = C.words ++ rest) {describe : Filling n B}
    (den : ∀ old, ⟦describe⟧ {} (old, ()) = .done (d, ())) (room : n ≤ B) (wide : n ≤ C.width)
    {x : List Bool} (hx : x.length = n) {v : Fin (words n) → Word}
    (input : ∀ i, (natOfWords v).testBit i = x.getD i false) (out : Fin (words n) → Word) (y : BitVec n) :
    val ((close F (⟦sampleWords describe room⟧ { x := v } { out })).map
      fun s => if bitsOfWords n s.1 = y then 1 else 0) (Ket.zero 0) = C.outProb x y := by
  run_proc [sampleWords, den, den_unpackBits, input]
  rw [close_map, ITree.map_map, val_close_withFresh, close_map, ITree.map_map]
  exact val_loadAndPack hd room wide hx out y

private def capacity {C : ℕ → QCirc} (D : Describer C) : LenExpr := .add (.poly D.c) .var

private def sampler {C : ℕ → QCirc} (D : Describer C) :
    PolyProgram (fun _ => noOracle) (fun _ => [.vec 0 .one]) words where
  main n :=
    { layout := layout%
      body := sampleWords (D.stmt n ((capacity D).eval n)) (Nat.le_add_left ..)
      result := place% (var out) => out }
  poly := by
    have room := (capacity D).polyBd
    have := D.polyTime .var room
    have := poly_sampleRegister room
    poly_stmt

end Crypto.Complexity.CircuitToMachine

namespace Crypto.Complexity

open CircuitToMachine Crypto.Lang ITree Crypto.Comp Quantum

/-- One fixed oracle-free machine samples the low n output bits of each circuit
on its n-bit input. The same polynomial clock bounds all branches, including on
arbitrary word inputs. The width premise ensures the measured wires exist. -/
public theorem TM2.Uniform.exists_wordSampler {C : ℕ → QCirc} (h : TM2.Uniform C) (wide : ∀ n, n ≤ (C n).width) :
    ∃ (P : Prog Empty Empty) (c : ℕ), (∀ n, P.Uses .empty [n] { time := poly c n }) ∧
      ∀ (x : List Bool) (y : BitVec x.length),
        Machine.outProb P (poly c x.length) x y = (C x.length).outProb x y := by
  obtain ⟨D⟩ := exists_describer h
  obtain ⟨c, timed⟩ := (sampler D).exists_timed (ar := fun _ => .empty) (fun _ => rfl) fun _ => Subsingleton.elim ..
  refine ⟨_, c, fun n => Prog.uses_time_iff.2 (timed n).1, fun x y => ?_⟩
  obtain ⟨d, rest, hd, den⟩ := D.den (n := x.length) (B := (capacity D).eval x.length)
    (by simp [capacity, LenExpr.eval])
  rw [outProb_eq_mean, (timed _).2 _ x.length le_rfl, meanUnder_map, meanUnder_noAnswers nofun,
    Main.den, close_map, ITree.map_map]
  simp only [sampler, Layout.readR, Homes.read, Home.read, Home.cells, memFrom_zero]
  refine val_sampleWords hd den _ (wide _) rfl (fun i => ?_) _ y
  simpa using testBit_natOfWords_input x le_rfl i

end Crypto.Complexity
