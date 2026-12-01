/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/- QuantumRabitHole extraction: retain the four class equalities and their joint statement. -/
module

public import ConsistencyDefs.Circuits
public import ConsistencyDefs.Classes
import CryptoConsistency.BoundedError.BQP
import CryptoConsistency.BoundedError.Clock
import CryptoConsistency.Coins.Draw
import CryptoConsistency.Coins.Tape
import CryptoConsistency.Deterministic.P
import CryptoConsistency.Deterministic.PSPACE
import CryptoConsistency.Languages.Inclusions
import CryptoConsistency.Theorems.Functions

/-! # The classes of the machine are those of Turing machines and circuits

Explicit bounds on the overhead, for every running time, are in `turing_simulates_machine` and
`circuits_simulate_machine`. -/

namespace Crypto.Complexity

variable {L : Language Bool}

/-! ## Against Turing machines and circuits -/

open Classical in
/-- P by string functions: the machine puts out the verdict as a string of one bit. -/
public theorem mem_P_iff_polyTimeStr : L ∈ Machine.P ↔ Machine.PolyTimeStr fun x => [decide (x ∈ L)] := by
  simp only [mem_P_iff_bitList, bitList_verdictBit]

/-- P on the machine is P. -/
public theorem P_eq : Machine.P = TM2.P := Set.ext fun _ => mem_P_iff_polyTimeStr.trans polyTimeStr_iff

/-- BPP on the machine is BPP. -/
public theorem BPP_eq : Machine.BPP = TM2.BPP := by
  have cast {q : ℚ} : (2 / 3 : ℝ) ≤ q ↔ 2 / 3 ≤ q := by rw [← Rat.cast_le (K := ℝ)]; norm_num
  simp only [TM2.BPP, ← cast, ← P_eq]
  exact Set.ext fun _ => ⟨fun h => h.won.exists_predicate, fun ⟨_, hK, _, h⟩ => .of_predicate hK h⟩

open Classical in
/-- PSPACE by string functions: no coin, and bounds on the words of the input only. -/
public theorem mem_PSPACE_iff_polySpaceStr : L ∈ Machine.PSPACE ↔ Machine.PolySpaceStr fun x => [decide (x ∈ L)] :=
  ⟨fun h => (PutsVerdict.of_wonAtZero h.won.atZero).polySpaceStr, fun h => mem_PSPACE_of_turing (polySpaceStr_iff.1 h)⟩

/-- PSPACE on the machine is PSPACE. -/
public theorem PSPACE_eq : Machine.PSPACE = TM2.PSPACE :=
  Set.ext fun _ => mem_PSPACE_iff_polySpaceStr.trans polySpaceStr_iff

/-- BQP needs no coin: a program without oracles halts in polynomial time, mostly with the verdict. -/
public theorem mem_BQP_iff : L ∈ Machine.BQP ↔ ∃ (P : Prog Empty Empty) (c : ℕ),
    (∀ n, P.Uses .empty [n] { time := poly c n }) ∧
      ∀ x, 2 / 3 ≤ Machine.outProb P (poly c x.length) x (verdictBit L x) := by
  simp only [Prog.uses_time_iff]
  exact ⟨fun h => h.won.clock_withCoin.imp fun _ => .imp fun _ => solves_withCoin_iff.1,
    fun ⟨_, c, h⟩ => ⟨_, c, trivial, solves_withCoin_iff.2 h⟩⟩

/-- BQP on the machine is BQP. -/
public theorem BQP_eq : Machine.BQP = TM2.BQP :=
  Set.ext fun _ => by simp only [mem_BQP_iff, Prog.uses_time_iff, TM2.mem_BQP_iff]

/-- P, BPP, PSPACE and BQP on the machine are those of Turing machines and uniform circuits. -/
public theorem machine_eq_standard :
    Machine.P = TM2.P ∧ Machine.BPP = TM2.BPP ∧ Machine.PSPACE = TM2.PSPACE ∧ Machine.BQP = TM2.BQP :=
  ⟨P_eq, BPP_eq, PSPACE_eq, BQP_eq⟩

end Crypto.Complexity
