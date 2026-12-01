/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/- QuantumRabitHole extraction: retain the clock lemma used in the BQP equality. -/
module

public import ConsistencyDefs.Classes
public import Crypto.Spec.Solves
import CryptoConsistency.BoundedError.BQP
import CryptoConsistency.CircuitToMachine.Program
import CryptoConsistency.Languages.Deciding

/-! # A clock: what is won in polynomial time is solved in polynomial time

For decision problems without oracle. The coin is replaced, by a tape or by qubits, and the program without oracles is
stopped in time, by a Turing machine or by a circuit. -/

namespace Crypto.Complexity

open Prog

variable {k : Model} {K : Language Bool} {p : ℕ → ℝ}

/-- A program that does not use the coin, but may use qubits, does as well and always keeps to its time. -/
public theorem WonBy.clock_withCoin (h : WonBy k p (decision K)) : ∃ (Q : Prog Empty Empty) (d : ℕ),
    Q.withCoin.Solves (decision K) (fun n => { time := poly d n }) p :=
  have ⟨_, uniform, _, good⟩ := h.exists_family
  have ⟨Q, d, time, same⟩ := uniform.exists_decider
  ⟨Q, d, solves_withCoin_iff.2 ⟨time, fun x => (good x).trans_eq (same x _).symm⟩⟩

end Crypto.Complexity
