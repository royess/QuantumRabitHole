/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/- QuantumRabitHole extraction: resource declarations from CryptoDefs.Problem. -/
module

public import CryptoDefs.Foundations

namespace Crypto

variable {Ω Ξ : Type}

/-! ## Resources. A memory access is one step however large the memory: read `time` with `space` and input length -/

/-- Bounds on a run; the program sees none of them, and by default it may take qubits. -/
public structure Resources : Type where
  /-- worst-case steps plus text and parameters; a gate is one step, far from its wall time -/
  time : ℕ
  /-- qubits in use at one time, an oracle's own workspace aside -/
  qubits : ℕ∞ := ⊤
  /-- words (text included) and qubits; input is free until overwritten; written output counts -/
  space : ℕ∞ := ⊤
  /-- calls, classical and coherent, of the names that are counted -/
  queries : ℕ∞ := ⊤
  /-- layers of one measurement-free episode; freed qubits restart, so not attained with `qubits` -/
  depth : ℕ∞ := ⊤

/-- The machine never holds more than `N` qubits. -/
@[expose] public def Prog.QubitsWithin [DecidableEq Ω] [DecidableEq Ξ] (ar : Arity Ω Ξ) (P : Prog Ω Ξ) (ps : List ℕ)
    (N : ℕ∞) : Prop :=
  ∀ (O : Oracle ar) (R : QOracle ar) (input : List Word) (fuel : ℕ),
    ∀ r ∈ exec ar O R fuel (Cfg.start P ps input []), r.1.bank.W ≤ N

/-! Branches of weight 0 count, and an oracle may answer one query differently each time: a host may answer so. -/

/-- Started with parameters `ps`, `P` keeps to `B` on every input, whatever the oracles answer. -/
public structure Prog.Uses [DecidableEq Ω] [DecidableEq Ξ] [Fintype Ω] [Fintype Ξ] (P : Prog Ω Ξ) (ar : Arity Ω Ξ)
    (ps : List ℕ) (B : Resources) (counted : Ω → Bool := fun _ => true) : Prop where
  qubits : P.QubitsWithin ar ps B.qubits
  halts : ∀ (O : Oracle ar) (R : QOracle ar) (input : List Word), ∀ r ∈ P.run ar O R ps B.time input 0,
    r.halted ∧ r.cost ≤ B.time ∧ r.space ≤ B.space ∧ r.depth ≤ B.depth ∧
      (∑ o with counted (o.elim id ar.emb), r.calls o : ℕ) ≤ B.queries

end Crypto
