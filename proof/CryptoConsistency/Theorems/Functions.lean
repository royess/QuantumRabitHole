/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/- QuantumRabitHole extraction: retain the string time and space equivalences used by the class proofs. -/
module

public import ConsistencyDefs.Strings
public import ConsistencyDefs.Turing
import CryptoConsistency.MachineToTuring.Programs
import CryptoConsistency.TuringToMachine.InSpace
import CryptoConsistency.TuringToMachine.InTime

/-! # The machine computes the functions that Turing machines compute -/

namespace Crypto.Complexity

/-! ## Polynomial time and space -/

/-- The machine and Turing machines compute the same string functions in polynomial time. -/
public theorem polyTimeStr_iff {f : List Bool → List Bool} : Machine.PolyTimeStr f ↔ TM2.PolyTimeStr f :=
  ⟨MachineToTuring.polyTimeStr, TuringToMachine.polyTimeStr⟩

/-- The machine and Turing machines compute the same string functions in polynomial space. -/
public theorem polySpaceStr_iff {f : List Bool → List Bool} : Machine.PolySpaceStr f ↔ TM2.PolySpaceStr f :=
  ⟨MachineToTuring.polySpaceStr, fun h => (TuringToMachine.polySpaceExpTimeStr h).polySpaceStr⟩

end Crypto.Complexity
