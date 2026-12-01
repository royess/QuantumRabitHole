import LowBit
import QuantumRabitHole.Complexity

/- Pin the output of Lean's transitive axiom check for every public result demonstrated here. -/

/-- info: 'WordRAMExamples.lowBit_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WordRAMExamples.lowBit_correct

open Crypto.Complexity

/-- info: 'Crypto.Complexity.P_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms P_eq

/-- info: 'Crypto.Complexity.BPP_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BPP_eq

/-- info: 'Crypto.Complexity.PSPACE_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PSPACE_eq

/-- info: 'Crypto.Complexity.BQP_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BQP_eq

/-- info: 'Crypto.Complexity.machine_eq_standard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms machine_eq_standard
