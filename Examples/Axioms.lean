import LowBit
import Shor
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

/-- info: 'Shor.extract_factor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Shor.extract_factor

/-- info: 'Shor.factor_of_even_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shor.factor_of_even_period

/-- info: 'Shor.trial_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shor.trial_cubic

/-- info: 'Shor.bounded_error_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shor.bounded_error_cost

/-- info: 'Crypto.Complexity.TM2.Uniform.exists_wordSampler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TM2.Uniform.exists_wordSampler

/-- info: 'Shor.ideal_factor_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shor.ideal_factor_probability

/-- info: 'Crypto.Complexity.Factoring.ArithmeticCircuit.modExp_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Factoring.ArithmeticCircuit.modExp_basis

/-- info: 'Shor.ideal_bounded_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shor.ideal_bounded_error

/-- info: 'Crypto.Complexity.Factoring.FourierMatrix.born_marginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Factoring.FourierMatrix.born_marginal

/-- info: 'Shor.translation_bounded_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shor.translation_bounded_error

/-- info: 'Crypto.Complexity.Factoring.ProbeCircuit.apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Complexity.Factoring.ProbeCircuit.apply

/-- info: 'Crypto.Complexity.Factoring.TranslationFactoring.readout_gates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Complexity.Factoring.TranslationFactoring.readout_gates

/-- info: 'Crypto.Complexity.Factoring.WordDivision.den_divide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Complexity.Factoring.WordDivision.den_divide

/-- info: 'Crypto.Complexity.Factoring.WordDivision.poly_divide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Complexity.Factoring.WordDivision.poly_divide

/-- info: 'Crypto.Complexity.Factoring.WordGCD.den_gcd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Complexity.Factoring.WordGCD.den_gcd

/-- info: 'Crypto.Complexity.Factoring.WordGCD.poly_gcd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Complexity.Factoring.WordGCD.poly_gcd

/-- info: 'Crypto.Complexity.Factoring.WordModular.den_mulMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Complexity.Factoring.WordModular.den_mulMod

/-- info: 'Crypto.Complexity.Factoring.WordModular.poly_mulMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Complexity.Factoring.WordModular.poly_mulMod

/-- info: 'Crypto.Complexity.Factoring.WordModular.den_powMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Complexity.Factoring.WordModular.den_powMod

/-- info: 'Crypto.Complexity.Factoring.WordModular.poly_powMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Complexity.Factoring.WordModular.poly_powMod

/-- info: 'Shor.native_modular_preparation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shor.native_modular_preparation

/-- info: 'Crypto.Complexity.Factoring.PowerProgram.timed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Complexity.Factoring.PowerProgram.timed

/-- info: 'Crypto.Complexity.Factoring.PowerProgram.exists_encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Complexity.Factoring.PowerProgram.exists_encoded

/-- info: 'Shor.native_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shor.native_recovery

/-- info: 'Crypto.Complexity.Factoring.WordRecovery.poly_recoverPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Complexity.Factoring.WordRecovery.poly_recoverPhase

/-- info: 'Shor.native_preprocessing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shor.native_preprocessing

/-- info: 'Crypto.Complexity.Factoring.WordPreprocessing.poly_preprocess' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Complexity.Factoring.WordPreprocessing.poly_preprocess

/-- info: 'Shor.native_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shor.native_probe

/-- info: 'Shor.native_probe_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shor.native_probe_branch

/-- info: 'Crypto.Complexity.Factoring.WordProbe.poly_shot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Complexity.Factoring.WordProbe.poly_shot

/-- info: 'Shor.native_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shor.native_readout

/-- info: 'Crypto.Complexity.Factoring.WordReadout.poly_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Crypto.Complexity.Factoring.WordReadout.poly_readout

/-- info: 'Shor.native_phase_sampling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shor.native_phase_sampling

/-- info: 'Shor.native_factoring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shor.native_factoring
