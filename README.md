# QuantumRabitHole

QuantumRabitHole is a standalone Lean 4 library for proving the behavior and resource use of programs on Anthropic’s Quantum Word RAM. The core accepts `List Crypto.Word`, with 64 bits per word. `Crypto.Prog.run` is the upstream noncomputable semantics.

| Import | Use |
| --- | --- |
| `import QuantumRabitHole` | Define programs and oracles, reason about `step`, `exec` and `run`, and state bounds with `Resources` and `Prog.Uses`. Outcomes expose halting, output, branch weight, cost, calls, space and coherent depth. |
| `import QuantumRabitHole.Complexity` | Apply `Crypto.Complexity.P_eq`, `BPP_eq`, `PSPACE_eq` and `BQP_eq`, or their conjunction `machine_eq_standard`. |

## A downstream program

For a Lake project next to a checkout named `QuantumRabitHole`, copy its `lean-toolchain` and add this declaration to the project's `lakefile.toml`. Run `lake update` in the downstream project. The included [Examples project](Examples/lakefile.toml) uses `path = ".."` because it sits directly inside the checkout.

```toml
[[require]]
name = "QuantumRabitHole"
path = "../QuantumRabitHole"
```

The input here consists of a header and a payload. Address register 1 receives the start parameter `1`. The program copies it to address register 0, which selects the payload in memory as the result buffer. Asking for one output bit reads its least significant bit.

```lean
import QuantumRabitHole
open Crypto

def lowBit : Prog Empty Empty := .cons (.atom (.acopy 0 1)) .nil

theorem lowBit_correct (header payload : Word) :
    ((lowBit.run .empty nofun nofun [1] 3 [header, payload] 1).map
      fun r => (r.halted, r.cost, r.out)) = [(true, 3, BitVec.ofNat 1 payload.toNat)] := by
  rfl'
```

The singleton list proves both that a branch exists and that every branch returns the specified value. The charged time is `P.length + (ps.map Prog.wt).sum + tally.own`. Here the instruction occupies one position, the parameter occupies one word, and `acopy` charges the weight of the copied address, also one. After the instruction the program counter is past the end. The remaining fuel adds zero steps. [Downstream proof](Examples/LowBit.lean) · [Cost and execution definitions](CryptoDefs/Foundations.lean)

## Shor factoring on the Quantum Word RAM

One fixed oracle-free program takes a composite integer in packed little-endian words and returns a proper divisor with probability at least ⅔. The same polynomial clock bounds every branch. Its parameter is `N.log2`, one less than the binary input length for positive inputs. Lean verifies the clock using the upstream machine accounting, including program length and parameter costs.

```lean
import QuantumRabitHole.Complexity
open Crypto Crypto.Complexity Crypto.Complexity.Factoring.ShorProgram

example : ∃ c : ℕ, (∀ n, program.Uses .empty [n] { time := poly c n }) ∧
    ∀ N, 1 < N → ¬ N.Prime → 2/3 ≤ success program N (poly c N.log2) :=
  native_factoring
```

Here `success` sums the weights of halted branches of `program.run` on `encode N` whose output `d` satisfies `1 < d ∧ d < N ∧ d ∣ N`. The construction checks even numbers and perfect powers, then allows up to `64 b²` fresh trials for a `b`-bit input. Each trial samples a base, performs modular phase sampling and checks the continued-fraction candidate. Once a trial finds a proper factor, the program keeps it. The clock has the upstream form `poly c n = n^c + c`, with one existential constant `c` for all inputs. [Program and machine theorem](proof/CryptoConsistency/Factoring/ShorProgram.lean) · [Amplification proof](proof/CryptoConsistency/Factoring/WordAmplify.lean)

### Supporting results

[Shor.lean](Examples/Shor.lean) proves that a good even period yields a proper divisor and checks the example of base 2 modulo 15. For an input of `n = Crypto.bitLen N` bits, Lean bounds the published SQIR per-trial gate budget by `4448 n³`. Given that circuit budget and independent trials with success probability at least `1/(K n⁴)`, it proves that `2 K n⁴` trials suffice for error at most one third using at most `8896 K n⁷` logical gates.

The optional API also verifies native reversible modular exponentiation and the ideal Fourier sampling calculation. For a coprime base of even order `r = 2k` with `a^k mod N ≠ N − 1`, the theorem `Shor.ideal_factor_probability` sums the weights of every Fourier bin whose continued-fraction postprocessor returns a proper divisor. When `Q > r²` this sum is at least `(2/π)² / (⌊log₂ r⌋ + 1)`. The postprocessor enumerates at most `2 (⌊log₂ Q⌋ + 1)` convergents.

For **every composite** `N > 1`, `Shor.ideal_bounded_error` proves failure at most `1/3` after `32 b²` independent ideal trials, where `b = ⌊log₂ N⌋ + 1`. Each trial includes even and perfect-power preprocessing, uniform sampling of a `b`-bit base, a Fourier measurement with `Q = 2^(2b)`, and checked divisor recovery. The proof derives its single-trial probability from the normalized discrete Fourier transform of the modular-power register. It counts the useful bases via the Chinese remainder theorem.

The finite-gate readout theorem `Shor.translation_bounded_error` replaces ideal Fourier measurement with Hadamard tests of controlled cyclic addition. It gives error at most `1/3` after `64 b²` independent trials on every composite. Each probe has an explicit native circuit whose exact operator action is proved by `ProbeCircuit.apply`. For an `m`-bit exponent register, all probes together use at most `54 m⁴` native gates per trial. This gate count covers the Fourier readout. The native classical procedures `WordDivision.divide` and `WordGCD.gcd` compute quotient, remainder, and gcd for arbitrary register widths. Lean verifies their denotations and polynomial resource bounds. The classical procedure `WordModular.powMod` performs binary modular exponentiation on runtime base, exponent, and modulus registers. Its output and polynomial resource bound are kernel-checked as `den_powMod` and `poly_powMod`. Two Euclidean rounds reduce the remaining divisor by at least one bit, so a width of `n` requires at most `2n` rounds. The fixed oracle-free program `PowerProgram.program` computes modular powers on packed inputs within a polynomial native clock (`PowerProgram.timed`). `Shor.native_modular_preparation` uses the uniform machine-to-circuit simulation, computes the circuit description inside the machine, measures the modular-power value, and uncomputes its scratch space. Its branch operator preserves the amplitudes and phases of all exponents producing the measured value, for arbitrary input superpositions. The native continued-fraction decoder `Shor.native_recovery` returns exactly the same optional factor as the mathematical decoder for every phase sample and every base below the modulus. It streams the convergent denominators, verifies each proposed divisor, and selects the first valid one. The polynomial native precheck `Shor.native_preprocessing` covers even inputs and perfect powers. Its root routine tests whether a power fits by repeated integer division, so intermediate powers never overflow a register. The polynomial native procedure `WordProbe.shot` implements one probe at a runtime-selected shift. `Shor.native_probe` identifies its measurement operators, and `Shor.native_probe_branch` proves that each measurement resets the control and preserves the required work-register amplitudes. The adaptive native reader `Shor.native_readout` uses a flat majority of `8m+1` consecutive shots for each of the `m` bits. It selects the quadrature using the previously decoded bits. Lean verifies its polynomial cost and proves that every accepted set of frequencies retains at least half of its ideal Fourier probability. `Shor.native_phase_sampling` composes this reader with uniform exponent initialization and measured modular powering on a shared bank. Its native output retains at least half of the ideal modular Fourier marginal on every selected set of labels.

The SQIR circuit count and independent-trial assumptions in the resource theorem remain explicit hypotheses. Their implementation proofs use the SQIR gate model and apply to the quantum branch for odd composites with at least two distinct prime factors. [SQIR implementation and proofs](https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f/examples/shor)

## Complexity results

```lean
import QuantumRabitHole.Complexity
open Crypto.Complexity

example : Machine.P = TM2.P := P_eq
example : Machine.BPP = TM2.BPP := BPP_eq
example : Machine.PSPACE = TM2.PSPACE := PSPACE_eq
example : Machine.BQP = TM2.BQP := BQP_eq
```

These are equalities of sets of languages on `List Bool`. P and PSPACE use Mathlib’s multi-stack Turing machines. BPP uses a P predicate on the input followed by polynomially many uniform random bits. BQP uses polynomial-size circuits that answer correctly with probability at least ⅔ on every input. Its uniformity witness is a polynomial-time Turing machine that prints the circuit description from the unary input length. [Turing classes](ConsistencyDefs/Turing.lean) · [Circuit classes and uniformity](ConsistencyDefs/Circuits.lean)

## Extraction

The baseline is the `lattices/` directory of Anthropic’s `formal-math` at `487d55985d80f85f6b749248c513ec43eae38336`. Lean is pinned to `v4.34.1` and Mathlib to `d13f23b723b8a846827a245b89c10fc7d3f11612`. The manifest pins the transitive packages. [Upstream source](https://github.com/anthropics/formal-math/tree/487d55985d80f85f6b749248c513ec43eae38336/lattices)

* The core imports `CryptoDefs.Blocks`, `Foundations`, `Probability` and the resource section of `Problem`, extracted as `CryptoDefs.Resources`. The instruction set, configuration, transition rules, density-matrix semantics and accounting are copied with their original declarations.
* The optional target adds the generic problem, host and complexity definitions in `CryptoDefs` and the five reference-model modules in `ConsistencyDefs`. The public equalities come from `CryptoConsistency.Theorems.Classes`. The retained sections of `Classes`, `Functions` and `BoundedError.Clock` carry the upstream proofs and names.
* The proof imports reach into `proof/CryptoConsistency` for the deterministic and randomized reductions, Turing and circuit simulations, and uniform circuit generation. They use the machine, assembly, compiler, probability and quantum lemmas in `proof/Crypto` and three native tactic modules in `proof/CryptoMeta`. The BQP proof has the largest dependency closure. Its two simulation directions together pull in 284 Lean source modules, counting the BQP module and its transitive project imports. The largest family within `Crypto` is `Crypto.Lang` (63 modules).
* Lattice papers, problem encodings specific to the papers, `QL*` and `Challenge` are outside the extraction. Upstream notices are preserved in [LICENSE](LICENSE) and [NOTICE](NOTICE).

## Build and audit

With elan available, run these commands from the checkout. Mathlib's binary cache can speed up the first build. CI fetches the subset of that cache used by this library.

```sh
lake build
(cd Examples && lake build LowBit)
lake build QuantumRabitHoleComplexity
(cd Examples && lake build Classes Shor && lake env lean Axioms.lean)
```

Local validation used a clean Git clone, the pinned toolchain and cached external dependencies. The default build produced precisely five project modules, the public entry point and its four `CryptoDefs` dependencies. The optional target and the downstream examples type-checked. A fresh sibling project also resolved the dependency declaration above with `lake update` and passed both builds and the audit. The audit ran `#print axioms` on the low-bit theorem, all four class equalities and their conjunction, and the end-to-end Shor theorem. Every result reported exactly `propext`, `Classical.choice` and `Quot.sound`. CI checks the complete lists, so an occurrence of `sorryAx` or another additional assumption fails the audit. [Axiom checks](Examples/Axioms.lean) · [CI commands](.github/workflows/lean.yml)
