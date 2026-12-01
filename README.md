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
(cd Examples && lake build Classes && lake env lean Axioms.lean)
```

Local validation used a clean Git clone, the pinned toolchain and cached external dependencies. The default build produced precisely five project modules, the public entry point and its four `CryptoDefs` dependencies. The optional target and both downstream examples type-checked. A fresh sibling project also resolved the dependency declaration above with `lake update` and passed both builds and the audit. The audit ran `#print axioms` on the low-bit theorem, all four class equalities and their conjunction. Every result reported exactly `propext`, `Classical.choice` and `Quot.sound`. CI checks the complete lists, so an occurrence of `sorryAx` or another additional assumption fails the audit. [Axiom checks](Examples/Axioms.lean) · [CI commands](.github/workflows/lean.yml)
