module

public import CryptoConsistency.CircuitToMachine.Gates
import Crypto.Lang.Program.Surface

/-! # Joint readout of a described circuit

The phase estimate used by order finding is a single joint sample. Measuring each
wire in a separate invocation of a decision program would lose its correlations.
-/

namespace Crypto.Complexity.CircuitToMachine

open Crypto.Lang Crypto.Comp Matrix Quantum

/-- The marginal on any number of low output bits in the padded machine register.
Taking the projection through the circuit width also implements zero extension for
outputs wider than the circuit. -/
public theorem sum_register_bits {C : QCirc} {w m : ℕ} (room : C.width ≤ w)
    {start : Basis [.bits (w + 3)]} {x : List Bool}
    (input : (Basis.low (room.trans (Nat.le_add_right w 3))).get start = QCirc.inputWord C.width x)
    (y : BitVec m) :
    ∑ u, ‖(register C room *ᵥ Pi.single start 1) u‖ ^ 2 *
      (if ((Basis.low (room.trans (Nat.le_add_right w 3))).get u).setWidth m = y then 1 else 0) =
      C.outProb x y := by
  rw [Lens.sum_lift_single, input]
  simp only [Lens.get_put, QCirc.outProb, QCirc.final, Finset.sum_filter, mul_ite, mul_one, mul_zero]

/-- Apply the circuit encoded by d, then measure the entire live register in the
same run. Each entry of the output buffer receives one measured bit. -/
@[expose] public proc sampleRegister {B : ℕ} (size B) (in d : vec B) (var out : vec (B + 3))
    (wire q : vec (B + 3)) using noOracle :=
  applyGates d q
  measureBits out q

/-- A polynomial bound on the encoded description also bounds the execution
of the gates and the joint measurement loop. -/
public theorem poly_sampleRegister {B : ℕ → ℕ} (room : PolyBd B) :
    Stmt.Poly fun n => sampleRegister (B := B n) := by
  have := poly_applyGates (Θ := fun _ => noOracle) room room
  poly_stmt

public theorem actsOn_sampleRegister {B : ℕ} {F : noOracle.QOracle}
    {d : Fin B → Word} {C : QCirc} {rest : List Word}
    (encoded : List.ofFn d = C.words ++ rest) (out : Fin (B + 3) → Word) :
    ActsOn F [.bits (B + 3)] (⟦sampleRegister⟧ { d } { out })
      (fun z : Fin (B + 3) → Bool => (Basis.head (.bits (B + 3)) []).lift (single z z 1) * register C (width_le_of_words encoded))
      fun z => (fun i => bitW (z i), ()) := by
  refine ActsOn.congr (AppliesOn.bind (.invoke (appliesOn_applyGates encoded (width_le_of_words encoded))) <|
    .invoke (actsOn_measureBits _ _)) (fun z => ?_) (fun _ => rfl)
  simp [Args.Distinct.lift_var]

/-- The classical output buffer has the joint Born distribution of the final
register, for every input ket and every payoff on the measured words. -/
public theorem val_sampleRegister {B : ℕ} {F : noOracle.QOracle}
    {d : Fin B → Word} {C : QCirc} {rest : List Word} (encoded : List.ofFn d = C.words ++ rest)
    (out : Fin (B + 3) → Word) (ψ : Basis [.bits (B + 3)] → ℂ) (f : (Fin (B + 3) → Word) → ℝ) :
    val ((close F (⟦sampleRegister⟧ { d } { out })).map fun s => f s.1) (ψ ∘ Basis.equiv _) =
      ∑ u, ‖(register C (width_le_of_words encoded) *ᵥ ψ) u‖ ^ 2 *
        f (fun i => bitW (u.1 i)) := by
  rw [(actsOn_sampleRegister encoded out).val_map]
  simp only [← mulVec_mulVec, Lens.nsq_lift_single, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [mul_comm]

/-- Read the first circuit wires as one unsigned result. The spare wires used
by the interpreter are discarded before truncation or zero extension. -/
public theorem sampleRegister_outProb {B m : ℕ} {F : noOracle.QOracle}
    {d : Fin B → Word} {C : QCirc} {rest : List Word} (encoded : List.ofFn d = C.words ++ rest)
    (out : Fin (B + 3) → Word) (start : Basis [.bits (B + 3)]) {x : List Bool}
    (input : (Basis.low ((width_le_of_words encoded).trans (Nat.le_add_right B 3))).get start =
      QCirc.inputWord C.width x) (y : BitVec m) :
    val ((close F (⟦sampleRegister⟧ { d } { out })).map fun s =>
      if (toBV (fun i : Fin C.width => decide (s.1 (i.castLE
        ((width_le_of_words encoded).trans (Nat.le_add_right B 3))) ≠ (0 : Word)))).setWidth m = y then 1 else 0)
      ((Pi.single start 1) ∘ Basis.equiv _) = C.outProb x y := by
  let f (v : Fin (B + 3) → Word) : ℝ :=
    if (toBV (fun i : Fin C.width => decide (v (i.castLE
      ((width_le_of_words encoded).trans (Nat.le_add_right B 3))) ≠ (0 : Word)))).setWidth m = y then 1 else 0
  refine (val_sampleRegister (F := F) encoded out (Pi.single start 1) f).trans ?_
  rw [← sum_register_bits (width_le_of_words encoded) input y]
  simp [f, Basis.low_get, bitW]

end Crypto.Complexity.CircuitToMachine
