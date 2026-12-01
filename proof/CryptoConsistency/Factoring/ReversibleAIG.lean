module

public import Std.Sat.AIG.Basic
public import CryptoConsistency.MachineToCircuit.Controlled.Blocks

/-! # Reversible evaluation of shared Boolean arithmetic circuits

Lean's bit-vector arithmetic compiler produces an And-Inverter Graph. Shared
subexpressions must stay shared to keep a polynomial circuit. Each declaration
gets two scratch wires and one result wire, above the input buffer and below the output buffer.
Copying both fanins permits aliased inputs, including complementary literals.
-/

namespace Crypto.Complexity.Factoring
open Formulas Std.Sat

namespace ReversibleAIG
open Matrix

variable {α : Type}

@[expose] public def slot (base i : ℕ) : ℕ := base + 3 * i
@[expose] public def wire (base i : ℕ) : ℕ := slot base i + 2

@[expose] public def copyLit (src dst : ℕ) (inv : Bool) : List (Flip ℕ) :=
  [.cnot src dst] ++ (if inv then [.x dst] else [])

private theorem run_copyLit (s d : ℕ) (inv : Bool) (V : ℕ → Bool) :
    (copyLit s d inv).foldl Flip.run V = Flip.xorAt d (V s ^^ inv) V := by
  funext i
  cases inv <;> by_cases e : i = d <;> simp [copyLit, Flip.run, Flip.xorAt, e]

/-- Emit one block. Earlier nodes and atom wires are read only. -/
@[expose] public def block {base : ℕ} (atom : α → Fin base) (i : ℕ) :
    AIG.Decl α → List (Flip ℕ)
  | .false => []
  | .atom a => [.cnot (atom a) (wire base i)]
  | .gate l r =>
    copyLit (wire base l.gate) (slot base i) l.invert ++
    copyLit (wire base r.gate) (slot base i + 1) r.invert ++
    [.ccx (slot base i) (slot base i + 1) (wire base i)]

private theorem run_node {base i : ℕ} (atom : α → Fin base) (node : AIG.Decl α) (V : ℕ → Bool)
    (low : ∀ l r, node = .gate l r → l.gate < i ∧ r.gate < i) (zero : ZeroFrom (slot base i) V) :
    let next := ((block atom i node).foldl Flip.run V)
    Confined (slot base i) (slot base (i+1)) V next ∧ next (wire base i) =
      match node with
      | .false => false
      | .atom a => V (atom a)
      | .gate l r => (V (wire base l.gate) ^^ l.invert) && (V (wire base r.gate) ^^ r.invert) := by
  have last : slot base i ≤ wire base i := by simp [wire]
  have bounds : slot base (i+1) = slot base i + 3 := by simp [slot, Nat.mul_add, Nat.add_assoc]
  cases node with
  | false =>
    exact ⟨⟨fun _ _ => rfl, zero.mono (by omega)⟩, zero _ last⟩
  | atom a =>
    simp only [block, List.foldl, Flip.run, bounds, wire]
    exact ⟨⟨fun j hj => Flip.xorAt_of_ne (by omega) ..,
      fun j hj => (Flip.xorAt_of_ne (by omega) ..).trans (zero _ (by omega))⟩,
      by simp [Flip.xorAt, zero _ (Nat.le_add_right _ 2)]⟩
  | gate l r =>
    obtain ⟨hl, hr⟩ := low l r rfl
    have right : wire base r.gate < slot base i := by unfold wire slot; omega
    simp only [block, List.foldl_append, run_copyLit, List.foldl, Flip.run, bounds, wire]
    constructor
    · constructor
      · intro j hj
        simp [Flip.xorAt, show j ≠ slot base i by omega, show j ≠ slot base i + 1 by omega,
          show j ≠ slot base i + 2 by omega]
      · intro j hj
        simp [Flip.xorAt, show j ≠ slot base i by omega, show j ≠ slot base i + 1 by omega,
          show j ≠ slot base i + 2 by omega, zero j (by omega)]
    · simp [Flip.xorAt, zero _ le_rfl, zero _ (Nat.le_add_right _ 1), zero _ (Nat.le_add_right _ 2),
        show slot base r.gate + 2 ≠ slot base i from right.ne]

private theorem fits_node {base i : ℕ} (atom : α → Fin base) (node : AIG.Decl α)
    (low : ∀ l r, node = .gate l r → l.gate < i ∧ r.gate < i) :
    ∀ f ∈ block atom i node, Gates.Fits base (slot base (i+1)) f.raw := by
  cases node with
  | false => simp [block]
  | atom a =>
    have := (atom a).isLt
    simp [block, Gates.Fits, Gates.target, Flip.raw, Gate.numQubits, wire, slot, Nat.mul_add]
    omega
  | gate l r =>
    obtain ⟨hl, hr⟩ := low l r rfl
    cases el : l.invert <;> cases er : r.invert <;>
      simp [block, copyLit, el, er, Gates.Fits, Gates.target, Flip.raw, Gate.numQubits,
        wire, slot, Nat.mul_add] <;> omega

variable {base : ℕ} (atom : α → Fin base) [DecidableEq α] [Hashable α] (aig : AIG α)

/-- Compile the first k declarations in their existing topological order. -/
@[expose] public def compile : (k : ℕ) → k ≤ aig.decls.size → List (Flip ℕ)
  | 0, _ => []
  | k+1, hk => compile k (by omega) ++ block atom k aig.decls[k]

/-- Each AND node contributes at most five primitive gates, irrespective of
the number of paths through the shared graph. -/
public theorem length_compile (k : ℕ) (hk : k ≤ aig.decls.size) :
    (compile atom aig k hk).length ≤ 5 * k := by
  induction k with
  | zero => simp [compile]
  | succ k ih =>
    have prev := ih (by omega)
    rw [compile, List.length_append]
    have bound : (block atom k aig.decls[k]).length ≤ 5 := by
      cases aig.decls[k] with
      | false | atom => simp [block]
      | gate l r => cases hl : l.invert <;> cases hr : r.invert <;> simp [block, copyLit, hl, hr]
    omega

public theorem fits_compile (k : ℕ) (hk : k ≤ aig.decls.size) :
    ∀ f ∈ compile atom aig k hk, Gates.Fits base (slot base k) f.raw := by
  induction k with
  | zero => simp [compile]
  | succ k ih =>
    rw [compile, List.forall_mem_append]
    exact ⟨fun f mem => (ih (by omega) f mem).mono le_rfl (by unfold slot; omega),
      fits_node atom _ fun _ _ => aig.hdag (by omega)⟩

/-- Simultaneously verify every previously computed bit against Std's AIG
denotation. The untouched suffix supplies clean wires for the next block. -/
public theorem compile_correct (V : ℕ → Bool) (zero : ZeroFrom base V) (k : ℕ) (hk : k ≤ aig.decls.size) :
    let next := (compile atom aig k hk).foldl Flip.run V
    Confined base (slot base k) V next ∧ ∀ j (hj : j < k), next (wire base j) =
      AIG.denote.go j aig.decls (fun a => V (atom a)) (hj.trans_le hk) aig.hdag := by
  induction k with
  | zero => exact ⟨Confined.refl zero, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨frame, bits⟩ := ih (by omega)
    let before := (compile atom aig k (by omega)).foldl Flip.run V
    have lt : k < aig.decls.size := by omega
    obtain ⟨step, value⟩ := run_node atom aig.decls[k] before (fun _ _ => aig.hdag lt) frame.above
    simp only [compile, List.foldl_append]
    refine ⟨frame.trans step (Nat.le_add_right ..), fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with prev | rfl
    · exact (step.below _ (by unfold wire slot; omega)).trans (bits j prev)
    · rw [value, AIG.denote.go]
      split
      · split <;> grind
      · split <;> first | exact frame.below _ (atom _).isLt | grind [Confined.below]
      · next _ eq _ =>
        obtain ⟨hl, hr⟩ := aig.hdag lt eq
        split <;> simp_all [before]

private theorem flip_twice {N : ℕ} (f : Flip ℕ) (fit : Gates.Fits base N f.raw) (V : ℕ → Bool) :
    f.run (f.run V) = V := by
  funext j
  cases f <;> simp [Gates.Fits, Flip.raw] at fit <;>
    simp [Flip.run, Flip.xorAt] <;> split_ifs <;> simp_all

private theorem undo {N : ℕ} (fs : List (Flip ℕ)) (fit : ∀ f ∈ fs, Gates.Fits base N f.raw) (V : ℕ → Bool) :
    fs.reverse.foldl Flip.run (fs.foldl Flip.run V) = V := by
  induction fs generalizing V with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 fit
    simpa [List.foldl_append, ih rest] using flip_twice f first V

/-- Replacing the suffix beyond the circuit width commutes with running the
circuit. The output buffer placed there can survive uncomputation. -/
private theorem overlay_run {N : ℕ} (fs : List (Flip ℕ)) (fit : ∀ f ∈ fs, Gates.Fits base N f.raw)
    (V buffer : ℕ → Bool) :
    fs.foldl Flip.run (fun j => if j < N then V j else buffer j) =
      fun j => if j < N then fs.foldl Flip.run V j else buffer j := by
  induction fs generalizing V with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 fit
    have step : f.run (fun j => if j < N then V j else buffer j) =
        fun j => if j < N then f.run V j else buffer j := by
      funext j
      cases f <;> simp [Gates.Fits, Flip.raw] at first <;>
        simp [Flip.run, Flip.xorAt] <;> split_ifs <;> grind
    exact (congrArg (fun W => fs.foldl Flip.run W) step).trans (ih rest _)

/-- Copy a list of possibly inverted AIG references into consecutive bits. -/
@[expose] public def copyOutputs (base dst : ℕ) : List (AIG.Ref aig) → List (Flip ℕ)
  | [] => []
  | r :: rs => copyLit (wire base r.gate) dst r.invert ++ copyOutputs base (dst+1) rs

private theorem run_copyOutputs (dst : ℕ) (V : ℕ → Bool) (rs : List (AIG.Ref aig))
    (room : slot base aig.decls.size ≤ dst) (zero : ZeroFrom dst V) :
    let next := (copyOutputs aig base dst rs).foldl Flip.run V
    Confined dst (dst + rs.length) V next ∧ ∀ i : Fin rs.length,
      next (dst + i) = (V (wire base rs[i].gate) ^^ rs[i].invert) := by
  induction rs generalizing dst V with
  | nil => exact ⟨Confined.refl zero, fun i => i.elim0⟩
  | cons r rs ih =>
    let bit := V (wire base r.gate) ^^ r.invert
    have first := zero.xorAt bit
    obtain ⟨frame, bits⟩ := ih (dst+1) _ (by omega) first.1.above
    simp only [copyOutputs, List.foldl_append, run_copyLit, List.length_cons]
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      first.1.trans frame dst.le_succ, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (frame.below _ (by simp)).trans first.2
    · have gateLt := rs[j].hgate
      have prior : wire base rs[j].gate < dst := by unfold wire slot at *; omega
      have bj := bits j
      rw [Flip.xorAt_of_ne prior.ne] at bj
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using bj

/-- Compute all nodes once, copy the requested outputs, and clear the workspace
by running the primitive gates backwards. -/
@[expose] public def cleanGates (rs : List (AIG.Ref aig)) : List (Flip ℕ) :=
  let code := compile atom aig aig.decls.size le_rfl
  code ++ copyOutputs aig base (slot base aig.decls.size) rs ++ code.reverse

private theorem length_copyOutputs (rs : List (AIG.Ref aig)) (dst : ℕ) :
    (copyOutputs aig base dst rs).length ≤ 2 * rs.length := by
  induction rs generalizing dst with
  | nil => simp [copyOutputs]
  | cons r rs ih =>
    have rest := ih (dst+1)
    cases h : r.invert <;> simp [copyOutputs, copyLit, h] <;> omega

public theorem length_cleanGates (rs : List (AIG.Ref aig)) :
    (cleanGates atom aig rs).length ≤ 10 * aig.decls.size + 2 * rs.length := by
  have := length_compile atom aig _ le_rfl
  have := length_copyOutputs (base := base) aig rs (slot base aig.decls.size)
  simp only [cleanGates, List.length_append, List.length_reverse]
  omega

private theorem fits_copyOutputs (rs : List (AIG.Ref aig)) (dst : ℕ) (room : slot base aig.decls.size ≤ dst) :
    ∀ f ∈ copyOutputs aig base dst rs, Gates.Fits base (dst + rs.length) f.raw := by
  induction rs generalizing dst with
  | nil => simp [copyOutputs]
  | cons r rs ih =>
    rw [copyOutputs, List.forall_mem_append]
    have idx := r.hgate
    have src : wire base r.gate < dst := by unfold wire; unfold slot at *; omega
    constructor
    · have lo : base ≤ dst := by unfold slot at room; omega
      cases he : r.invert <;> simp [copyLit, Gates.Fits, Gates.target, Flip.raw, Gate.numQubits] <;> omega
    · simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using ih (dst+1) (by omega)

public theorem fits_cleanGates (rs : List (AIG.Ref aig)) :
    ∀ f ∈ cleanGates atom aig rs, Gates.Fits base (slot base aig.decls.size + rs.length) f.raw := by
  have main := fits_compile atom aig _ le_rfl
  have all := fun f hf => (main f hf).mono le_rfl (Nat.le_add_right _ rs.length)
  intro f hf
  simp only [cleanGates, List.mem_append, List.mem_reverse] at hf
  rcases hf with (hc | ho) | hc
  exacts [all f hc, fits_copyOutputs aig rs _ le_rfl f ho, all f hc]

/-- On a clean workspace this computes all output bits and restores every input
and scratch wire, including garbage shared by several arithmetic outputs. -/
public theorem cleanGates_correct (rs : List (AIG.Ref aig)) (V : ℕ → Bool) (zero : ZeroFrom base V) :
    let dst := slot base aig.decls.size
    let result := (cleanGates atom aig rs).foldl Flip.run V
    Confined dst (dst + rs.length) V result ∧
      ∀ j : Fin rs.length, result (dst + j) = AIG.denote (fun a => V (atom a)) ⟨aig, rs[j]⟩ := by
  let dst := slot base aig.decls.size
  let code := compile atom aig aig.decls.size le_rfl
  let computed := code.foldl Flip.run V
  let copied := (copyOutputs aig base dst rs).foldl Flip.run computed
  have main := fits_compile atom aig _ le_rfl
  obtain ⟨frame, eval⟩ := compile_correct atom aig V zero _ le_rfl
  obtain ⟨out, bits⟩ := run_copyOutputs aig dst computed rs le_rfl frame.above
  have overlay : copied = fun j => if j < dst then computed j else copied j := by
    funext j
    split <;> first | exact out.below j (by assumption) | rfl
  have restored : code.reverse.foldl Flip.run copied = fun j => if j < dst then V j else copied j := by
    calc
      _ = _ := congrArg (code.reverse.foldl Flip.run ·) overlay
      _ = _ := overlay_run code.reverse (fun f hf => main f (List.mem_reverse.1 hf)) computed copied
      _ = _ := by rw [show code.reverse.foldl Flip.run computed = V from undo code main V]
  simp only [cleanGates, List.foldl_append]
  change Confined dst (dst + rs.length) V (code.reverse.foldl Flip.run copied) ∧ _
  rw [restored]
  refine ⟨⟨fun j hj => ite_eq_left hj, fun j hj => (ite_eq_right (by omega)).trans (out.above j hj)⟩, fun j => ?_⟩
  change (if dst + j < dst then _ else copied (dst + j)) = _
  rw [ite_eq_right (by omega), show copied (dst + j) = _ from bits j]
  exact congrArg (· ^^ rs[j].invert) (eval _ rs[j].hgate)

private def placeFlip {N : ℕ} (f : Flip ℕ) (fit : Gates.Fits base N f.raw) : Placed N :=
  let g := f.raw
  let lt (j : Fin g.1.numQubits) := j.isLt.trans_eq fit.1.symm
  ⟨g.1, fun j => ⟨g.2[j.1]'(lt j), fit.2.2.1 _ (List.getElem_mem _)⟩,
    fun _ _ e => Fin.ext (fit.2.1.getElem_inj_iff.1 (congrArg Fin.val e))⟩

private theorem raw_placeFlip {N : ℕ} (f : Flip ℕ) (fit : Gates.Fits base N f.raw) :
    (placeFlip f fit).raw = f.raw := by
  refine Prod.ext ?_ ?_
  · rfl
  apply List.ext_getElem
  · simp [Placed.raw, placeFlip, fit.1]
  · simp [Placed.raw, placeFlip]

/-- An executable circuit constructor over the word RAM's actual gate set. -/
public def circuit (rs : List (AIG.Ref aig)) : QCirc :=
  ⟨slot base aig.decls.size + rs.length,
    (cleanGates atom aig rs).attach.map fun f => placeFlip f.val (fits_cleanGates atom aig rs _ f.property)⟩

public theorem circuit_size (rs : List (AIG.Ref aig)) :
    (circuit atom aig rs).size ≤ base + 13 * aig.decls.size + 3 * rs.length := by
  have bound := length_cleanGates atom aig rs
  simp [circuit, QCirc.size, slot]
  omega

/-- Exact action on a basis ket. Every input and scratch qubit retains its
initial value, and the selected denotations occur in the output block. -/
public theorem circuit_basis (rs : List (AIG.Ref aig)) (V : ℕ → Bool) (zero : ZeroFrom base V) :
    let dst := slot base aig.decls.size
    let C := circuit atom aig rs
    ∃ W : ℕ → Bool, Confined dst C.width V W ∧
      (∀ j : Fin rs.length, W (dst+j) = AIG.denote (fun a => V (atom a)) ⟨aig, rs[j]⟩) ∧
      QCirc.operator C.gates *ᵥ Pi.single (Controlled.word C.width V) 1 = Pi.single (Controlled.word C.width W) 1 := by
  let C := circuit atom aig rs
  let fs := cleanGates atom aig rs
  let W := fs.foldl Flip.run V
  obtain ⟨frame, outputs⟩ := cleanGates_correct atom aig rs V zero
  refine ⟨W, frame, outputs, ?_⟩
  have raw : C.gates.map Placed.raw = fs.map Flip.raw := by
    simp [C, circuit, fs, List.map_map, Function.comp_def, raw_placeFlip]
  have start : ZeroFrom C.width V := zero.mono (by dsimp [C, circuit, slot]; omega)
  rw [← Gates.run_raw, raw]
  exact (congrArg (Gates.run (fs.map Flip.raw)) (Controlled.held_single (Nq := 0) start)).trans
    ((Controlled.run_flips (fits_cleanGates atom aig rs)).trans
      (Controlled.held_single (Nq := 0) frame.above).symm)

end ReversibleAIG
end Crypto.Complexity.Factoring
