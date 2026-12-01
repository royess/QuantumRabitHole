module

public import CryptoConsistency.MachineToCircuit.Controlled.Blocks

/-! # Native circuit placement of reversible gates -/

namespace Crypto.Complexity.Factoring.ReversibleGates
open Formulas Matrix

variable {base : ℕ}

public def placeFlip {N : ℕ} (f : Flip ℕ) (fit : Gates.Fits base N f.raw) : Placed N :=
  let g := f.raw
  let lt (j : Fin g.1.numQubits) := j.isLt.trans_eq fit.1.symm
  ⟨g.1, fun j => ⟨g.2[j.1]'(lt j), fit.2.2.1 _ (List.getElem_mem _)⟩,
    fun _ _ e => Fin.ext (fit.2.1.getElem_inj_iff.1 (congrArg Fin.val e))⟩

public theorem raw_placeFlip {N : ℕ} (f : Flip ℕ) (fit : Gates.Fits base N f.raw) :
    (placeFlip f fit).raw = f.raw := by
  refine Prod.ext ?_ ?_
  · rfl
  apply List.ext_getElem
  · simp [Placed.raw, placeFlip, fit.1]
  · simp [Placed.raw, placeFlip]

/-- Place a list of well-formed flips on a fixed-width register. -/
@[expose] public def circuit (N : ℕ) (fs : List (Flip ℕ)) (fit : ∀ f ∈ fs, Gates.Fits base N f.raw) : QCirc :=
  ⟨N, fs.attach.map fun f => placeFlip f.val (fit f.val f.property)⟩

public theorem size (N : ℕ) (fs : List (Flip ℕ)) (fit : ∀ f ∈ fs, Gates.Fits base N f.raw) :
    (circuit N fs fit).size = N + fs.length := by simp [circuit, QCirc.size]

public theorem basis (N : ℕ) (fs : List (Flip ℕ)) (fit : ∀ f ∈ fs, Gates.Fits base N f.raw)
    (V : ℕ → Bool) (hV : ZeroFrom N V) (hW : ZeroFrom N (fs.foldl Flip.run V)) :
    QCirc.operator (circuit N fs fit).gates *ᵥ Pi.single (Controlled.word N V) 1 =
      Pi.single (Controlled.word N (fs.foldl Flip.run V)) 1 := by
  have raw : (circuit N fs fit).gates.map Placed.raw = fs.map Flip.raw := by
    simp [circuit, List.map_map, Function.comp_def, raw_placeFlip]
  rw [← Gates.run_raw, raw]
  exact (congrArg (Gates.run (fs.map Flip.raw)) (Controlled.held_single (Nq := 0) hV)).trans
    ((Controlled.run_flips fit).trans (Controlled.held_single (Nq := 0) hW).symm)

end Crypto.Complexity.Factoring.ReversibleGates
