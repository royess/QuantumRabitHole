module

public import CryptoConsistency.Factoring.WordTrial

/-! # Uniform unbounded-width random bases from native measured qubits -/

namespace Crypto.Complexity.Factoring.WordDraw
open Crypto.Lang Crypto.Comp Quantum Matrix WordTrial WordSeed WordDecode

variable {n w : ℕ}

/-- Sample one bit per wire. The array representation has no word-size limit. -/
@[expose] public proc scatter {n : ℕ} (size n) (var v : vec n) (wire q : vec n) using noOracle :=
  hadamards q
  measureBits v q

@[expose] public proc draw {n : ℕ} (pos : 0<n) (size n) (var v : vec n) (wire idle : vec 0) using noOracle :=
  fresh q : vec n do scatter v q

private theorem scatter_score (v : Fin n → Word) (g : (Fin n → Word) → ℝ) :
    val ((close emptyOracle (⟦scatter⟧ ((),()) (v,()))).map (fun s => g s.1)) (Ket.zero n) =
      (∑ z : Fin n → Bool, g (fun i => bitW (z i))) / (2^n : ℕ) := by
  have act : ActsOn emptyOracle [.bits n] (⟦scatter⟧ ((),()) (v,()))
      (fun z => (Basis.head (.bits n) []).lift (single z z 1) * (Basis.head (.bits n) []).lift (hadamard n))
      (fun z => (fun i => bitW (z i),())) := by
    run_proc [scatter]
    rw [← op_hadamards (F := emptyOracle) ((),())]
    apply AppliesOn.bind (clean_hadamards (F := emptyOracle) _).appliesOn
    exact (actsOn_measureBits _ v).map (fun s => (s.1,()))
  rw [act.val_zero,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  have mass : nsq (((Basis.head (.bits n) []).lift (single z z 1) *
      (Basis.head (.bits n) []).lift (hadamard n)) *ᵥ Pi.single (Basis.zero [.bits n]) 1) = 1/2^n := by
    rw [← mulVec_mulVec,Lens.nsq_lift_single]
    refine (Finset.sum_eq_single (z,()) (fun a h ne => (ne (Prod.ext (by simpa using h) rfl)).elim)
      (by simp)).trans ?_
    simp [Lens.lift_apply,hadamard,pow_right_comm _ n 2]
  rw [mass]; simp [div_eq_mul_inv]

public theorem draw_score (pos : 0<n) (v : Fin n → Word) (g : (Fin n → Word) → ℝ) :
    score (⟦draw pos⟧ ((),()) (v,())) (fun s => g s.1) =
      (∑ z : Fin n → Bool, g (fun i => bitW (z i))) / (2^n : ℕ) := by
  unfold score
  run_proc [draw]
  rw [val_close_withFresh,close_map,ITree.map_map]
  exact scatter_score v g

public theorem poly_draw {w : ℕ → ℕ} (hw : PolyBd w) (pos : ∀ i, 0<w i) : Stmt.Poly fun i => draw (pos i) := by
  poly_stmt

public theorem padded (z : Fin n → Bool) :
    splice 0 (fun _ : Fin w => (0 : Word)) (fun i => bitW (z i)) =
      parameters ((toBV z).setWidth w) := by
  funext i
  by_cases low : i.val<n
  · simp [splice,parameters,BitVec.getLsbD_setWidth,low,i.isLt,-BitVec.getLsbD_eq_getElem]
  · simp [splice,parameters,BitVec.getLsbD_setWidth,low,i.isLt,-BitVec.getLsbD_eq_getElem]

public theorem sum_draw (g : ℕ → ℝ) : (∑ z : Fin n → Bool, g (toBV z).toNat) =
    ∑ a ∈ Finset.range (2^n), g a := by
  let e : (Fin n → Bool) ≃ Fin (2^n) :=
    (Equiv.ofBijective (toBV (n := n)) (Function.bijective_iff_has_inverse.2
      ⟨ofBV n,ofBV_toBV,toBV_ofBV⟩)).trans ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩
  exact (e.sum_comp (fun i => g i.val)).trans (Fin.sum_univ_eq_sum_range g _)

end Crypto.Complexity.Factoring.WordDraw
