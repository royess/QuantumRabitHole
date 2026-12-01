module

public import CryptoConsistency.Factoring.WordSeed
public import CryptoConsistency.Factoring.TranslationFactoring

/-! # The joint native modular-power and phase measurement -/

namespace Crypto.Complexity.Factoring.WordPhase
open Crypto.Lang Crypto.Comp Matrix Quantum OrderPreparation PowerProgram WordReadout WordProbe WordBatch
open WordSeed FourierMatrix

variable {w B : ℕ} {F : noOracle.QOracle}

@[expose] public proc readAt {B w : ℕ} (room : 4*w+1 ≤ B+3) (size B w) (var out : vec w)
    (wire q : vec (B+3)) using noOracle :=
  readout out q[3*w ..+ w+1] q[2*w ..+ w]

private theorem scratch_zero (d a e : BitVec w) (i : Fin (B+3)) (high : 3*w ≤ i.val) :
    (basis d a e).1 i = false := by
  change (encode d a e).getD i false = false
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simp; omega)]
  rfl

private theorem restore (d a e : BitVec w) (i : Fin (B+3)) :
    (splice (3*w) (basis d a e).1 (WordTranslation.cleanCarry (n := w) false)) i = (basis d a e).1 i := by
  simp only [splice]
  split
  · rename_i h; simp [WordTranslation.cleanCarry,scratch_zero d a e i h.1]
  · rfl

private theorem invoke_view {R W Q R' W' Q'} {σ : Actuals R W Q R' W' Q'} {S : Stmt noOracle R' W' Q'}
    {r : R.Val} {w : W.Val} {h} {ι : Type} [Fintype ι] {K : ι → Operator Q'}
    {a : ι → W'.Val} {v : ι → W.Val} (P : Lens (Basis Q) (Basis Q') → Prop)
    (act : ActsOn F Q' (⟦S⟧ (σ.r.val (Src.get r w w)) (σ.w.val (Place.get r w w))) K a)
    (out : ∀ z, σ.w.put r w (a z) w = v z) (hp : P (Args.Distinct.lens (h r w).2.1)) :
    ∃ L, ActsOn F Q (⟦Stmt.invoke σ h S⟧ r w) (fun z => L.lift (K z)) v ∧ P L :=
  ⟨_,(ActsOn.invoke act).congr (fun _ => rfl) out,hp⟩

/-- The reader borrows a clean slice above the encoded input and the same
exponent slice as the modular-power circuit. The other wires are spectators. -/
public theorem readAt_acts (room : 4*w+1 ≤ B+3) (out : Prefix w) :
    ∃ L : Lens (Basis (Work B)) (Basis (Bank w)),
      ActsOn F (Work B) (⟦readAt room⟧ ((),(),()) (out,()))
        (fun z => L.lift (operator (F := F) id (fun _ => 0) z)) (fun z => (result id (fun _ => 0) z,())) ∧
      ∀ (d a : BitVec w) (j : ZMod (2^w)), L.put (basis d a 0) (state false j) =
        basis d a (BitVec.ofNat w j.val) := by
  unfold readAt
  refine invoke_view (W' := [.vec w]) (a := fun z => (result id (fun _ : Fin w => 0) z,())) (P := fun L => ∀ (d a : BitVec w) (j : ZMod (2^w)),
    L.put (basis d a 0) (state false j) = basis d a (BitVec.ofNat w j.val))
        ?_ (fun _ => rfl) ?_
  · exact actsOn_readout (F := F) out
  intro d a j
  change (splice (2*w) (splice (3*w) (basis (B := B) d a 0).1 (WordTranslation.cleanCarry false))
    (digits j), ()) = _
  rw [funext (restore d a 0),← WordProbe.bits j]
  exact insert_exp (by omega) d a (digits j)

public abbrev Preparation (B w : ℕ) :=
  Stmt noOracle [.nat (3*w),.nat B,.nat w] [.vec w] (Work B)

@[expose] public circuit seed {B w : ℕ} (room : 4*w+1 ≤ B+3) (size B w) (in d a : vec w)
    (wire q : vec (B+3)) using noOracle :=
  loadParams (w := w) (by omega) d a q
  uniformExp (w := w) (by omega) q

private theorem clean_seed (room : 4*w+1 ≤ B+3) (r) : (seed room).Clean F r := by
  simp only [seed,loadParams,uniformExp,clean_hadamards,Circ.Clean,flipBits,Circ.gate₁,ite_self,and_self,implies_true]

private theorem seed_action (room : 4*w+1 ≤ B+3) (d a : BitVec w) :
    (seed room).op F ((),(),parameters d,parameters a,()) *ᵥ Pi.single (Basis.zero (Work B)) 1 =
      ∑ e : BitVec w, (Real.sqrt (2^w : ℕ) : ℂ)⁻¹ • Pi.single (basis d a e) 1 := by
  simp only [seed,Circ.op,Actuals.op_var,← mulVec_mulVec]
  rw [(Circ.Reversible.of_plain F _ (C := loadParams (B := B) (w := w) (by omega)) rfl).op_eq,
    funMatrix_mulVec_single]
  change (uniformExp _).op F _ *ᵥ Pi.single ((loadParams _).perm F ((),(),parameters d,parameters a,()) _) 1 = _
  rw [loaded]
  exact uniform_basis (by omega) d a

@[expose] public proc samplePhase {B w : ℕ} (prep : Preparation B w) (room : 4*w+1 ≤ B+3)
    (size B w) (in d a : vec w) (var out : vec w) (wire q : vec (B+3)) using noOracle :=
  var y : vec w
  seed room d a q
  prep y q
  readAt room out q

attribute [local static] Gate.numQubits List.ofFn_succ List.ofFn_zero Matrix.cons_val_zero Matrix.cons_val_succ

public theorem poly_samplePhase {B w : ℕ → ℕ} {prep : ∀ i, Preparation (B i) (w i)}
    (room : ∀ i, 4*w i+1 ≤ B i+3) (hw : PolyBd w) (hp : Stmt.Poly prep) :
    Stmt.Poly fun i => samplePhase (prep i) (room i) := by
  have := poly_readout hw
  poly_stmt

private def zBits (w : ℕ) : ZMod (2^w) ≃ BitVec w where
  toFun j := BitVec.ofNat w j.val
  invFun v := (v.toNat : ZMod (2^w))
  left_inv j := by simp [Nat.mod_eq_of_lt (ZMod.val_lt j)]
  right_inv v := by simp [ZMod.val_natCast_of_lt v.isLt]

/-- The ideal input fiber, embedded with the same fixed spectators as the reader. -/
private theorem fiber {L : Lens (Basis (Work B)) (Basis (Bank w))} (d a : BitVec w) (y : Fin w → Bool) (hd : 0<d.toNat)
    (view : ∀ j, L.put (basis d a 0) (state false j) = basis d a (BitVec.ofNat w j.val)) :
    (∑ e : BitVec w, if toBV y = BitVec.ofNat w (a.toNat^e.toNat%d.toNat) then
        (Real.sqrt (2^w : ℕ) : ℂ)⁻¹ • Pi.single (basis d a e) 1 else 0) =
      funMatrix (L.put (basis d a 0)) *ᵥ clean (FourierMatrix.input (2^w) d.toNat a.toNat (toBV y).toNat) := by
  rw [← (zBits w).sum_comp]
  simp only [clean,embed,Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true,zero_smul,zero_add,
    mulVec_sum,mulVec_smul,funMatrix_mulVec_single,view]
  apply Finset.sum_congr rfl
  intro j _
  have xval : ((zBits w) j).toNat = j.val := Nat.mod_eq_of_lt (ZMod.val_lt j)
  have small : a.toNat^j.val%d.toNat < 2^w := by
    exact (Nat.mod_lt _ hd).trans d.isLt
  rw [xval]
  change (if _ then _ • Pi.single (basis d a (BitVec.ofNat w j.val)) 1 else _) = _
  by_cases eq : a.toNat^j.val%d.toNat = (toBV y).toNat
  · have e : toBV y = BitVec.ofNat w (a.toNat^j.val%d.toNat) := by rw [eq,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    simp only [ite_eq_left e,FourierMatrix.input,ite_eq_left eq]
  · have e : toBV y ≠ BitVec.ofNat w (a.toNat^j.val%d.toNat) := by
      intro h
      apply eq
      simpa [Nat.mod_eq_of_lt small] using (congrArg BitVec.toNat h).symm
    simp only [ite_eq_right e,FourierMatrix.input,ite_eq_right eq,zero_smul]

private abbrev Event (w : ℕ) := Σ _ : Fin w → Bool, History w w

private theorem den_sample (prep : Preparation B w) (room : 4*w+1 ≤ B+3) (d a : BitVec w) (out : Prefix w) :
    ⟦samplePhase prep room⟧ ((),(),parameters d,parameters a,()) (out,()) =
      (⟦(seed room).toStmt⟧ ((),(),parameters d,parameters a,()) ()).bind fun _ =>
        (⟦prep⟧ ((),(),(),()) (fun _ => (0 : Word),())).bind fun _ =>
          (⟦readAt room⟧ ((),(),()) (out,())).map fun s => (s.1,()) := by
  run_proc [samplePhase]

private theorem sample_acts (prep : Preparation B w) (room : 4*w+1 ≤ B+3) (d a : BitVec w) (out : Prefix w)
    {K : (Fin w → Bool) → Operator (Work B)}
    (prepared : ActsOn F (Work B) (⟦prep⟧ ((),(),(),()) (fun _ => (0 : Word),())) K (fun y => (fun i => bitW (y i),()))) :
    ∃ L : Lens (Basis (Work B)) (Basis (Bank w)),
      (∀ (D A : BitVec w) (j : ZMod (2^w)), L.put (basis D A 0) (state false j) =
        basis D A (BitVec.ofNat w j.val)) ∧
      ActsOn F (Work B) (⟦samplePhase prep room⟧ ((),(),parameters d,parameters a,()) (out,()))
        (fun z : Event w => L.lift (operator (F := F) id (fun _ => 0) z.2) * K z.1 *
          (seed room).op F ((),(),parameters d,parameters a,()))
        (fun z => (result id (fun _ => 0) z.2,())) := by
  obtain ⟨L,read,view⟩ := readAt_acts (F := F) room out
  refine ⟨L,view,?_⟩
  rw [den_sample]
  let last := (⟦readAt room⟧ ((),(),()) (out,())).map (fun a => (a.1,()))
  have finish : ActsOn F (Work B) last (fun z => L.lift (operator (F := F) id (fun _ => 0) z))
      (fun z => (result id (fun _ => 0) z,())) := read.map _
  let mid := (⟦prep⟧ ((),(),(),()) (fun _ => (0 : Word),())).bind (fun _ => last)
  have hmid : ActsOn F (Work B) mid (fun z : Event w =>
      L.lift (operator (F := F) id (fun _ => 0) z.2) * K z.1) (fun z => (result id (fun _ => 0) z.2,())) :=
    ActsOn.bind (f := fun _ => last) (ι' := fun _ => History w w)
      (L := fun _ z => L.lift (operator (F := F) id (fun _ => 0) z))
      (b := fun _ z => (result id (fun _ => 0) z,())) prepared (fun _ => finish)
  exact AppliesOn.bind (f := fun _ => mid)
    (clean_seed (F := F) room ((),(),parameters d,parameters a,())).appliesOn hmid

private theorem lifted_mass {A U : Type} [Fintype A] [Fintype U] [DecidableEq A] [DecidableEq U]
    (L : Lens A U) (q : A) (M : Matrix U U ℂ) (v : U → ℂ) :
    nsq (L.lift M *ᵥ (funMatrix (L.put q) *ᵥ v)) = nsq (M *ᵥ v) := by
  rw [mulVec_mulVec,L.lift_mul_put,← mulVec_mulVec,nsq_mulVec_of_isometry _ (funMatrix_isometry (L.put_injective q))]

private theorem sum_bits (g : ℕ → ℝ) : (∑ y : Fin w → Bool, g (toBV y).toNat) =
    ∑ i ∈ Finset.range (2^w), g i := by
  let e : (Fin w → Bool) ≃ Fin (2^w) :=
    (Equiv.ofBijective (toBV (n := w)) (Function.bijective_iff_has_inverse.2
      ⟨ofBV w,ofBV_toBV,toBV_ofBV⟩)).trans ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩
  exact (e.sum_comp (fun i => g i.val)).trans (Fin.sum_univ_eq_sum_range g _)

private theorem sum_labels (g : ℕ → ℝ) : (∑ j : ZMod (2^w), g j.val) = ∑ i ∈ Finset.range (2^w), g i := by
  let e := (zBits w).trans (show BitVec w ≃ Fin (2^w) from ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩)
  convert (e.sum_comp (fun i => g i.val)).trans (Fin.sum_univ_eq_sum_range g _) using 1
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg g (Nat.mod_eq_of_lt (ZMod.val_lt j)).symm

private theorem phase_score (prep : Preparation B w) (room : 4*w+1 ≤ B+3) (hw : 0<w)
    (d a : BitVec w) (hd : 1<d.toNat) (out : Prefix w)
    {K : (Fin w → Bool) → Operator (Work B)}
    (prepared : ActsOn F (Work B) (⟦prep⟧ ((),(),(),()) (fun _ => (0 : Word),())) K (fun y => (fun i => bitW (y i),())))
    (action : ∀ y, K y *ᵥ (∑ e : BitVec w, (Real.sqrt (2^w : ℕ) : ℂ)⁻¹ • Pi.single (basis d a e) 1) =
        ∑ e : BitVec w, if toBV y = BitVec.ofNat w (a.toNat^e.toNat%d.toNat) then
          (Real.sqrt (2^w : ℕ) : ℂ)⁻¹ • Pi.single (basis d a e) 1 else 0)
    (accept : ℕ → Bool) :
    (∑ c ∈ (Finset.range (2^w)).filter (fun c => accept c),
      ModularSpectrum.marginal (2^w) c d.toNat a.toNat)/2 ≤
      val ((close F (⟦samplePhase prep room⟧ ((),(),parameters d,parameters a,()) (out,()))).map
        fun s => if accept (natOfBits s.1) then 1 else 0) (Ket.zero (B+3)) := by
  obtain ⟨L,view,act⟩ := sample_acts prep room d a out prepared
  rw [act.val_zero]
  let mass := fun y => ∑ c ∈ (Finset.range (2^w)).filter (fun c => accept c),
    ‖output (2^w) c d.toNat a.toNat y‖^2/2
  have each (y : Fin w → Bool) : mass (toBV y).toNat ≤
      ∑ z : History w w, if accept (natOfBits (result id (fun _ => 0) z)) then
        nsq (operator (F := F) id (fun _ => 0) z *ᵥ clean (input (2^w) d.toNat a.toNat (toBV y).toNat)) else 0 := by
    rw [weight id 0 (fun j => by simp) _ (by simp [natOfBits])]
    rw [show natOfBits (fun _ : Fin w => (0 : Word))=0 by simp [natOfBits]]
    apply le_trans _ (AdaptiveLaw.success AdaptiveLaw.flat w hw accept _)
    simp only [mass,Finset.sum_filter,output_weight]
    rw [← sum_labels]
    simp only [ZMod.natCast_zmod_val,Finset.sum_div,ite_div,zero_div]
    exact le_rfl
  calc
    _ = ∑ y ∈ Finset.range d.toNat, mass y := by
      simp_rw [← born_marginal]
      rw [Finset.sum_comm,Finset.sum_div]
      simp only [mass,Finset.sum_div]
    _ ≤ ∑ y ∈ Finset.range (2^w), mass y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono d.isLt.le) (fun _ _ _ => by dsimp [mass]; positivity)
    _ = ∑ y : Fin w → Bool, mass (toBV y).toNat := (sum_bits mass).symm
    _ ≤ _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_le_sum
      intro y _
      apply (each y).trans_eq
      apply Finset.sum_congr rfl
      intro z _
      simp only [ite_mul,one_mul,zero_mul,← mulVec_mulVec,seed_action,action,fiber d a y (by omega) (view d a),lifted_mass]

/-- One uniform native phase-sampling procedure, with a constructible
polynomial workspace and at least half the ideal probability of every
accepted set of Fourier labels. -/
public theorem exists_phase : ∃ (cap : LenExpr)
    (S : ∀ w, Stmt noOracle [.nat (cap.eval w),.nat w,.vec w,.vec w] [.vec w] (Work (cap.eval w))),
    Stmt.Poly S ∧ ∀ w, 2≤w → ∀ (F : noOracle.QOracle) (d a : BitVec w),
    1<d.toNat → a.toNat<d.toNat → ∀ (out : Prefix w) (accept : ℕ → Bool),
      (∑ c ∈ (Finset.range (2^w)).filter (fun c => accept c), ModularSpectrum.marginal (2^w) c d.toNat a.toNat)/2 ≤
        val ((close F (⟦S w⟧ ((),(),parameters d,parameters a,()) (out,()))).map
          fun s => if accept (natOfBits s.1) then 1 else 0) (Ket.zero (cap.eval w+3)) := by
  obtain ⟨cap,room,prep,poly,prepared⟩ := exists_sized_preparation
  have fit w : 4*w+1 ≤ cap.eval w+3 := (room w).trans (Nat.le_add_right ..)
  refine ⟨cap,fun w => samplePhase (prep w) (fit w),poly_samplePhase fit PolyBd.var poly,?_⟩
  intro w hw F d a hd ha out accept
  obtain ⟨K,act,hK⟩ := prepared w hw F (fun _ => 0)
  exact phase_score _ (fit w) (by omega) d a hd out act (hK d a hd ha _) accept

end Crypto.Complexity.Factoring.WordPhase
