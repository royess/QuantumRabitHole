module

public import CryptoConsistency.Factoring.WordTranslation
public import Crypto.Circuit.Sound
import Batteries.Data.BitVec.Lemmas

/-! # A reusable native measurement of one Fourier quadrature -/

namespace Crypto.Complexity.Factoring.WordProbe
open Crypto.Lang Crypto.Comp Matrix Quantum Finset WordTranslation FrequencyDecoder TranslationTest

variable {n : ℕ} {F : noOracle.QOracle}

public abbrev Bank (n : ℕ) := [Shape.bits (n+1),Shape.bits n]

@[expose] public def digits (x : ZMod (2^n)) : Fin n → Bool := fun i => x.val.testBit i

@[expose] public def state (b : Bool) (x : ZMod (2^n)) : Basis (Bank n) := (cleanCarry b,digits x,())

@[expose] public noncomputable def embed (v : Bool → ZMod (2^n) → ℂ) : Basis (Bank n) → ℂ :=
  ∑ x, ∑ b, v b x • Pi.single (state b x) 1

private theorem bits (x : ZMod (2^n)) : toBV (digits x) = BitVec.ofNat n x.val := by
  ext j hj
  simp [toBV,digits,BitVec.getElem_eq_testBit_toNat,hj]

private theorem shift_at (k : Fin (n+1)) (b : Bool) (x : ZMod (2^n)) :
    WordTranslation.shift.perm F ((),k,()) (state b x) = state b (x+(if b then 2^k.val else 0)) := by
  obtain ⟨y,perm,value⟩ := shift_basis (F := F) k b (digits x)
  change WordTranslation.shift.perm F ((),k,()) (cleanCarry b,digits x,()) = _
  rw [perm]
  congr 1
  apply congrArg (fun z => (z, ()))
  have eq : toBV y = toBV (digits (x+(if b then 2^k.val else 0))) := by
    rw [value,bits,bits]
    apply BitVec.eq_of_toNat_eq
    cases b
    · simp
    · have hz : (2:ZMod (2^n))^k.val = ((2^k.val : ℕ) : ZMod (2^n)) := by push_cast; rfl
      simp only [Bool.toNat_true, mul_one, ite_true, BitVec.toNat_add, BitVec.toNat_ofNat,hz,ZMod.val_add,ZMod.val_natCast]
      rw [Nat.mod_eq_of_lt (ZMod.val_lt x),Nat.mod_mod]
  exact funext fun i => by simpa [toBV] using congrArg (fun z : BitVec n => z[i.val]) eq

private theorem shift_embed (k : Fin (n+1)) (v : Bool → ZMod (2^n) → ℂ) :
    WordTranslation.shift.op F ((),k,()) *ᵥ embed v =
      embed (fun b j => v b (if b then j-2^k.val else j)) := by
  rw [(Circ.Reversible.of_plain F _ (C := WordTranslation.shift) rfl).op_eq]
  simp only [embed,mulVec_sum,mulVec_smul,funMatrix_mulVec_single,shift_at]
  rw [sum_comm,sum_comm (f := fun x b => v b (if b then x-2^k.val else x) • _)]
  apply sum_congr rfl
  intro b _
  cases b
  · simp
  · simp only [ite_true]
    rw [← (Equiv.addRight (-(2^k.val) : ZMod (2^n))).sum_comp _]
    · simp [sub_eq_add_neg]
    · exact fun _ _ => mem_univ _

private circuit had {n : ℕ} (size n) (wire c : vec (n+1)) (wire x : vec n) using noOracle :=
  H c[0]

private circuit phaseGate {n : ℕ} (size n) (wire c : vec (n+1)) (wire x : vec n) using noOracle :=
  S c[0]

private def controlLens (n : ℕ) : Lens (Basis (Bank n)) Bool where
  get q := q.1 0
  put q b := (Function.update q.1 0 b,q.2)
  get_put := by simp
  put_get := by simp
  put_put := by simp

private theorem control_put (b z : Bool) (x : ZMod (2^n)) :
    (controlLens n).put (state b x) z = state z x := by
  refine Prod.ext ?_ rfl
  funext i
  by_cases h : i = 0
  · subst i; simp [controlLens,state,cleanCarry]
  · simp [controlLens,state,cleanCarry,h]

private theorem control_col (U : Matrix Bool Bool ℂ) (b : Bool) (x : ZMod (2^n)) :
    (controlLens n).lift U *ᵥ Pi.single (state b x) 1 =
      ∑ z : Bool, U z b • Pi.single (state z x) 1 := by
  let L := controlLens n
  have eq := congrArg (fun M : Matrix (Basis (Bank n)) Bool ℂ => M *ᵥ Pi.single b 1)
    (L.lift_mul_put U (state b x))
  have col : U *ᵥ Pi.single b 1 = ∑ z : Bool, U z b • Pi.single z 1 := by
    ext z
    simp [Pi.single_apply]
  simpa only [← mulVec_mulVec,funMatrix_mulVec_single,control_put,col,mulVec_sum,mulVec_smul,L] using eq

private theorem control_embed (U : Matrix (BitVec 1) (BitVec 1) ℂ) (v : Bool → ZMod (2^n) → ℂ) :
    (controlLens n).lift (.of fun z b => U (BitVec.ofBool z) (BitVec.ofBool b)) *ᵥ embed v =
      embed (TranslationTest.single U v) := by
  simp only [embed,mulVec_sum,mulVec_smul,control_col]
  apply sum_congr rfl
  intro x _
  simp only [smul_sum,smul_smul,TranslationTest.single,sum_smul,of_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro b _
  rw [mul_comm]

private theorem had_op :
    (had (n := n)).op F ((),()) = (controlLens n).lift
      (.of fun z b => Gate.h.mat (BitVec.ofBool z) (BitVec.ofBool b)) := by
  ext a b
  change (if _ then _ else _) = (if _ then _ else _)
  congr 1
  change (if a.1 0 && b.1 0 then _ else _) = Gate.h.mat (BitVec.ofBool (a.1 0)) (BitVec.ofBool (b.1 0))
  cases a.1 0 <;> cases b.1 0 <;> simp [Gate.mat,BitVec.ofBool]

private theorem phase_op :
    (phaseGate (n := n)).op F ((),()) = (controlLens n).lift
      (.of fun z b => Gate.s.mat (BitVec.ofBool z) (BitVec.ofBool b)) := by
  ext a b
  change (if _ then _ else _) = (if _ then _ else _)
  congr 1
  change Gate.s.op (a.1 0,()) (b.1 0,()) = Gate.s.mat (BitVec.ofBool (a.1 0)) (BitVec.ofBool (b.1 0))
  cases a.1 0 <;> cases b.1 0 <;> simp [Gate.op,phaseOp,Gate.mat,diagonal_apply,BitVec.ofBool] <;> exact fun h => Bool.noConfusion (congrArg Prod.fst h)

/-- A uniform Hadamard test with a runtime shift and quadrature selector. -/
@[expose] public circuit pulse {n : ℕ} (size n) (in k : idx (n+1)) (in imag : word)
    (wire c : vec (n+1)) (wire x : vec n) using noOracle :=
  H c[0]
  WordTranslation.shift k c x
  if imag ≠ 0 then S c[0]
  H c[0]

public theorem pulse_apply (k : Fin (n+1)) (axis : Axis) (f : ZMod (2^n) → ℂ) :
    pulse.op F ((),k,bitW (axis == .imag),()) *ᵥ embed (fun b x => if b then 0 else f x) =
      embed (branch axis (2^k.val) f) := by
  let M := WordTranslation.shift.op F ((),k,())
  let I : Operator (Bank n) := .of fun a b => if a = (a.1,a.2.1,()) then M a b else 0
  have idM : I = M := by ext ⟨a,b,⟨⟩⟩ v; simp [I]
  cases axis
  · change (((had.op F ((),()) * 1) * I) * had.op F ((),())) *ᵥ _ = _
    rw [idM,mul_one]
    simp only [← mulVec_mulVec,had_op,control_embed,M,shift_embed,branch]
  · change (((had.op F ((),()) * phaseGate.op F ((),())) * I) * had.op F ((),())) *ᵥ _ = _
    rw [idM]
    simp only [← mulVec_mulVec,had_op,phase_op,control_embed,M,shift_embed,branch]

@[expose] public circuit resetControl {n : ℕ} (size n) (in measured : word) (wire c : vec (n+1)) (wire x : vec n) using noOracle :=
  if measured ≠ 0 then X c[0]

/-- Measure one quadrature and reset its control for the next probe. -/
@[expose] public proc shot {n : ℕ} (size n) (in k : idx (n+1)) (in imag : word) (var out : word)
    (wire c : vec (n+1)) (wire x : vec n) using noOracle :=
  pulse k imag c x
  out ← measure c[0]
  resetControl out c x

attribute [local static] Gate.numQubits List.ofFn_succ List.ofFn_zero Matrix.cons_val_zero Matrix.cons_val_succ

public theorem poly_shot {w : ℕ → ℕ} (hw : PolyBd w) : Stmt.Poly fun n => shot (n := w n) := by
  poly_stmt

private theorem clean_pulse (r) : (pulse (n := n)).Clean F r := by
  simp only [pulse,Circ.Clean,Circ.gate₁,WordTranslation.shift,forward,backward,Circ.cnot,Circ.ccx,
    and_self,ite_self,implies_true]

private def readBit (b : Bool) : Operator (Bank n) :=
  diagonal fun q => if q.1 0 = b then 1 else 0

private def toggle (b : Bool) (q : Basis (Bank n)) : Basis (Bank n) :=
  if b then (controlLens n).put q (!q.1 0) else q

public noncomputable def kraus (k : Fin (n+1)) (axis : Axis) (b : Bool) : Operator (Bank n) :=
  funMatrix (toggle b) * readBit b * pulse.op F ((),k,bitW (axis == .imag),())

set_option maxHeartbeats 400000 in
public theorem actsOn_shot (k : Fin (n+1)) (axis : Axis) (out : Word) :
    ActsOn F (Bank n) (⟦shot⟧ ((),k,bitW (axis == .imag),()) (out,()))
      (kraus (F := F) k axis) (fun b => (bitW b,())) := by
  unfold shot
  refine ActsOn.congr (AppliesOn.bind (.invoke (clean_pulse (F := F) _).appliesOn)
    ((ActsOn.measure _ _ _ _).bind_applies (U := fun b => funMatrix (toggle (n := n) b)) (b := fun b => (bitW b,())) ?_)) ?_ ?_
  · intro b
    cases b <;> exact (Circ.Reversible.of_plain F _ (C := resetControl (n := n)) rfl).appliesOn_invoke
  · intro b
    unfold kraus
    congr 1
    ext ⟨a,x,⟨⟩⟩ v
    change (if (a,x,()) = (a,x,()) then _ else 0) = _
    rw [ite_eq_left rfl]
    obtain ⟨_,_,⟨⟩⟩ := v; rfl
  · intro b; rfl

private theorem reset_state (b : Bool) (x : ZMod (2^n)) :
    toggle b (state b x) = state false x := by
  cases b
  · rfl
  · exact control_put true false x

private theorem project_embed (b : Bool) (v : Bool → ZMod (2^n) → ℂ) :
    funMatrix (toggle b) *ᵥ (readBit b *ᵥ embed v) =
      embed (fun h x => if h then 0 else v b x) := by
  simp only [embed,readBit,mulVec_sum,mulVec_smul,diagonal_mulVec_single,funMatrix_mulVec_single]
  apply sum_congr rfl
  intro x _
  have low (z : Bool) : (state z x).1 0 = z := by simp [state,cleanCarry]
  cases b <;> simp [low,reset_state]

/-- Every measured branch restores the control to zero and retains precisely
the work-register amplitudes used by the Fourier probability calculation. -/
public theorem shot_branch (k : Fin (n+1)) (axis : Axis) (f : ZMod (2^n) → ℂ) (b : Bool) :
    kraus (F := F) k axis b *ᵥ embed (fun z x => if z then 0 else f x) =
      embed (fun z x => if z then 0 else branch axis (2^k.val) f b x) := by
  rw [kraus,← mulVec_mulVec,← mulVec_mulVec,pulse_apply,project_embed]

end Crypto.Complexity.Factoring.WordProbe
