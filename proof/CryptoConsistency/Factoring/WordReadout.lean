module

public import CryptoConsistency.Factoring.WordAxis
public import CryptoConsistency.Factoring.AdaptiveLaw

/-! # Adaptive Fourier readout on the word RAM -/

namespace Crypto.Complexity.Factoring.WordReadout
open Crypto.Lang Crypto.Comp Matrix Quantum WordProbe WordBatch WordVote WordAxis
open FrequencyDecoder RepeatedProbe TranslationTest AdaptiveLaw

variable {n : ℕ} {F : noOracle.QOracle}

public abbrev Prefix (n : ℕ) := Fin n → Word
public abbrev Ballots (n : ℕ) := Fin (8*n+1) → Bool

@[expose] public proc readDigit {n : ℕ} (size n) (in i : idx n) (var u : vec n)
    (wire c : vec (n+1)) (wire x : vec n) using noOracle :=
  var imag : word
  var reverse : word
  var out : word
  let k : idx (n+1) := n-1-i
  chooseAxis i u imag reverse
  majorityShot k imag out c x
  u[i] := out ^^^ reverse

@[expose] public proc readout {n : ℕ} (size n) (var u : vec n) (wire c : vec (n+1)) (wire x : vec n)
    using noOracle :=
  fill 0 u
  for i in range n do readDigit i u c x

public theorem poly_readout {w : ℕ → ℕ} (hw : PolyBd w) :
    Stmt.Poly fun i => readout (n := w i) := by
  have := poly_majorityShot hw
  have := poly_chooseAxis (sig := fun _ => noOracle) hw
  poly_stmt

@[expose] public def ax (i : Fin n) (u : Prefix n) := probe (2^i.val) (natOfBits u)
@[expose] public def position (i : Fin n) : Fin (n+1) := ⟨n-1-i.val,by omega⟩
@[expose] public def put (i : Fin n) (u : Prefix n) (z : Ballots n) :=
  Function.update u i (bitW (FlatProbe.vote (8*n+1) (count z) ^^ (ax i u).2))
@[expose] public noncomputable def ops (i : Fin n) (u : Prefix n) (z : Ballots n) :=
  prodRev fun j => kraus (F := F) (position i) (ax i u).1 (z j)

private theorem place_bank {α : Type} (t : Comp noOracle α) :
    place (fun j => if j<n+1 then j else if j-(n+1)<n then n+1+(j-(n+1)) else j-(n+1)-n)
      (n+1+n) (n+1+n) t = t := by
  rw [place,placement_congr (win' := id) (fun j h => by dsimp; split_ifs <;> omega),placement_id,rename_id]

public theorem actsOn_digit (i : Fin n) (u : Prefix n) :
    ActsOn F (Bank n) (⟦readDigit⟧ ((),i,()) (u,())) (ops (F := F) i u) (fun z => (put i u z,())) := by
  run_proc [readDigit,den_chooseAxis]
  rw [place_bank]
  refine ActsOn.congr ((actsOn_majorityShot F (position i) (ax i u).1 0).map _) (fun _ => rfl) ?_
  intro z
  change (Function.update u i (bitW _ ^^^ bitW _),()) = _
  have xor (b c : Bool) : bitW b ^^^ bitW c = bitW (b ^^ c) := by cases b <;> cases c <;> rfl
  rw [xor]; rfl

public abbrev History (n l : ℕ) := Fin l → Ballots n

public def result : {l : ℕ} → (Fin l → Fin n) → Prefix n → History n l → Prefix n
  | 0, _, u, _ => u
  | _+1, is, u, z => result (Fin.tail is) (put (is 0) u (z 0)) (Fin.tail z)

public noncomputable def operator : {l : ℕ} → (Fin l → Fin n) → Prefix n → History n l → Operator (Bank n)
  | 0, _, _, _ => 1
  | _+1, is, u, z => operator (Fin.tail is) (put (is 0) u (z 0)) (Fin.tail z) * ops (F := F) (is 0) u (z 0)

private theorem actsOn_stages {l : ℕ} (idx : Fin l → Fin n) (u : Prefix n)
    (body : Fin l → Prefix n × Unit → Comp noOracle (Prefix n × Unit))
    (stage : ∀ i v, ActsOn F (Bank n) (body i (v,())) (ops (F := F) (idx i) v)
      (fun z => (put (idx i) v z,()))) :
    ActsOn F (Bank n) (forM body (u,())) (operator (F := F) idx u) (fun z => (result idx u z,())) := by
  induction l generalizing u with
  | zero => exact (ActsOn.done (u,())).reindex (Equiv.ofUnique ..)
  | succ l ih =>
    rw [forM_succ]
    exact ((stage 0 u).bind fun z => ih (Fin.tail idx) (put (idx 0) u z) (Fin.tail body)
      (fun i => stage i.succ)).reindex
      ((Fin.consEquiv (fun _ => Ballots n)).symm.trans (Equiv.sigmaEquivProd ..).symm)

public theorem actsOn_readout (old : Prefix n) :
    ActsOn F (Bank n) (⟦readout⟧ ((),()) (old,())) (operator (F := F) id (fun _ => 0))
      (fun z => (result id (fun _ => 0) z,())) := by
  run_proc [readout]
  apply actsOn_stages
  intro i v
  simp only [place_bank]
  exact ((actsOn_digit (F := F) i v).map (fun x => (x.1,()))).map (fun x => (x.1,()))

private theorem put_value (i : Fin n) (u : Prefix n) (small : natOfBits u < 2^i.val) (z : Ballots n) :
    natOfBits (put i u z) =
      nextPrefix i (natOfBits u) (FlatProbe.vote (8*n+1) (count z)) := by
  have old : (u i).getLsbD 0 = false :=
    (WordArithmetic.value_bit u i).symm.trans (Nat.testBit_lt_two_pow small)
  simpa only [put,nextPrefix,ax,old,Bool.toNat_false,mul_zero,Nat.add_zero] using WordArithmetic.digit_update u i
    (FlatProbe.vote (8*n+1) (count z) ^^ (ax i u).2)

private theorem put_lt (i : Fin n) (u : Prefix n) (small : natOfBits u < 2^i.val) (z : Ballots n) :
    natOfBits (put i u z) < 2^(i.val+1) := by
  rw [put_value i u small,nextPrefix,pow_succ]
  cases FlatProbe.vote (8*n+1) (count z) ^^ (probe (2^i.val) (natOfBits u)).2 <;> simp <;> omega

/-- The complete adaptive transcript is diagonal in Fourier frequency.
The continuation can accept any subset of the decoded output labels. -/
public theorem weight {l : ℕ} (idx : Fin l → Fin n) (k : ℕ)
    (order : ∀ j, (idx j).val = k+j.val) (u : Prefix n) (small : natOfBits u < 2^k)
    (f : State (2^n)) (accept : ℕ → Bool) :
    (∑ z : History n l, if accept (natOfBits (result idx u z)) then
      nsq (operator (F := F) idx u z *ᵥ clean f) else 0) =
      diagonal f (fun c => law flat n accept c l k (natOfBits u)) := by
  induction l generalizing k u f with
  | zero =>
    simp only [result,operator,one_mulVec,clean_mass,law]
    split <;> simp [RepeatedProbe.diagonal,nsq,← Finset.sum_div,FourierMatrix.parseval]
  | succ l ih =>
    let i := idx 0
    have hi : i.val=k := by simpa [i] using order 0
    have tail (j : Fin l) : (Fin.tail idx j).val = k+1+j.val := by
      rw [Fin.tail,order]; simp [Nat.add_assoc,Nat.add_comm 1]
    rw [← (Fin.consEquiv (fun _ : Fin (l+1) => Ballots n)).sum_comp,Fintype.sum_prod_type]
    let a := (ax i u).1
    let t : ZMod (2^n) := 2^(position i).val
    let w := fun (b : Bool) (c : ZMod (2^n)) =>
      law flat n accept c l (k+1) (nextPrefix k (natOfBits u) b)
    have next (z : Ballots n) :
        (∑ zs : History n l, if accept (natOfBits (result idx u (Fin.cons z zs))) then
          nsq (operator (F := F) idx u (Fin.cons z zs) *ᵥ clean f) else 0) =
        diagonal (path a t z f) (w (FlatProbe.vote (8*n+1) (count z))) := by
      have s : natOfBits u < 2^i.val := hi ▸ small
      have e := ih (Fin.tail idx) (k+1) tail (put i u z) (hi ▸ put_lt i u s z) (path a t z f)
      simp only [result,operator,Fin.cons_zero,Fin.tail_cons,← mulVec_mulVec]
      simp only [ops,batch_branch]
      simpa only [put_value i u s z,hi,w] using e
    calc
      _ = ∑ z : Ballots n, RepeatedProbe.diagonal (path a t z f) (w (FlatProbe.vote (8*n+1) (count z))) :=
        Finset.sum_congr rfl (fun z _ => next z)
      _ = _ := by
        have h := transcript_weight (position i) a (8*n+1) 0 f (fun j => w (FlatProbe.vote (8*n+1) j))
        simp only [Nat.zero_add] at h
        rw [h]
        congr 1
        funext c
        rw [FlatProbe.terminal _ n (fun b => w b c)]
        simp only [law.eq_2,flat,w,a,ax,position,AdaptiveLaw.shift,hi,Nat.cast_pow,Nat.cast_ofNat]

/-- On the native machine, every selected Fourier label retains at least
half its ideal Born probability. The input amplitudes may be unnormalized. -/
public theorem success (hn : 0<n) (old : Prefix n) (f : State (2^n)) (accept : ℕ → Bool) :
    (∑ c : ZMod (2^n), if accept c.val then ‖ZMod.dft f c‖^2/(2^n:ℕ) else 0)/2 ≤
      val ((close F (⟦readout⟧ ((),()) (old,()))).map fun s => if accept (natOfBits s.1) then 1 else 0)
        (clean f ∘ Basis.equiv (Bank n)) := by
  rw [(actsOn_readout (F := F) old).val_map]
  simp only [ite_mul,one_mul,zero_mul]
  rw [weight id 0 (fun j => by simp) _ (by simp [natOfBits])]
  simpa [natOfBits] using AdaptiveLaw.success flat n hn accept f

end Crypto.Complexity.Factoring.WordReadout
