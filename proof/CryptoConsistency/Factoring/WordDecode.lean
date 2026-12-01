module

public import CryptoConsistency.Factoring.WordRecovery
public import CryptoConsistency.Factoring.WordPhase

/-! # Decoding the native phase register without an external precision input -/

namespace Crypto.Complexity.Factoring.WordDecode
open Crypto.Lang WordArithmetic WordRecovery WordCandidate WordSeed

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {w n : ℕ}

/-- Pad the phase with a high zero and construct Q = 2^w and the Euclidean
sentinel Q+1 directly in the machine's (w+1)-digit registers. -/
@[expose] public proc decode {w : ℕ} (size w) (in d a c : vec w) (var factor : vec w) (var ok : word) :=
  var phase : vec (w+1)
  var Q : vec (w+1)
  var cap : vec (w+1)
  copy c phase[0 ..+ w]
  Q[w] := 1
  cap[w] := 1
  cap[0] := 1
  recoverPhase d a phase Q cap factor ok

public theorem poly_decode {sig : ℕ → QSig Ω Ξ} {w : ℕ → ℕ} (hw : PolyBd w) :
    Stmt.Poly fun i => decode (Θ := sig i) (w := w i) := by
  have := poly_recoverPhase (sig := sig) hw hw
  poly_stmt

/-- Zero extending a register leaves its unsigned value unchanged. -/
public theorem pad_value (h : n ≤ w) (c : Fin n → Word) :
    natOfBits (splice 0 (fun _ : Fin w => (0 : Word)) c) = natOfBits c := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i<w
  · let j : Fin w := ⟨i,inside⟩
    rw [show i = j.val from rfl,value_bit]
    by_cases low : i<n
    · let k : Fin n := ⟨i,low⟩
      rw [show j.val=k.val from rfl,value_bit]
      simp [splice,low,j,k]
    · have high : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow ((natOfBits_lt c).trans_le high)]
      simp [splice,low,j]
  · have high : 2^w ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    have high' := (Nat.pow_le_pow_right (by decide : 0<2) h).trans high
    rw [Nat.testBit_lt_two_pow ((natOfBits_lt _).trans_le high),
      Nat.testBit_lt_two_pow ((natOfBits_lt c).trans_le high')]

public theorem params_value (v : BitVec w) : natOfBits (parameters v) = v.toNat := by
  exact value_of_bits v.toNat v.isLt

public theorem den_decode (d a c t : Fin w → Word) (flag : Word) (hw : 0<w)
    (hd : 1<natOfBits d) (ha : natOfBits a < natOfBits d) :
    ∃ z f, ⟦decode (Θ := Θ)⟧ { d,a,c } { factor := t,ok := flag } = .done (z,f,()) ∧
      result z f = ClassicalTrial.recover (natOfBits d) (natOfBits a) (natOfBits c) (2^w) := by
  let zero := fun _ : Fin (w+1) => (0 : Word)
  let Q := Function.update zero (Fin.last w) 1
  let cap := Function.update Q 0 1
  have step := digit_update zero (Fin.last w) true
  have qval : natOfBits Q=2^w := by simpa [zero,Q,natOfBits] using step
  have ne : (0 : Fin (w+1)) ≠ Fin.last w := by apply Fin.ne_of_val_ne; simpa using hw.ne
  have clear : Q 0=0 := Function.update_of_ne ne ..
  have step' := digit_update Q 0 true
  have cval : natOfBits cap=2^w+1 := by simpa [cap,clear,qval] using step'
  obtain ⟨z,f,den,eq⟩ := den_recoverPhase (Θ := Θ) d a t (splice 0 zero c) Q cap flag hd ha
    (qval ▸ pow_pos (by decide) w) (by omega)
  refine ⟨z,f,?_,?_⟩
  · run_proc [decode]
    erw [den]; rfl
  · rw [qval] at eq
    exact eq.trans (congrArg (fun v => ClassicalTrial.recover (natOfBits d) (natOfBits a) v (2^w)) (pad_value (Nat.le_succ w) c))

end Crypto.Complexity.Factoring.WordDecode
