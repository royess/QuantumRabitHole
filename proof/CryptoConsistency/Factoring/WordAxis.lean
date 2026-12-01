module

public import CryptoConsistency.Factoring.WordCandidate
public import CryptoConsistency.Factoring.WordVote

/-! # Adaptive choice of the next Fourier quadrature -/

namespace Crypto.Complexity.Factoring.WordAxis
open Crypto.Lang WordArithmetic WordCandidate FrequencyDecoder

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {n : ℕ}

/-- Compare 4u with 2^k and 3·2^k without storing either in a single word. -/
@[expose] public proc chooseAxis {n : ℕ} (size n) (in k : idx n) (in u : vec n)
    (var imag reverse : word) :=
  var scaled : vec (n+2)
  var bound : vec (n+2)
  copy u scaled[2 ..+ n]
  bound[k] := 1
  less bound scaled imag
  reverse := 0
  if imag ≠ 0 then
    bound[k+1] := 1
    less scaled bound imag
    reverse := imag ^^^ 1

public theorem poly_chooseAxis {sig : ℕ → QSig Ω Ξ} {w : ℕ → ℕ} (hw : PolyBd w) :
    Stmt.Poly fun i => chooseAxis (Θ := sig i) (n := w i) := by
  have := poly_addCarry (sig := sig) (hw.add (PolyBd.const 2))
  poly_stmt

private theorem scaled_value (u : Fin n → Word) :
    natOfBits (splice 2 (fun _ : Fin (n+2) => (0 : Word)) u) = 4*natOfBits u := by
  have tail : (fun i : Fin n => splice 2 (fun _ : Fin (n+2) => (0 : Word)) u i.succ.succ) = u := by
    funext i
    simp [splice]; omega
  rw [value_cons,value_cons,tail]
  simp [splice]
  ring

private theorem bound_values (k : Fin n) :
    let z := fun _ : Fin (n+2) => (0 : Word)
    let i : Fin (n+2) := ⟨k.val,by omega⟩
    let j : Fin (n+2) := ⟨k.val+1,by omega⟩
    let b := Function.update z i 1
    natOfBits b = 2^k.val ∧ natOfBits (Function.update b j 1) = 3*2^k.val := by
  intro z i j b
  have h := digit_update z i true
  have hj := digit_update b j true
  have ne : j ≠ i := by apply Fin.ne_of_val_ne; dsimp [i,j]; omega
  have eq : natOfBits b = 2^k.val := by simpa [z,natOfBits,b,i] using h
  refine ⟨eq,?_⟩
  rw [eq] at hj
  have zero : b j=0 := Function.update_of_ne ne ..
  have eq' := hj
  simp [zero,j,pow_succ] at eq'
  exact eq'.trans (by ring)

public theorem den_chooseAxis (k : Fin n) (u : Fin n → Word) (imag reverse : Word) :
    let p := probe (2^k.val) (natOfBits u)
    ⟦chooseAxis (Θ := Θ)⟧ { k,u } { imag,reverse } =
      .done (bitW (p.1 == .imag),bitW p.2,()) := by
  intro p
  run_proc [chooseAxis,den_less]
  simp only [scaled_value,(bound_values k).1,(bound_values k).2]
  by_cases low : 4*natOfBits u ≤ 2^k.val
  · simp [p,probe,low,not_lt.mpr low]; rfl
  · by_cases high : 3*2^k.val ≤ 4*natOfBits u
    · simp [p,probe,low,high,lt_of_not_ge low,not_lt.mpr high]; rfl
    · simp [p,probe,low,high,lt_of_not_ge low,lt_of_not_ge high]

end Crypto.Complexity.Factoring.WordAxis
