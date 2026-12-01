module

public import CryptoConsistency.Factoring.ReversibleGates
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq

/-! # In-place controlled dyadic translation using native reversible gates -/

namespace Crypto.Complexity.Factoring.ControlledTranslation
open Formulas Matrix

/-- A ripple carry into the high bits is computed on scratch, used once,
and uncomputed before changing the low bit. -/
public def gates : ℕ → ℕ → ℕ → ℕ → List (Flip ℕ)
  | 0, _, _, _ => []
  | n+1, c, lo, p => [.ccx c lo p] ++ gates n p (lo+1) (p+1) ++ [.ccx c lo p, .cnot c lo]

public theorem gate_count (n c lo p : ℕ) : (gates n c lo p).length = 3*n := by
  induction n generalizing c lo p with
  | zero => rfl
  | succ n ih => simp [gates, ih]; omega

/-- Little-endian unsigned register contents. -/
@[expose] public def read : ℕ → ℕ → (ℕ → Bool) → ℕ
  | 0, _, _ => 0
  | n+1, lo, V => (V lo).toNat + 2 * read n (lo+1) V

private theorem read_congr (n lo : ℕ) {V W : ℕ → Bool}
    (eq : ∀ j, lo ≤ j → j < lo+n → W j = V j) : read n lo W = read n lo V := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih => rw [read, read, eq _ le_rfl (by omega), ih _ (fun j h k => eq _ (by omega) (by omega))]

private theorem read_lt (n lo : ℕ) (V : ℕ → Bool) : read n lo V < 2^n := by
  induction n generalizing lo with
  | zero => simp [read]
  | succ n ih =>
    rw [read, pow_succ]
    have := ih (lo+1)
    cases V lo <;> simp <;> omega

private def Outside (n lo i : ℕ) := i < lo ∨ lo+n ≤ i

private theorem execute (n c lo p : ℕ) (V : ℕ → Bool)
    (room : lo+n ≤ p) (ctrl : Outside n lo c) (cp : c < p)
    (zero : ∀ i, p ≤ i → i < p+n → V i = false) :
    let W := (gates n c lo p).foldl Flip.run V
    (∀ i, Outside n lo i → W i = V i) ∧
      read n lo W ≡ read n lo V + (V c).toNat [MOD 2^n] := by
  induction n generalizing c lo p V with
  | zero => exact ⟨fun _ _ => rfl, by simp [read, Nat.ModEq, Nat.mod_one]⟩
  | succ n ih =>
    have cl : c ≠ lo := by unfold Outside at ctrl; omega
    have lp : lo < p := by omega
    let carry := V c && V lo
    let A := Flip.xorAt p carry V
    let B := (gates n p (lo+1) (p+1)).foldl Flip.run A
    have ap : A p = carry := by simp [A, Flip.xorAt, zero p le_rfl (by omega)]
    have aother (i : ℕ) (ne : i ≠ p) : A i = V i := Flip.xorAt_of_ne ne ..
    obtain ⟨frame, hi⟩ := ih p (lo+1) (p+1) A (by omega) (Or.inr (by omega)) (by omega)
      (fun j hj hk => (aother _ (by omega)).trans (zero _ (by omega) (by omega)))
    have bc : B c = V c := (frame c (by unfold Outside at *; omega)).trans (aother _ cp.ne)
    have bl : B lo = V lo := (frame lo (Or.inl (by omega))).trans (aother _ lp.ne)
    have bp : B p = carry := (frame p (Or.inr (by omega))).trans ap
    let C := Flip.xorAt p carry B
    let D := Flip.xorAt lo (V c) C
    have clean : C p = V p := by simp [C, Flip.xorAt, bp, zero p le_rfl (by omega)]
    have outside (i : ℕ) (out : Outside (n+1) lo i) : D i = V i := by
      have ne : i ≠ lo := by unfold Outside at *; omega
      rw [show D i = C i from Flip.xorAt_of_ne ne ..]
      by_cases hp : i = p
      · exact hp ▸ clean
      · exact (Flip.xorAt_of_ne hp ..).trans ((frame i (by unfold Outside at *; omega)).trans (aother _ hp))
    have dlo : D lo = (V lo ^^ V c) := by simp [D, C, Flip.xorAt, lp.ne, bl]
    have high : read n (lo+1) D = read n (lo+1) B := read_congr _ _ fun i il ir =>
      (Flip.xorAt_of_ne (by omega : i ≠ lo) ..).trans (Flip.xorAt_of_ne (by omega : i ≠ p) ..)
    have ain : read n (lo+1) A = read n (lo+1) V := read_congr _ _ fun i _ ir => aother _ (by omega)
    change read n (lo+1) B ≡ _ [MOD _] at hi
    rw [ain, ap] at hi
    have rep : (gates (n+1) c lo p).foldl Flip.run V = D := by
      simp only [gates, List.foldl_append, List.foldl]
      change Flip.xorAt lo ((Flip.xorAt p (B c && B lo) B) c) (Flip.xorAt p (B c && B lo) B) = D
      rw [bc, bl, Flip.xorAt_of_ne cp.ne, bc]
    rw [rep]
    refine ⟨outside, ?_⟩
    rw [read, read, dlo, high, pow_succ']
    have h := (hi.mul_left' 2).add_left (V lo ^^ V c).toNat
    convert h using 1
    dsimp [carry]
    cases V c <;> cases V lo <;> simp <;> omega

/-- The target changes by one modulo its width exactly when the control is
set. All other wires, including the carry chain, retain their input values. -/
public theorem run (n c lo p : ℕ) (V : ℕ → Bool) (room : lo+n ≤ p)
    (ctrl : c < lo ∨ lo+n ≤ c) (cp : c < p)
    (zero : ∀ i, p ≤ i → i < p+n → V i = false) :
    let W := (gates n c lo p).foldl Flip.run V
    (∀ i, i < lo ∨ lo+n ≤ i → W i = V i) ∧
      read n lo W = (read n lo V + (V c).toNat) % 2^n := by
  obtain ⟨frame, eq⟩ := execute n c lo p V room ctrl cp zero
  exact ⟨frame, (Nat.mod_eq_of_lt (read_lt ..)).symm.trans eq⟩

private theorem fits (n c lo p : ℕ) (room : lo+n ≤ p) (ctrl : Outside n lo c) (cp : c < p) :
    ∀ f ∈ gates n c lo p, Gates.Fits 0 (p+n) f.raw := by
  induction n generalizing c lo p with
  | zero => simp [gates]
  | succ n ih =>
    have cl : c ≠ lo := by unfold Outside at ctrl; omega
    have lp : lo < p := by omega
    have carry : Gates.Fits 0 (p+(n+1)) (Flip.ccx c lo p).raw := by
      simp [Gates.Fits, Flip.raw, Gate.numQubits, cl, cp.ne, lp.ne]; omega
    have flip : Gates.Fits 0 (p+(n+1)) (Flip.cnot c lo).raw := by
      simp [Gates.Fits, Flip.raw, Gate.numQubits, cl]; omega
    intro f hf
    simp only [gates, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (rfl | h) | rfl | rfl
    · exact carry
    · apply (ih p (lo+1) (p+1) (by omega) (Or.inr (by omega)) (by omega) f h).mono le_rfl (by omega)
    · exact carry
    · exact flip

private theorem read_split (k n lo : ℕ) (V : ℕ → Bool) :
    read (k+n) lo V = read k lo V + 2^k * read n (lo+k) V := by
  induction k generalizing lo with
  | zero => simp [read]
  | succ k ih =>
    rw [Nat.succ_add, read, read, ih, pow_succ]
    rw [show lo+1+k = lo+(k+1) by omega]
    ring

/-- The control occupies wire zero. An m = k+n bit data register starts at
wire one. The n high bits use n clean scratch wires to add 2^k modulo 2^m. -/
public def circuit (k n : ℕ) : QCirc :=
  let p := 1+k+n
  ReversibleGates.circuit (p+n) (gates n 0 (1+k) p)
    (fits _ _ _ _ le_rfl (Or.inl (by omega)) (by omega))

public theorem circuit_bounds (k n : ℕ) :
    (circuit k n).width = 1+k+n+n ∧ (circuit k n).gates.length = 3*n := by
  simp [circuit, ReversibleGates.circuit, gate_count]

/-- The full circuit operator acts without a relative phase and restores the
carry wires. Its basis action is modular translation on the data register. -/
public theorem basis (k n : ℕ) (V : ℕ → Bool) (zero : ZeroFrom (1+k+n) V) :
    let C := circuit k n
    ∃ W : ℕ → Bool, W 0 = V 0 ∧ ZeroFrom (1+k+n) W ∧
      read (k+n) 1 W = (read (k+n) 1 V + 2^k*(V 0).toNat) % 2^(k+n) ∧
      QCirc.operator C.gates *ᵥ Pi.single (Controlled.word C.width V) 1 =
        Pi.single (Controlled.word C.width W) 1 := by
  let p := 1+k+n
  let fs := gates n 0 (1+k) p
  let W := fs.foldl Flip.run V
  have fit := fits n 0 (1+k) p le_rfl (Or.inl (by omega)) (by dsimp [p]; omega)
  obtain ⟨frame, inc⟩ := execute n 0 (1+k) p V le_rfl (Or.inl (by omega)) (by dsimp [p]; omega)
    (fun i hi _ => zero i hi)
  have wz : ZeroFrom p W := fun i hi => (frame i (Or.inr hi)).trans (zero i hi)
  have eq : read k 1 W = read k 1 V := read_congr _ _ fun i _ hi => frame i (Or.inl hi)
  refine ⟨W, frame _ (Or.inl (by omega)), wz, ?_, ?_⟩
  · apply (Nat.mod_eq_of_lt (read_lt ..)).symm.trans
    change read (k+n) 1 W ≡ _ [MOD _]
    rw [read_split, read_split k n 1 V, eq, pow_add]
    convert (inc.mul_left' (2^k)).add_left (read k 1 V) using 1
    ring
  · exact ReversibleGates.basis (p+n) fs fit V (zero.mono (by dsimp [p]; omega)) (wz.mono (by omega))

private theorem read_bit (n lo : ℕ) (V : ℕ → Bool) (j : ℕ) (hj : j < n) :
    (read n lo V).testBit j = V (lo+j) := by
  induction n generalizing j lo with
  | zero => omega
  | succ n ih =>
    rw [read]
    cases j with
    | zero => cases V lo <;> simp [Nat.add_mod]
    | succ j =>
      rw [Nat.testBit_succ]
      have half : ((V lo).toNat + 2*read n (lo+1) V)/2 = read n (lo+1) V := by
        cases V lo <;> simp; omega
      rw [half, ih (lo+1) j (by omega), show lo+1+j=lo+(j+1) by omega]

/-- Physical wire assignment for a clean control and exponent register. -/
@[expose] public def wires (b : Bool) (x : ℕ) : ℕ → Bool
  | 0 => b
  | i+1 => x.testBit i

private theorem wires_zero {m x : ℕ} (hx : x < 2^m) (b : Bool) :
    ZeroFrom (1+m) (wires b x) := by
  intro j hj
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem wires_read (m : ℕ) (b : Bool) (x : ℕ) (hx : x < 2^m) :
    read m 1 (wires b x) = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < m
  · rw [read_bit m 1 _ j hj, Nat.one_add, wires]
  · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : m ≤ j)
    rw [Nat.testBit_lt_two_pow ((read_lt ..).trans_le hpow), Nat.testBit_lt_two_pow (hx.trans_le hpow)]

/-- On a clean basis vector, the native circuit permutes the register value
as a cyclic group addition conditioned on the low control bit. -/
public theorem translate (k n : ℕ) (b : Bool) (x : ZMod (2^(k+n))) :
    let C := circuit k n
    let y := x + (if b then (2^k : ZMod (2^(k+n))) else 0)
    QCirc.operator C.gates *ᵥ Pi.single (Controlled.word C.width (wires b x.val)) 1 =
      Pi.single (Controlled.word C.width (wires b y.val)) 1 := by
  let m := k+n
  let y := x + (if b then (2^k : ZMod (2^m)) else 0)
  have z := wires_zero (ZMod.val_lt x) b
  obtain ⟨W, c, above, data, op⟩ := basis k n _ (by simpa only [Nat.add_assoc] using z)
  have hr : read m 1 W = y.val := by
    rw [wires_read m b x.val (ZMod.val_lt x)] at data
    cases b <;> simp [y, wires] at data ⊢
    · simpa [Nat.mod_eq_of_lt (ZMod.val_lt x)] using data
    · rw [data, ZMod.val_add, ← Nat.cast_ofNat (R := ZMod (2^m)), ← Nat.cast_pow, ZMod.val_natCast,
        Nat.add_mod_mod]
  have eq : W = wires b y.val := by
    funext i
    cases i with
    | zero => exact c
    | succ j =>
      change W (j+1) = y.val.testBit j
      by_cases hj : j < m
      · rw [← hr, read_bit m 1 W j hj, Nat.one_add]
      · rw [above _ (by dsimp [m] at hj; omega), Nat.testBit_lt_two_pow ((ZMod.val_lt y).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [eq] at op
  exact op

end Crypto.Complexity.Factoring.ControlledTranslation
