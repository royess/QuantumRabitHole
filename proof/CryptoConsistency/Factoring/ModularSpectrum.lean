module

public import CryptoConsistency.Factoring.IdealTrial
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic

/-! # Fourier sampling with the actual modular power work register -/

namespace Crypto.Complexity.Factoring.ModularSpectrum
open Finset OrderSpectrum IdealTrial

@[expose] public noncomputable def order (N a : ℕ) (cop : a.Coprime N) := orderOf (ZMod.unitOfCoprime a cop)

private theorem same_label {N a : ℕ} (cop : a.Coprime N) (i j : ℕ) :
    a^i % N = a^j % N ↔ i % order N a cop = j % order N a cop := by
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_pow, ← ZMod.coe_unitOfCoprime a cop,
    ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj, pow_inj_mod, order]

/-- Sum the Fourier amplitudes of all exponents giving the observed work
value y. The second register stores the ordinary remainder a^j mod N. -/
@[expose] public noncomputable def amplitude (Q c N a y : ℕ) : ℂ :=
  ∑ j ∈ range Q, if a^j % N = y then kernel Q c j else 0

@[expose] public noncomputable def marginal (Q c N a : ℕ) : ℝ :=
  (∑ y ∈ range N, ‖amplitude Q c N a y‖^2) / (Q:ℝ)^2

public theorem marginal_eq {N a : ℕ} (pos : 0 < N) (cop : a.Coprime N) (Q c : ℕ) :
    marginal Q c N a = binWeight Q c (order N a cop) := by
  let r := order N a cop
  let f := fun j => a^j % N
  let : NeZero N := ⟨pos.ne'⟩
  have hr : 0 < r := orderOf_pos _
  have inj : Set.InjOn f (range r : Finset ℕ) := by
    intro i hi j hj eq
    simpa only [← show r = order N a cop from rfl, Nat.mod_eq_of_lt (mem_range.mp hi), Nat.mod_eq_of_lt (mem_range.mp hj)] using
      (same_label cop i j).mp eq
  have subset : (range r).image f ⊆ range N := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Nat.mod_lt _ pos)
  have eq (u : ℕ) (hu : u ∈ range r) : amplitude Q c N a (f u) = bucket Q c r u := by
    apply sum_congr rfl
    intro j _
    simp only [f, same_label cop, show order N a cop = r from rfl, Nat.mod_eq_of_lt (mem_range.mp hu)]
  unfold marginal binWeight
  congr 1
  calc
    _ = ∑ y ∈ (range r).image f, ‖amplitude Q c N a y‖^2 := by
      symm
      apply sum_subset subset
      intro y _ hy
      have absent (j : ℕ) : a^j % N ≠ y := by
        intro same
        exact hy (mem_image.mpr ⟨j%r, mem_range.mpr (Nat.mod_lt _ hr),
          ((same_label cop _ j).mpr (Nat.mod_mod j r)).trans same⟩)
      simp [amplitude, absent]
    _ = ∑ u ∈ range r, ‖amplitude Q c N a (f u)‖^2 := sum_image inj
    _ = _ := sum_congr rfl fun u hu => by rw [eq u hu]

/-- Ideal single-trial probability of returning a proper factor for a base of
even order whose half-order power differs from minus one modulo N. -/
public theorem factor_probability {N a Q k : ℕ} (hN : 1 < N) (cop : a.Coprime N)
    (evenOrder : order N a cop = 2*k) (minus : a^k % N + 1 ≠ N)
    (wide : (2*k)^2 < Q) :
    (2/Real.pi)^2 / ((2*k).log2+1 : ℕ) ≤
      ∑ c ∈ (range Q).filter (fun c => (ClassicalTrial.recover N a c Q).isSome),
        marginal Q c N a := by
  let : NeZero N := ⟨by omega⟩
  have pos : 0 < order N a cop := orderOf_pos _
  have hk : 0 < k := by omega
  have period : a^(2*k) ≡ 1 [MOD N] := by
    have h := (same_label cop (2*k) 0).mpr (by simp [evenOrder])
    simpa [Nat.ModEq] using h
  have plus : a^k % N ≠ 1 := by
    intro bad
    have h := (same_label cop k 0).mp (by simpa [Nat.mod_eq_of_lt hN] using bad)
    rw [evenOrder, Nat.mod_eq_of_lt (by omega : k < 2*k), Nat.zero_mod] at h
    omega
  have lower := success_lower hN hk period plus minus wide
  simpa only [marginal_eq (by omega : 0 < N) cop, evenOrder, success] using lower

end Crypto.Complexity.Factoring.ModularSpectrum
