import Mathlib

namespace GraininessRatio.EnergyExample

/-- Forward mesh on the integer-indexed lattice with t₀ = 0, t₁ = 1/4,
t₂ = 17/64 and unit steps extending to infinity in both directions. -/
def mesh (k : ℤ) : ℝ := if k = 0 then 1/4 else if k = 1 then 1/64 else 1
def spike (k : ℤ) : ℝ := if k = 0 then 2 else 0
noncomputable def forward (f : ℤ → ℝ) (k : ℤ) := (f (k+1)-f k)/mesh k
noncomputable def backward (f : ℤ → ℝ) (k : ℤ) := (f k-f (k-1))/mesh (k-1)
noncomputable def bracket (f : ℤ → ℝ) (k : ℤ) :=
  backward (forward f) k - forward (backward f) k
noncomputable def normSq (f : ℤ → ℝ) := ∑' k, mesh k * (f k)^2
noncomputable def pairing := ∑' k, mesh k * spike k * bracket spike k

private theorem stencil_sum (f : ℤ → ℝ) (hf : ∀ k, k ≠ -1 → k ≠ 0 → k ≠ 1 → f k = 0) :
    ∑' k, f k = f (-1) + f 0 + f 1 := by
  rw [tsum_eq_sum (s := ({-1, 0, 1} : Finset ℤ))]
  · simp <;> ring
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hf k hk.1 hk.2.1 hk.2.2

theorem energies :
    normSq spike = 1 ∧ normSq (forward spike) = 20 ∧
    normSq (backward spike) = 2 ∧ pairing = 15 := by
  unfold normSq pairing
  have fzero (k : ℤ) (ha : k ≠ -1) (hb : k ≠ 0) :
      forward spike k = 0 := by
    simp [forward, spike, hb, show k+1 ≠ 0 by omega]
  have bzero (k : ℤ) (hb : k ≠ 0) (hc : k ≠ 1) :
      backward spike k = 0 := by
    simp [backward, spike, hb, show k-1 ≠ 0 by omega]
  repeat' constructor
  all_goals rw [stencil_sum]
  all_goals first
    | norm_num [mesh, spike, forward, backward, bracket]
    | intro k ha hb hc; simp [fzero k ha hb, bzero k hb hc, spike, hb]

theorem uncertainty_fails :
    Real.sqrt (normSq (forward spike)) * Real.sqrt (normSq (backward spike)) <
      |pairing| / 2 := by
  rw [energies.2.1, energies.2.2.1, energies.2.2.2, ← Real.sqrt_mul (by norm_num)]
  norm_num
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 40)]

end GraininessRatio.EnergyExample
