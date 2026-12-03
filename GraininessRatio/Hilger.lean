import GraininessRatio.Geometry

open Filter Set
open scoped Topology

namespace GraininessRatio

variable {T : Set ℝ}

/-- The neighborhood definition with either choice of jump. -/
def HasJumpDerivAt (j : T → T) (f : T → ℝ) (L : ℝ) (t : T) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝 t,
    |f (j t) - f s - L * ((j t : ℝ) - (s : ℝ))| ≤ ε * |(j t : ℝ) - (s : ℝ)|

theorem JumpGeometry.isolated {σ ρ : T → T} (g : JumpGeometry σ ρ) {t : T}
    (left : ∃ y : T, y < t) (right : ∃ y : T, t < y) : ({t} : Set T) ∈ 𝓝 t := by
  obtain ⟨hs, hmin⟩ := g.forward t right
  obtain ⟨hr, hmax⟩ := g.backward t left
  apply Filter.mem_of_superset (Ioo_mem_nhds hr hs)
  intro s h
  rcases lt_trichotomy s t with hst | he | hts
  · exact False.elim ((not_le_of_gt h.1) (hmax hst))
  · exact he
  · exact False.elim ((not_le_of_gt h.2) (hmin hts))

theorem hasJumpDerivAt_iff (j : T → T) (f : T → ℝ) (L : ℝ) (t : T)
    (hi : ({t} : Set T) ∈ 𝓝 t) (hj : (j t : ℝ) - (t : ℝ) ≠ 0) :
    HasJumpDerivAt j f L t ↔ L = (f (j t)-f t)/((j t : ℝ)-(t : ℝ)) := by
  let d := (j t : ℝ) - (t : ℝ)
  let r := f (j t) - f t - L*d
  have hd : 0 < |d| := abs_pos.mpr hj
  constructor
  · intro h
    have hz : r = 0 := by
      by_contra hn
      have hp : 0 < |r|/(2*|d|) := div_pos (abs_pos.mpr hn) (by positivity)
      have he := mem_of_mem_nhds (h _ hp)
      change |r| ≤ |r|/(2*|d|)*|d| at he
      have heq : |r|/(2*|d|)*|d| = |r|/2 := by field_simp [hd.ne']
      rw [heq] at he
      linarith [abs_pos.mpr hn]
    apply (eq_div_iff hj).mpr
    change L*d = f (j t)-f t
    dsimp [r] at hz
    linarith
  · rintro rfl ε hε
    filter_upwards [hi] with s hs
    rw [Set.mem_singleton_iff.mp hs, div_mul_cancel₀ _ hj, sub_self, abs_zero]
    exact mul_nonneg hε.le (abs_nonneg _)

theorem hilger_differences (σ ρ : T → T) (f : T → ℝ) (t : T) (g : JumpGeometry σ ρ)
    (left : ∃ y : T, y < t) (right : ∃ y : T, t < y) (L : ℝ) :
    (HasJumpDerivAt σ f L t ↔ L = delta σ f t) ∧
    (HasJumpDerivAt ρ f L t ↔ L = nabla ρ f t) := by
  have hi := g.isolated left right
  have h := g.interior left right
  refine ⟨hasJumpDerivAt_iff σ f L t hi h.mu_pos.ne', ?_⟩
  have hr : (ρ t : ℝ) - (t : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_lt (g.backward t left).1)
  rw [hasJumpDerivAt_iff ρ f L t hi hr, nabla, nu]
  rw [← neg_div_neg_eq, neg_sub, neg_sub]

end GraininessRatio
