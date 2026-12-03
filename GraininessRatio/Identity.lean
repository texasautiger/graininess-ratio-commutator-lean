import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace GraininessRatio

variable {T : Set ℝ}

/-- Forward spacing from a point of the time scale to its successor. -/
noncomputable def mu (σ : T → T) (t : T) : ℝ := (σ t : ℝ) - (t : ℝ)

/-- Backward spacing from the predecessor to the point. -/
noncomputable def nu (ρ : T → T) (t : T) : ℝ := (t : ℝ) - (ρ t : ℝ)

noncomputable def phi (σ ρ : T → T) (t : T) : ℝ := mu σ t / nu ρ t

noncomputable def delta (σ : T → T) (f : T → ℝ) (t : T) : ℝ :=
  (f (σ t) - f t) / mu σ t

noncomputable def nabla (ρ : T → T) (f : T → ℝ) (t : T) : ℝ :=
  (f t - f (ρ t)) / nu ρ t

/-- The paper's Key Identity at an isolated interior point.
The two jump identities are needed only at the point of evaluation. -/
theorem graininessRatio_identity (σ ρ : T → T) (f : T → ℝ) (t : T)
    (hprev : ρ (σ t) = t) (hnext : σ (ρ t) = t)
    (hmu : 0 < mu σ t) (hnu : 0 < nu ρ t) :
    nabla ρ (delta σ f) t = phi σ ρ t * delta σ (nabla ρ f) t := by
  have hback : delta σ f (ρ t) = nabla ρ f t := by
    simp only [delta, nabla, mu, nu, hnext]
  have hfwd : nabla ρ f (σ t) = delta σ f t := by
    simp only [delta, nabla, mu, nu, hprev]
  change (delta σ f t - delta σ f (ρ t)) / nu ρ t =
    (mu σ t / nu ρ t) * ((nabla ρ f (σ t) - nabla ρ f t) / mu σ t)
  rw [hback, hfwd]
  field_simp [ne_of_gt hmu, ne_of_gt hnu] <;> ring

end GraininessRatio
