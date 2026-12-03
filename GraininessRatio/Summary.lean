import GraininessRatio.Atomic
import GraininessRatio.Operators

namespace GraininessRatio

variable {T : Set ℝ} [Countable T]

/-- The four parts of the structural summary on the common positive-mass domain. -/
theorem structural_summary (σ ρ : T → T) (h : ∀ x, Interior σ ρ x) (f : T → ℝ) (t : T) :
    nabla ρ (delta σ f) t = phi σ ρ t * delta σ (nabla ρ f) t ∧
    commutator σ ρ f t = (1/nu ρ t-1/mu σ t) * centered σ ρ f t ∧
    commutator σ ρ f t = (phi σ ρ t-1) * delta σ (nabla ρ f) t ∧
    ((meshMeasure (mu σ)).rnDeriv (meshMeasure (nu ρ)) t).toReal = phi σ ρ t ∧
    delta σ (fun x => phi σ ρ x * f x) t - phi σ ρ t * delta σ f t =
      delta σ (phi σ ρ) t * f (σ t) :=
  ⟨graininessRatio_identity σ ρ f t (h t).prev_next (h t).next_prev (h t).mu_pos (h t).nu_pos,
    (h t).comm_centered f, (h t).comm_forward f, mesh_rnDeriv σ ρ h t, delta_multiplier σ _ f t⟩

end GraininessRatio
