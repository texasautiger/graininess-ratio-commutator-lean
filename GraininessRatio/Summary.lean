import GraininessRatio.Atomic
import GraininessRatio.Operators
import GraininessRatio.Lattices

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

/-- On an integer-indexed orbit, variation gives explicit forward and backward
multiplier commutators that are nonzero on the constant function. -/
theorem nonconstant_multiplier (σ ρ : T → T) (x : ℤ → T) (p : T → ℝ)
    (hs : ∀ k, σ (x k) = x (k+1)) (hr : ∀ k, ρ (x (k+1)) = x k)
    (h : ∀ k, Interior σ ρ (x k)) (hp : ∃ i j, p (x i) ≠ p (x j)) :
    ∃ k, (delta σ (fun z => p z * 1) (x k) - p (x k)*delta σ (fun _ => 1) (x k) ≠ 0) ∧
      (nabla ρ (fun z => p z * 1) (x (k+1)) -
        p (x (k+1))*nabla ρ (fun _ => 1) (x (k+1)) ≠ 0) := by
  obtain ⟨k,hk⟩ := exists_unequal_edge (fun k => p (x k)) hp
  refine ⟨k, forward_multiplier_witness σ p (x k) (h k).mu_pos.ne' (by simpa [hs] using hk), ?_⟩
  rw [nabla_multiplier ρ p (fun _ => 1), mul_one]
  unfold nabla
  rw [hr]
  exact div_ne_zero (sub_ne_zero.mpr hk) (h (k+1)).nu_pos.ne'

end GraininessRatio
