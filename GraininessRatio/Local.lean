import GraininessRatio.Identity
import Mathlib

namespace GraininessRatio

variable {T : Set ℝ} {σ ρ : T → T} {t : T}

/-- Immediate neighbors, specified by the extremal property of a discrete jump. -/
structure JumpGeometry (σ ρ : T → T) : Prop where
  forward : ∀ x, (∃ y : T, x < y) → IsLeast (Set.Ioi x) (σ x)
  backward : ∀ x, (∃ y : T, y < x) → IsGreatest (Set.Iio x) (ρ x)

structure Interior (σ ρ : T → T) (t : T) : Prop where
  prev_next : ρ (σ t) = t
  next_prev : σ (ρ t) = t
  mu_pos : 0 < mu σ t
  nu_pos : 0 < nu ρ t

theorem JumpGeometry.interior (g : JumpGeometry σ ρ)
    (left : ∃ y : T, y < t) (right : ∃ y : T, t < y) : Interior σ ρ t := by
  obtain ⟨hs, hsmin⟩ := g.forward t right
  obtain ⟨hr, hrmax⟩ := g.backward t left
  obtain ⟨ha, hamax⟩ := g.backward (σ t) ⟨t, hs⟩
  obtain ⟨hb, hbmin⟩ := g.forward (ρ t) ⟨t, hr⟩
  refine ⟨le_antisymm ?_ (hamax hs), le_antisymm (hbmin hr) ?_, sub_pos.mpr hs, sub_pos.mpr hr⟩
  · exact le_of_not_gt fun h => (not_le_of_gt ha) (hsmin h)
  · exact le_of_not_gt fun h => (not_le_of_gt hb) (hrmax h)

theorem Interior.shift_spacings (h : Interior σ ρ t) :
    nu ρ (σ t) = mu σ t ∧ mu σ (ρ t) = nu ρ t := by
  simp [mu, nu, h.prev_next, h.next_prev]

noncomputable def centered (σ ρ : T → T) (f : T → ℝ) (t : T) :=
  delta σ f t - nabla ρ f t

/-- Successive derivatives in the manuscript's left-to-right convention. -/
noncomputable def commutator (σ ρ : T → T) (f : T → ℝ) (t : T) :=
  nabla ρ (delta σ f) t - delta σ (nabla ρ f) t

variable (f : T → ℝ)

theorem Interior.mixed_forms (h : Interior σ ρ t) :
    nabla ρ (delta σ f) t = centered σ ρ f t / nu ρ t ∧
    delta σ (nabla ρ f) t = centered σ ρ f t / mu σ t := by
  simp [centered, nabla, delta, nu, mu, h.prev_next, h.next_prev]

theorem Interior.centered_factored (h : Interior σ ρ t) :
    centered σ ρ f t = mu σ t * delta σ (nabla ρ f) t ∧
    centered σ ρ f t = nu ρ t * nabla ρ (delta σ f) t := by
  rw [(h.mixed_forms f).1, (h.mixed_forms f).2]
  constructor <;> field_simp [h.mu_pos.ne', h.nu_pos.ne']

theorem Interior.stencil (h : Interior σ ρ t) :
    centered σ ρ f t =
      (nu ρ t * f (σ t) - (mu σ t + nu ρ t) * f t + mu σ t * f (ρ t)) /
        (mu σ t * nu ρ t) := by
  unfold centered delta nabla
  field_simp [h.mu_pos.ne', h.nu_pos.ne'] <;> ring

theorem Interior.comm_centered (h : Interior σ ρ t) :
    commutator σ ρ f t = (1 / nu ρ t - 1 / mu σ t) * centered σ ρ f t := by
  rw [commutator, (h.mixed_forms f).1, (h.mixed_forms f).2]
  ring

theorem Interior.comm_forward (h : Interior σ ρ t) :
    commutator σ ρ f t = (phi σ ρ t - 1) * delta σ (nabla ρ f) t := by
  rw [commutator, graininessRatio_identity σ ρ f t h.prev_next h.next_prev h.mu_pos h.nu_pos]
  ring

theorem Interior.comm_backward (h : Interior σ ρ t) :
    commutator σ ρ f t = (1 - 1 / phi σ ρ t) * nabla ρ (delta σ f) t := by
  rw [h.comm_forward f, graininessRatio_identity σ ρ f t h.prev_next h.next_prev h.mu_pos h.nu_pos]
  have hp : phi σ ρ t ≠ 0 := div_ne_zero h.mu_pos.ne' h.nu_pos.ne'
  field_simp [hp] <;> ring

theorem Interior.comm_zero_iff (h : Interior σ ρ t) (hf : delta σ (nabla ρ f) t ≠ 0) :
    commutator σ ρ f t = 0 ↔ phi σ ρ t = 1 := by
  simp [h.comm_forward f, hf, sub_eq_zero]

theorem Interior.magnitude (h : Interior σ ρ t) :
    |commutator σ ρ f t| = |phi σ ρ t - 1| * |delta σ (nabla ρ f) t| := by
  rw [h.comm_forward f, abs_mul]

theorem Interior.spectral (h : Interior σ ρ t) (e : ℝ) :
    (nabla ρ (delta σ f) t + e * f t = 0 ↔
      delta σ (nabla ρ f) t + (e / phi σ ρ t) * f t = 0) ∧
    (delta σ (nabla ρ f) t + e * f t = 0 ↔
      nabla ρ (delta σ f) t + (e * phi σ ρ t) * f t = 0) := by
  have hp : phi σ ρ t ≠ 0 := div_ne_zero h.mu_pos.ne' h.nu_pos.ne'
  rw [graininessRatio_identity σ ρ f t h.prev_next h.next_prev h.mu_pos h.nu_pos]
  constructor <;> constructor <;> intro he
  · field_simp [hp] <;> linarith
  · field_simp [hp] at he <;> linarith
  · linear_combination phi σ ρ t * he
  · apply (mul_eq_zero.mp (_ : phi σ ρ t * (delta σ (nabla ρ f) t + e * f t) = 0)).resolve_left hp
    linear_combination he

end GraininessRatio
