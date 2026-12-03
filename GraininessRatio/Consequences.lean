import GraininessRatio.Local

namespace GraininessRatio

variable {T : Set ℝ} {σ ρ : T → T} {t : T}

theorem Interior.comm_derivative_forms (h : Interior σ ρ t) (f : T → ℝ) :
    commutator σ ρ f t = ((phi σ ρ t - 1)/mu σ t) * centered σ ρ f t ∧
    commutator σ ρ f t = ((1-1/phi σ ρ t)/nu ρ t) * centered σ ρ f t := by
  constructor
  · rw [h.comm_forward f, (h.mixed_forms f).2]; ring
  · rw [h.comm_backward f, (h.mixed_forms f).1]; ring

theorem Interior.all_commute_iff (h : Interior σ ρ t) :
    (∀ f : T → ℝ, commutator σ ρ f t = 0) ↔ mu σ t = nu ρ t := by
  have hphi : phi σ ρ t = 1 ↔ mu σ t = nu ρ t := by
    simp [phi, div_eq_iff h.nu_pos.ne']
  constructor
  · intro hall
    let q (x : T) := (x : ℝ)^2
    have hc : centered σ ρ q t = mu σ t + nu ρ t := by
      have hm := h.mu_pos.ne'
      have hn := h.nu_pos.ne'
      unfold mu at hm
      unfold nu at hn
      simp only [centered, delta, nabla, mu, nu, q]
      field_simp [hm, hn] <;> ring
    apply hphi.mp
    apply (h.comm_zero_iff q ?_).mp (hall q)
    rw [(h.mixed_forms q).2, hc]
    exact div_ne_zero (add_pos h.mu_pos h.nu_pos).ne' h.mu_pos.ne'
  · intro he f
    simp [h.comm_forward f, hphi.mpr he]

theorem Interior.comm_stencil (h : Interior σ ρ t) (f : T → ℝ) :
    commutator σ ρ f t = ((phi σ ρ t - 1)/mu σ t) *
      ((nu ρ t * f (σ t) - (mu σ t + nu ρ t) * f t + mu σ t * f (ρ t)) /
        (mu σ t * nu ρ t)) := by
  rw [(h.comm_derivative_forms f).1, h.stencil f]

theorem log_variation (p : T → ℝ) (hs : 0 < p (σ t)) (ht : 0 < p t) :
    delta σ (fun x => Real.log (p x)) t = Real.log (p (σ t)/p t)/mu σ t := by
  rw [Real.log_div hs.ne' ht.ne']; rfl

theorem inv_variation (p : T → ℝ) (hs : p (σ t) ≠ 0) (ht : p t ≠ 0) :
    delta σ (fun x => (p x)⁻¹) t =
      -(p (σ t)-p t)/(mu σ t * p (σ t) * p t) := by
  unfold delta
  by_cases hm : mu σ t = 0
  · simp [hm]
  · field_simp [hs, ht, hm] <;> ring

theorem log_reversal (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    Real.log (v/u) = -Real.log (u/v) := by
  rw [Real.log_div hv.ne' hu.ne', Real.log_div hu.ne' hv.ne']; ring

theorem step_comparison (u v : ℝ) (hv : 0 < v) :
    (1 < u/v ↔ v < u) ∧ (u/v < 1 ↔ u < v) ∧ (u/v = 1 ↔ u = v) := by
  simp [lt_div_iff₀ hv, div_lt_iff₀ hv, div_eq_iff hv.ne']

end GraininessRatio
