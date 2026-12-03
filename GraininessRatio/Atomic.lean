import GraininessRatio.Measures
import GraininessRatio.Local

open MeasureTheory
open scoped ENNReal NNReal

namespace GraininessRatio

variable {T : Set ℝ} [Countable T]

/-- The counting measure weighted by positive forward/backward mesh lengths. -/
noncomputable def meshMeasure (w : T → ℝ) : Measure T :=
  weighted Measure.count (fun t => (w t).toNNReal)

theorem mesh_atom (w : T → ℝ) (t : T) : meshMeasure w {t} = ENNReal.ofReal (w t) := by
  rw [meshMeasure, weighted, withDensity_apply _ (measurableSet_singleton t),
    lintegral_singleton' (measurable_of_countable _)]; simp [ENNReal.ofReal]

theorem mesh_rnDeriv (σ ρ : T → T) (h : ∀ t, Interior σ ρ t) (t : T) :
    ((meshMeasure (mu σ)).rnDeriv (meshMeasure (nu ρ)) t).toReal = phi σ ρ t := by
  let u := fun t : T => (mu σ t).toNNReal
  let v := fun t : T => (nu ρ t).toNNReal
  have hu : Measurable u := measurable_of_countable _
  have hv : Measurable v := measurable_of_countable _
  have hvp (t : T) : v t ≠ 0 := (Real.toNNReal_pos.mpr (h t).nu_pos).ne'
  letI : SigmaFinite (weighted Measure.count v) :=
    SigmaFinite.withDensity_of_ne_top (Filter.Eventually.of_forall fun _ => ENNReal.coe_ne_top)
  have he := ratio_rnDeriv Measure.count u v hu hv hvp
  have ha := (ae_iff_of_countable.mp he) t (show meshMeasure (nu ρ) {t} ≠ 0 by
    rw [mesh_atom]; exact (ENNReal.ofReal_pos.mpr (h t).nu_pos).ne')
  change ((weighted Measure.count u).rnDeriv (weighted Measure.count v) t).toReal = _
  rw [ha]
  simp [u, v, phi, Real.coe_toNNReal _ (h t).mu_pos.le, Real.coe_toNNReal _ (h t).nu_pos.le]

/-- Boundary correction after replacing the weights on the same atoms. -/
theorem interval_correction (F : ℤ → ℝ) (a b : ℤ) (hab : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, F i) + F b = (∑ i ∈ Finset.Ioc a b, F i) + F a := by
  rw [Finset.sum_Ico_add_eq_sum_Icc hab, Finset.sum_Ioc_add_eq_sum_Icc hab]

end GraininessRatio
