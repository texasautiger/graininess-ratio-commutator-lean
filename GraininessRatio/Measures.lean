import Mathlib

open MeasureTheory
open scoped ENNReal NNReal

namespace GraininessRatio

section Weights
variable {α : Type*} [MeasurableSpace α] (base : Measure α)

/-- Taking the base measure to be counting measure gives the atomic time-scale measure. -/
noncomputable def weighted (w : α → ℝ≥0) := base.withDensity (fun x => (w x : ℝ≥0∞))

theorem change_density (u v : α → ℝ≥0) (hv : Measurable v) (hu : Measurable u)
    (vpos : ∀ x, v x ≠ 0) :
    weighted base u = (weighted base v).withDensity (fun x => ((u x / v x : ℝ≥0) : ℝ≥0∞)) := by
  unfold weighted
  rw [← withDensity_mul base hv.coe_nnreal_ennreal (hu.div hv).coe_nnreal_ennreal]
  congr 1
  funext x
  change (u x : ℝ≥0∞) = (v x : ℝ≥0∞) * ((u x / v x : ℝ≥0) : ℝ≥0∞)
  rw [← ENNReal.coe_mul]
  congr 1
  field_simp [vpos x]

theorem weights_mutually_ac (u v : α → ℝ≥0) (hu : Measurable u) (hv : Measurable v)
    (upos : ∀ x, u x ≠ 0) (vpos : ∀ x, v x ≠ 0) :
    weighted base u ≪ weighted base v ∧ weighted base v ≪ weighted base u := by
  constructor
  · conv_lhs => rw [change_density base u v hv hu vpos]
    exact withDensity_absolutelyContinuous _ _
  · conv_lhs => rw [change_density base v u hu hv upos]
    exact withDensity_absolutelyContinuous _ _

theorem ratio_rnDeriv (u v : α → ℝ≥0) (hu : Measurable u) (hv : Measurable v)
    (vpos : ∀ x, v x ≠ 0) [SigmaFinite (weighted base v)] :
    (weighted base u).rnDeriv (weighted base v) =ᵐ[weighted base v]
      fun x => ((u x / v x : ℝ≥0) : ℝ≥0∞) := by
  rw [change_density base u v hv hu vpos]
  exact Measure.rnDeriv_withDensity _ (hu.div hv).coe_nnreal_ennreal

theorem integral_same_set (u v : α → ℝ≥0) (hu : Measurable u) (hv : Measurable v)
    (vpos : ∀ x, v x ≠ 0) (s : Set α) (hs : MeasurableSet s) (f : α → ℝ) :
    ∫ x in s, f x ∂(weighted base u) =
    ∫ x in s, (u x / v x : ℝ≥0) • f x ∂(weighted base v) := by
  rw [change_density base u v hv hu vpos, restrict_withDensity hs]
  exact integral_withDensity_eq_integral_smul (hu.div hv) f

end Weights

/-- The paper's two half-open interval conventions differ already on the unit lattice. -/
theorem interval_endpoint_example :
    (∑ k ∈ Finset.Ico (0 : ℤ) 1, k) ≠ ∑ k ∈ Finset.Ioc (0 : ℤ) 1, k := by decide

/-- On the time scale {0,1} the two measures are unit atoms at opposite endpoints. -/
theorem endpoint_atoms :
    ¬ (Measure.dirac (0 : ℝ) ≪ Measure.dirac (1 : ℝ)) ∧
    ¬ (Measure.dirac (1 : ℝ) ≪ Measure.dirac (0 : ℝ)) := by
  constructor
  · intro h
    have hz : Measure.dirac (1 : ℝ) ({0} : Set ℝ) = 0 := by simp
    have := h hz
    simpa using this
  · intro h
    have hz : Measure.dirac (0 : ℝ) ({1} : Set ℝ) = 0 := by simp
    have := h hz
    simpa using this

end GraininessRatio
