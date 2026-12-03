import GraininessRatio.Examples

open Filter Set Asymptotics
open scoped Topology

namespace GraininessRatio

private noncomputable def cubic (f : ℝ → ℝ) (t h : ℝ) :=
  f t + iteratedDeriv 1 f t * h + iteratedDeriv 2 f t * h^2/2 +
    (iteratedDeriv 3 f t/6)*h^3

private theorem taylor_four (f : ℝ → ℝ) (t h : ℝ) :
    taylorWithinEval f 4 univ t (t+h) = cubic f t h + (iteratedDeriv 4 f t/24)*h^4 := by
  norm_num [cubic, taylorWithinEval_succ, Nat.factorial, smul_eq_mul, iteratedDerivWithin_univ]
  <;> ring

/-- Second-order consistency of the uniform stencil for a C⁴ real function. -/
theorem uniform_second_order (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) (t : ℝ) :
    (fun h : ℝ => (f (t+h)-2*f t+f (t-h))/h^2 - iteratedDeriv 2 f t)
      =O[𝓝[≠] 0] (fun h : ℝ => h^2) := by
  let K := 1 + |iteratedDeriv 4 f t/24|
  have hrem := (taylor_isLittleO (n := 4) (convex_univ : Convex ℝ (univ : Set ℝ))
    (mem_univ t) hf.contDiffOn).bound (by norm_num : (0:ℝ) < 1)
  simp only [nhdsWithin_univ, Real.norm_eq_abs, one_mul] at hrem
  have hadd : Tendsto (fun h : ℝ => t+h) (𝓝 0) (𝓝 t) := by
    simpa using ((continuous_const.add continuous_id : Continuous (fun h : ℝ => t+h)).tendsto 0)
  have bound : ∀ᶠ h : ℝ in 𝓝 0, |f (t+h) - cubic f t h| ≤ K*h^4 := by
    filter_upwards [hadd.eventually hrem] with h hh
    simp only [taylor_four, add_sub_cancel_left, abs_pow] at hh
    have he : f (t+h) - cubic f t h =
        (f (t+h) - (cubic f t h + (iteratedDeriv 4 f t/24)*h^4)) +
          (iteratedDeriv 4 f t/24)*h^4 := by ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h^4)]
    have ha : |h|^4 = h^4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    dsimp [K]
    linarith [ha]
  have hneg : Tendsto (fun h : ℝ => -h) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
  apply Asymptotics.IsBigO.of_bound (2*K)
  filter_upwards [bound.filter_mono nhdsWithin_le_nhds,
    (hneg.eventually bound).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h hp hm hh
  have h0 : h ≠ 0 := hh
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
  apply uniform_error_bound f t h _ _ _ K h0 hp
  dsimp [cubic] at hm
  convert hm using 1 <;> congr 1 <;> ring

end GraininessRatio
