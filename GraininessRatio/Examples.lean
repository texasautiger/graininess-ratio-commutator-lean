import GraininessRatio.Lattices
import Mathlib

open Filter Real
open scoped Topology goldenRatio

namespace GraininessRatio

theorem harmonic_ratio_limit :
    Tendsto (fun n : ℕ => (n : ℝ)/(n+1)) atTop (𝓝 1) := by
  have he (n : ℕ) : (n : ℝ)/(n+1) = 1 - 1/((n:ℝ)+1) := by
    field_simp <;> ring
  simpa only [he, sub_zero] using
    (show Tendsto (fun n : ℕ => (n : ℝ)/(n+1)) atTop (𝓝 (1-0)) by
      simp_rw [he]
      exact tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)

theorem fibonacci_ratio_limit :
    Tendsto (fun n : ℕ => (Nat.fib (n+1) : ℝ) / Nat.fib n) atTop (𝓝 φ) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    (r := |ψ|) (by rw [abs_abs, abs_lt]; exact ⟨neg_one_lt_goldenConj, goldenConj_neg.trans zero_lt_one⟩)
  rw [Metric.tendsto_nhds] at hpow ⊢
  intro ε hε
  filter_upwards [hpow ε hε, eventually_ge_atTop 1] with n hn hnpos
  have hfn : 1 ≤ (Nat.fib n : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.fib_pos.mpr hnpos))
  have hfn0 : (Nat.fib n : ℝ) ≠ 0 := by linarith
  rw [Real.dist_eq, div_sub' hfn0, mul_comm (Nat.fib n : ℝ) φ,
    fib_succ_sub_goldenRatio_mul_fib, abs_div, abs_pow, abs_of_pos (by linarith : 0 < (Nat.fib n : ℝ))]
  have hp : |ψ|^n < ε := by simpa [Real.dist_eq, abs_of_nonneg (pow_nonneg (abs_nonneg ψ) n)] using hn
  apply (div_lt_iff₀ (by linarith)).mpr
  exact lt_of_lt_of_le hp (by nlinarith)

/-- Taylor's central-difference error estimate from the two cubic Taylor remainder bounds.
Here b is the second derivative and the Taylor coefficient of the quadratic term is b/2. -/
theorem uniform_error_bound (f : ℝ → ℝ) (t h a b c K : ℝ) (hh : h ≠ 0)
    (hp : |f (t+h) - (f t + a*h + b*h^2/2 + c*h^3)| ≤ K*h^4)
    (hm : |f (t-h) - (f t - a*h + b*h^2/2 - c*h^3)| ≤ K*h^4) :
    |(f (t+h)-2*f t+f (t-h))/h^2 - b| ≤ 2*K*h^2 := by
  have he : (f (t+h)-2*f t+f (t-h))/h^2 - b =
      ((f (t+h) - (f t + a*h + b*h^2/2 + c*h^3)) +
       (f (t-h) - (f t - a*h + b*h^2/2 - c*h^3))) / h^2 := by
    field_simp <;> ring
  rw [he, abs_div, abs_of_nonneg (sq_nonneg h), div_le_iff₀ (sq_pos_of_ne_zero hh)]
  exact (abs_add_le _ _).trans (by linarith [add_le_add hp hm, show 2*K*h^2*h^2 = 2*(K*h^4) by ring])

theorem fibonacci_stencil (n : ℕ) (a b d : ℝ) :
    let u : ℝ := Nat.fib (n+2)
    let v : ℝ := Nat.fib (n+1)
    (d-b)/u - (b-a)/v =
      (v*d - (Nat.fib (n+3) : ℝ)*b + u*a)/(u*v) := by
  dsimp only
  have hu : (Nat.fib (n+2) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.mpr (show 0 < n+2 by omega)).ne'
  have hv : (Nat.fib (n+1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.mpr (show 0 < n+1 by omega)).ne'
  have hs : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two (n := n+1)
  rw [hs, Nat.cast_add]
  field_simp [hu,hv] <;> ring

theorem quantum_shift (f : ℝ → ℝ) (q t : ℝ) :
    (fun x => x * f x) (q*t) = q*(t*f (q*t)) := by ring

theorem harmonic_steps (H : ℕ → ℝ) (hH : ∀ n : ℕ, H (n+1) = H n + 1/((n:ℝ)+1))
    (n : ℕ) : H (n+2)-H (n+1) = 1/((n:ℝ)+2) ∧ H (n+1)-H n = 1/((n:ℝ)+1) := by
  constructor
  · rw [hH (n+1), add_sub_cancel_left]
    push_cast
    ring_nf
  · rw [hH n]; ring

/-- The geometric mean alone can shrink while the forward difference of x² at 0 stays one.
The forward neighbor is 1 and the backward neighbor is −1/(n+1). -/
theorem refinement_needs_both_steps :
    Tendsto (fun n : ℕ => Real.sqrt (1 * (1 / ((n:ℝ)+1)))) atTop (𝓝 0) ∧
      ((1:ℝ)^2 - 0^2)/(1-0) ≠ deriv (fun x : ℝ => x^2) 0 := by
  constructor
  · simpa only [one_mul, Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto _ atTop (𝓝 (0:ℝ))))
  · norm_num [deriv_pow]

end GraininessRatio
