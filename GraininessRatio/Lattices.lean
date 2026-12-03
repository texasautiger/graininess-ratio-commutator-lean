import Mathlib

namespace GraininessRatio

/-- An invariant of every consecutive pair is constant on a bi-infinite orbit. -/
theorem eq_at_zero_of_succ_eq {α : Type*} (u : ℤ → α) (hu : ∀ k, u (k+1) = u k) :
    ∀ k, u k = u 0 := by
  intro k
  cases k with
  | ofNat n =>
    induction n with
    | zero => rfl
    | succ n ih => exact (hu (n : ℤ)).trans ih
  | negSucc n =>
    induction n with
    | zero => exact (hu (-1)).symm
    | succ n ih => exact (hu (Int.negSucc (n+1))).symm.trans ih

def step (x : ℤ → ℝ) (k : ℤ) := x (k+1) - x k

theorem step_recurrence (x : ℤ → ℝ) (c : ℝ) (h : ∀ k, step x k ≠ 0)
    (hr : ∀ k, step x (k+1) / step x k = c) :
    ∀ k, step x (k+1) = c * step x k := fun k => (div_eq_iff (h k)).mp (hr k)

theorem arithmetic_lattice (x : ℤ → ℝ) (hr : ∀ k, step x (k+1) = 1 * step x k) (k : ℤ) :
    x k = x 0 + (k : ℝ) * step x 0 := by
  have hs := eq_at_zero_of_succ_eq (step x) (fun i => by simpa using hr i)
  have hi := eq_at_zero_of_succ_eq (fun i => x i - (i : ℝ) * step x 0) (by
    intro i
    push_cast
    have he := hs i
    change x (i+1) - x i = step x 0 at he
    linarith) k
  simp only [Int.cast_zero, zero_mul, sub_zero] at hi
  linarith

theorem geometric_lattice (x : ℤ → ℝ) {c : ℝ} (hc : 0 < c) (hne : c ≠ 1)
    (hr : ∀ k, step x (k+1) = c * step x k) :
    ∃ A B : ℝ, ∀ k : ℤ, x k = A + B * c^k := by
  let B := step x 0 / (c-1)
  have hB : B * (c-1) = step x 0 := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
  have hs := eq_at_zero_of_succ_eq (fun i : ℤ => step x i / c^i) (by
    intro i
    dsimp only
    rw [hr, zpow_add_one₀ hc.ne']
    field_simp [hc.ne'] <;> ring)
  refine ⟨x 0 - B, B, fun k => ?_⟩
  have hi := eq_at_zero_of_succ_eq (fun i : ℤ => x i - B*c^i) (by
    intro i
    have he := hs i
    simp only [zpow_zero, div_one] at he
    have he' := (div_eq_iff (zpow_ne_zero i hc.ne')).mp he
    change x (i+1) - x i = step x 0 * c^i at he'
    dsimp only
    rw [zpow_add_one₀ hc.ne']
    linear_combination he' - c^i * hB) k
  simp only [zpow_zero, mul_one] at hi
  linarith

theorem uniform_stencil (a b d h : ℝ) :
    (d-b)/h - (b-a)/h = (d-2*b+a)/h := by ring

theorem quantum_stencil (a b d q t : ℝ) (hq : 1 < q) (ht : 0 < t) :
    (q*t-t)/(t-t/q) = q ∧
    (d-b)/(q*t-t) - (b-a)/(t-t/q) = (d-(q+1)*b+q*a)/((q-1)*t) := by
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q-1 ≠ 0 := by linarith
  have hstep : q*t-t ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr hq) ht]
  have hback : t-t/q = (q*t-t)/q := by field_simp <;> ring
  rw [hback]
  constructor <;> field_simp [hq0, hq1, hstep, ht.ne'] <;> ring

theorem harmonic_stencil (a b d n : ℝ) (hn : 0 < n) :
    (1/(n+1))/(1/n) = n/(n+1) ∧
    (d-b)/(1/(n+1)) - (b-a)/(1/n) = (n+1)*d-(2*n+1)*b+n*a := by
  constructor <;> field_simp [hn.ne', (show n+1 ≠ 0 by linarith)] <;> ring

theorem fibonacci_steps (n : ℕ) :
    Nat.fib (n+4) - Nat.fib (n+3) = Nat.fib (n+2) ∧
    Nat.fib (n+3) - Nat.fib (n+2) = Nat.fib (n+1) := by
  exact ⟨Nat.fib_add_two_sub_fib_add_one (n := n+2), Nat.fib_add_two_sub_fib_add_one (n := n+1)⟩

theorem reversal (a t b : ℝ) :
    (-a - -t = t-a) ∧ (-t - -b = b-t) ∧
    (-a - -t)/(-t - -b) = ((b-t)/(t-a))⁻¹ := by
  simp [inv_div, sub_eq_add_neg, add_comm]

theorem resolution_skew (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    Real.sqrt (u*v) * Real.sqrt (u/v) = u ∧
    Real.sqrt (u*v) / Real.sqrt (u/v) = v := by
  rw [← Real.sqrt_mul (mul_nonneg hu.le hv.le), ← Real.sqrt_div (mul_nonneg hu.le hv.le)]
  have ha : u*v*(u/v) = u^2 := by field_simp <;> ring
  have hb : u*v/(u/v) = v^2 := by field_simp <;> ring
  simp [ha, hb, hu.le, hv.le]

theorem arithmetic_ratio (A h : ℝ) (hh : h ≠ 0) (k : ℤ) :
    let x := fun i : ℤ => A + (i : ℝ)*h
    step x (k+1)/step x k = 1 := by
  dsimp [step]
  push_cast
  ring_nf
  simp [hh]

theorem geometric_ratio (A B c : ℝ) (hB : B ≠ 0) (hc : 0 < c) (hne : c ≠ 1) (k : ℤ) :
    let x := fun i : ℤ => A+B*c^i
    step x (k+1)/step x k = c := by
  have hs (i : ℤ) : step (fun j : ℤ => A+B*c^j) i = B*c^i*(c-1) := by
    simp only [step, zpow_add_one₀ hc.ne']; ring
  dsimp only
  rw [hs, hs, zpow_add_one₀ hc.ne']
  field_simp [hB, hc.ne', sub_ne_zero.mpr hne] <;> ring

theorem log_accumulation {ι : Type*} (s : Finset ι) (p : ι → ℝ) (hp : ∀ i ∈ s, 0 < p i) :
    Real.exp (∑ i ∈ s, Real.log (p i)) = ∏ i ∈ s, p i := by
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl (fun i hi => Real.exp_log (hp i hi))

theorem exists_unequal_edge {α : Type*} (p : ℤ → α) (h : ∃ i j, p i ≠ p j) :
    ∃ k, p (k+1) ≠ p k := by
  by_contra! he
  obtain ⟨i,j,hij⟩ := h
  exact hij ((eq_at_zero_of_succ_eq p he i).trans (eq_at_zero_of_succ_eq p he j).symm)

theorem dual_resolution_skew (u v : ℝ) :
    Real.sqrt (v*u) = Real.sqrt (u*v) ∧
    Real.sqrt (v/u) = (Real.sqrt (u/v))⁻¹ := by
  rw [mul_comm v u, ← Real.sqrt_inv, inv_div]
  exact ⟨rfl, rfl⟩

end GraininessRatio
