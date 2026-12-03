import Mathlib
import GraininessRatio.Local

namespace GraininessRatio

/-- The conventional associative-algebra adjoint action, AB − BA. -/
def adj {R : Type*} [Ring R] (a b : R) := a * b - b * a

theorem adj_product {R : Type*} [Ring R] (a b c : R) :
    adj a (b * c) = adj a b * c + b * adj a c := by
  unfold adj
  noncomm_ring

theorem second_commutator {R : Type*} [Ring R] (a b m p : R)
    (h : adj a b = (m - 1) * p) :
    adj a (adj a b) = adj a m * p + (m - 1) * adj a p := by
  rw [h, adj_product]
  simp only [adj]
  noncomm_ring

/-- A central scalar specializes here to a real multiple of the identity operator. -/
theorem iterated_adj {R : Type*} [Ring R] (a b c : R)
    (hc : Commute a c) (hab : a * b = c * (b * a)) (k : ℕ) :
    (adj a)^[k] b = (c - 1)^k * b * a^k := by
  have hsub : Commute a (c - 1) := hc.sub_right (Commute.one_right a)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold adj
    have hs := (hsub.pow_right k).eq
    calc
      _ = (c - 1)^k * (a * b) * a^k - ((c - 1)^k * b * a^k) * a := by
        simp only [← mul_assoc, hs]
      _ = _ := by
        rw [hab, pow_succ, pow_succ]
        noncomm_ring
        simp only [← pow_succ', ← pow_succ]
        abel

variable {T : Set ℝ}

theorem delta_multiplier (σ : T → T) (p f : T → ℝ) (t : T) :
    delta σ (fun x => p x * f x) t - p t * delta σ f t =
      delta σ p t * f (σ t) := by
  unfold delta
  ring

theorem nabla_multiplier (ρ : T → T) (p f : T → ℝ) (t : T) :
    nabla ρ (fun x => p x * f x) t - p t * nabla ρ f t =
      nabla ρ p t * f (ρ t) := by
  unfold nabla
  ring

theorem comm_sup_bound {ι : Type*} [Nonempty ι] (a b : ι → ℝ)
    (ha : BddAbove (Set.range fun i => |a i|)) (hb : BddAbove (Set.range fun i => |b i|)) :
    (⨆ i, |a i * b i|) ≤ (⨆ i, |a i|) * (⨆ i, |b i|) := by
  apply ciSup_le
  intro i
  rw [abs_mul]
  exact mul_le_mul (le_ciSup ha i) (le_ciSup hb i) (abs_nonneg _) ((abs_nonneg _).trans (le_ciSup ha i))

end GraininessRatio
