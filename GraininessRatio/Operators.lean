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

/-- Both adjoint actions, with the usual AB − BA convention in the chosen ring. -/
theorem both_hierarchies {R : Type*} [Ring R] [Algebra ℝ R] (a b : R)
    (q : ℝ) (hq : q ≠ 0) (hab : a*b = algebraMap ℝ R q * (b*a)) (k : ℕ) :
    (adj a)^[k] b = (algebraMap ℝ R q - 1)^k * b * a^k ∧
    (adj b)^[k] a = (algebraMap ℝ R q⁻¹ - 1)^k * a * b^k := by
  refine ⟨iterated_adj a b _ (Algebra.commutes q a).symm hab k, ?_⟩
  apply iterated_adj b a _ (Algebra.commutes q⁻¹ b).symm _ k
  rw [hab, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hq, map_one, one_mul]

/-- Noncommutation is witnessed by the constant test function whenever the weight
changes across the forward edge. -/
theorem forward_multiplier_witness (σ : T → T) (p : T → ℝ) (t : T)
    (hm : mu σ t ≠ 0) (hp : p (σ t) ≠ p t) :
    delta σ (fun x => p x * 1) t - p t * delta σ (fun _ => 1) t ≠ 0 := by
  rw [delta_multiplier σ p (fun _ => 1) t, mul_one]
  exact div_ne_zero (sub_ne_zero.mpr hp) hm

theorem uniform_commutator_bound {ι : Type*} [Nonempty ι] (x : ι → T) (σ ρ : T → T)
    (h : ∀ i, Interior σ ρ (x i)) (f : T → ℝ)
    (ha : BddAbove (Set.range fun i => |phi σ ρ (x i) - 1|))
    (hb : BddAbove (Set.range fun i => |delta σ (nabla ρ f) (x i)|)) :
    (⨆ i, |commutator σ ρ f (x i)|) ≤
    (⨆ i, |phi σ ρ (x i) - 1|) * (⨆ i, |delta σ (nabla ρ f) (x i)|) := by
  simp_rw [fun i => (h i).comm_forward f]
  exact comm_sup_bound _ _ ha hb

noncomputable def forwardOp (σ : T → T) : Module.End ℝ (T → ℝ) where
  toFun := delta σ
  map_add' f g := by funext t; simp [delta]; ring
  map_smul' c f := by funext t; simp [delta]; ring

noncomputable def backwardOp (ρ : T → T) : Module.End ℝ (T → ℝ) where
  toFun := nabla ρ
  map_add' f g := by funext t; simp [nabla]; ring
  map_smul' c f := by funext t; simp [nabla]; ring

noncomputable def multOp (p : T → ℝ) : Module.End ℝ (T → ℝ) where
  toFun f t := p t * f t
  map_add' f g := by funext t; simp [mul_add]
  map_smul' c f := by funext t; simp; ring

theorem operator_reordering (σ ρ : T → T) (h : ∀ t, Interior σ ρ t) :
    backwardOp ρ * forwardOp σ =
      multOp (phi σ ρ) * (forwardOp σ * backwardOp ρ) := by
  apply LinearMap.ext
  intro f
  funext t
  exact graininessRatio_identity σ ρ f t (h t).prev_next (h t).next_prev (h t).mu_pos (h t).nu_pos

theorem dynamic_second_commutator (σ ρ : T → T) (h : ∀ t, Interior σ ρ t) :
    let D := forwardOp σ
    let N := backwardOp ρ
    let M := multOp (phi σ ρ)
    adj D (adj N D) = adj D M * (D*N) + (M-1) * adj D (D*N) := by
  dsimp only
  have he : adj (backwardOp ρ) (forwardOp σ) =
      (multOp (phi σ ρ)-1) * (forwardOp σ * backwardOp ρ) := by
    rw [adj, operator_reordering σ ρ h, sub_mul, one_mul]
  have hs : adj (forwardOp σ) (multOp (phi σ ρ) - 1) = adj (forwardOp σ) (multOp (phi σ ρ)) := by
    simp only [adj, mul_sub, sub_mul, mul_one, one_mul]
    abel
  rw [he, adj_product, hs]

theorem constant_ratio_hierarchies (σ ρ : T → T) (h : ∀ t, Interior σ ρ t)
    (q : ℝ) (hq : q ≠ 0) (hp : ∀ t, phi σ ρ t = q) (k : ℕ) :
    let N := backwardOp ρ
    let D := forwardOp σ
    (adj N)^[k] D = (algebraMap ℝ (Module.End ℝ (T → ℝ)) q - 1)^k * D * N^k ∧
    (adj D)^[k] N = (algebraMap ℝ (Module.End ℝ (T → ℝ)) q⁻¹ - 1)^k * N * D^k := by
  apply both_hierarchies _ _ q hq _ k
  apply LinearMap.ext
  intro f
  funext t
  change nabla ρ (delta σ f) t = q * delta σ (nabla ρ f) t
  rw [← hp t, graininessRatio_identity σ ρ f t (h t).prev_next (h t).next_prev (h t).mu_pos (h t).nu_pos]

end GraininessRatio
