import GraininessRatio.Geometry

namespace GraininessRatio

def reflected (T : Set ℝ) := {x : ℝ | -x ∈ T}

def reflect {T : Set ℝ} (t : T) : reflected T :=
  ⟨-(t:ℝ), by simpa [reflected] using t.property⟩

def unreflect {T : Set ℝ} (s : reflected T) : T := ⟨-(s:ℝ), s.property⟩

def dualJump {T : Set ℝ} (j : T → T) (s : reflected T) : reflected T :=
  reflect (j (unreflect s))

theorem reflection_geometry {T : Set ℝ} {σ ρ : T → T} (g : JumpGeometry σ ρ) :
    JumpGeometry (dualJump ρ) (dualJump σ) := by
  constructor
  · rintro s ⟨z, hz⟩
    have hz' : unreflect z < unreflect s := neg_lt_neg (show (s:ℝ) < (z:ℝ) from hz)
    obtain ⟨h₁,h₂⟩ := g.backward _ ⟨_, hz'⟩
    constructor
    · change (s : ℝ) < -(ρ (unreflect s) : ℝ)
      simpa [unreflect] using neg_lt_neg (show (ρ (unreflect s) : ℝ) < (unreflect s : ℝ) from h₁)
    · intro y hy
      have he := h₂ (show unreflect y < unreflect s from neg_lt_neg (show (s:ℝ) < (y:ℝ) from hy))
      change -(ρ (unreflect s) : ℝ) ≤ (y : ℝ)
      simpa [unreflect] using neg_le_neg (show (unreflect y : ℝ) ≤ (ρ (unreflect s) : ℝ) from he)
  · rintro s ⟨z, hz⟩
    have hz' : unreflect s < unreflect z := neg_lt_neg (show (z:ℝ) < (s:ℝ) from hz)
    obtain ⟨h₁,h₂⟩ := g.forward _ ⟨_, hz'⟩
    constructor
    · change -(σ (unreflect s) : ℝ) < (s : ℝ)
      simpa [unreflect] using neg_lt_neg (show (unreflect s : ℝ) < (σ (unreflect s) : ℝ) from h₁)
    · intro y hy
      have he := h₂ (show unreflect s < unreflect y from neg_lt_neg (show (y:ℝ) < (s:ℝ) from hy))
      change (y : ℝ) ≤ -(σ (unreflect s) : ℝ)
      simpa [unreflect] using neg_le_neg (show (σ (unreflect s) : ℝ) ≤ (unreflect y : ℝ) from he)

theorem dual_ratio {T : Set ℝ} (σ ρ : T → T) (t : T) :
    mu (dualJump ρ) (reflect t) = nu ρ t ∧
    nu (dualJump σ) (reflect t) = mu σ t ∧
    phi (dualJump ρ) (dualJump σ) (reflect t) = (phi σ ρ t)⁻¹ := by
  have he : unreflect (reflect t) = t := Subtype.ext (neg_neg _)
  simp [phi, mu, nu, dualJump, he, reflect, inv_div, sub_eq_add_neg, add_comm, unreflect]

end GraininessRatio
