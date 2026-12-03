import GraininessRatio.Local

namespace GraininessRatio

variable {T : Set ℝ}

/-- The right and left tails used in the infimum/supremum definitions of the jumps. -/
def rightTail (t : T) := T ∩ Set.Ioi (t : ℝ)
def leftTail (t : T) := T ∩ Set.Iio (t : ℝ)

private theorem right_bounded (t : T) : BddBelow (rightTail t) :=
  ⟨t, fun _ hy => hy.2.le⟩
private theorem left_bounded (t : T) : BddAbove (leftTail t) :=
  ⟨t, fun _ hy => hy.2.le⟩

noncomputable def successor (closed : IsClosed T) (t : T) : T := by
  classical
  exact if h : (rightTail t).Nonempty then
    ⟨sInf (rightTail t), (closure_minimal Set.inter_subset_left closed)
      (csInf_mem_closure h (right_bounded t))⟩ else t

noncomputable def predecessor (closed : IsClosed T) (t : T) : T := by
  classical
  exact if h : (leftTail t).Nonempty then
    ⟨sSup (leftTail t), (closure_minimal Set.inter_subset_left closed)
      (csSup_mem_closure h (left_bounded t))⟩ else t

theorem canonical_geometry (closed : IsClosed T)
    (hr : ∀ t : T, (rightTail t).Nonempty → (t : ℝ) < sInf (rightTail t))
    (hl : ∀ t : T, (leftTail t).Nonempty → sSup (leftTail t) < (t : ℝ)) :
    JumpGeometry (successor closed) (predecessor closed) := by
  classical
  constructor
  · rintro t ⟨y, hy⟩
    have he : (rightTail t).Nonempty := ⟨y, y.property, hy⟩
    have hval : (successor closed t : ℝ) = sInf (rightTail t) := by simp [successor, he]
    constructor
    · change (t : ℝ) < (successor closed t : ℝ)
      rw [hval]
      exact hr t he
    · intro z hz
      change (successor closed t : ℝ) ≤ (z : ℝ)
      rw [hval]
      exact csInf_le (right_bounded t) ⟨z.property, hz⟩
  · rintro t ⟨y, hy⟩
    have he : (leftTail t).Nonempty := ⟨y, y.property, hy⟩
    have hval : (predecessor closed t : ℝ) = sSup (leftTail t) := by simp [predecessor, he]
    constructor
    · change (predecessor closed t : ℝ) < (t : ℝ)
      rw [hval]
      exact hl t he
    · intro z hz
      change (z : ℝ) ≤ (predecessor closed t : ℝ)
      rw [hval]
      exact le_csSup (left_bounded t) ⟨z.property, hz⟩

end GraininessRatio
