import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzleDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Standing

noncomputable section

open Filter Function Set
open scoped ENNReal

namespace YeChenExp

/-- The standing hypotheses with recurrence of zero. -/
def MRegime (c : ℂ) (μ : ℂ → ℂ) : Prop :=
  Standing c μ ∧ Recurs c

/-- A positive time when the singular orbit reaches a new minimum modulus. -/
def StrictRecord (c : ℂ) (p : ℕ) : Prop :=
  1 ≤ p ∧ ENNReal.ofReal ‖a c p‖ < b c (p - 1)

abbrev univalenceRadius := Specs.YeChenExp.MRegime.univalenceRadius

/-- Recurrence makes all central puzzle pieces available for any puzzle boundary. -/
theorem centralOrbitAvoids_of_recurs (c : ℂ) (Γ : Set ℂ)
    (hΓ : PuzzleBoundary c Γ) (hr : Recurs c) : CentralOrbitAvoids c Γ := by
  obtain ⟨hc, _, hclosed, hforward, hzero, _⟩ := hΓ
  intro k hk
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp hclosed.isOpen_compl 0 (show (0 : ℂ) ∈ Γᶜ from hzero)
  have htail (j : ℕ) (hj : k ≤ j) : a c j ∈ Γ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [a, Nat.add_comm, Function.iterate_add_apply]
    exact hforward.iterate m hk
  have ha_pos (j : ℕ) (hj : 1 ≤ j) : 0 < ENNReal.ofReal ‖a c j‖ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    apply ENNReal.ofReal_pos.mpr
    rw [a, Function.iterate_succ_apply']
    exact norm_pos_iff.mpr (mul_ne_zero hc (Complex.exp_ne_zero _))
  have hb_pos : 0 < b c (k - 1) := by
    by_contra! h
    obtain ⟨j, hj, hjzero⟩ := (Finset.inf_le_iff (by simp)).mp h
    exact (not_le_of_gt (ha_pos j (Finset.mem_Icc.mp hj).1)) hjzero
  let δ := min (b c (k - 1)) (ENNReal.ofReal ε)
  have hδ : 0 < δ := lt_min hb_pos (ENNReal.ofReal_pos.mpr hε)
  have hbound (n : ℕ) : δ ≤ b c n := by
    apply Finset.le_inf
    intro j hj
    by_cases hjk : k ≤ j
    · refine (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal ?_)
      apply le_of_not_gt
      intro hsmall
      have hjball : a c j ∈ Metric.ball 0 ε := by
        simpa [Metric.mem_ball, dist_zero_right] using hsmall
      exact (hball hjball) (htail j hjk)
    · exact (min_le_left _ _).trans
        (Finset.inf_le (f := fun t => ENNReal.ofReal ‖a c t‖) <|
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by omega⟩)
  have hsmall := (tendsto_order.mp hr).2 δ hδ
  obtain ⟨n, hn⟩ := hsmall.exists
  exact (not_lt_of_ge (hbound n)) hn

end YeChenExp
