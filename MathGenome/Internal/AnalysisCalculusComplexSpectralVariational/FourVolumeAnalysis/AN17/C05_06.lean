import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C05_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C05_05
import Mathlib.Topology.Order.IntermediateValue

namespace FourVolumeAnalysis.AN17

universe u

theorem mountainPass
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {J : X → ℝ} (hJ : ContDiff ℝ 1 J) {r α : ℝ} {e : X}
    (hr : 0 < r) (hzero : J 0 = 0) (hα : 0 < α)
    (hsphere : ∀ u : X, ‖u‖ = r → α ≤ J u)
    (he : r < ‖e‖) (hend : J e < α) :
    α ≤ mountainPassLevel J e ∧
    (PalaisSmaleAt J hJ (mountainPassLevel J e) → IsCriticalValue J hJ (mountainPassLevel J e)) := by
  have hb : passEndpoints.Nonempty := ⟨0, Or.inl rfl⟩
  have hc : IsClosed passEndpoints := (Set.Finite.insert 0 (Set.finite_singleton (1 : unitInterval))).isClosed
  have ha : Nonempty (FixedBoundary passEndpoints (passBoundary e)) :=
    ⟨⟨⟨fun t => t.val • e, continuous_subtype_val.smul continuous_const⟩, fun _ => rfl⟩⟩
  have lower : α ≤ mountainPassLevel J e := by
    apply (minimaxLevel_isGLB hJ.continuous hb ha).2
    rintro _ ⟨γ, rfl⟩
    have h0 : γ.val 0 = 0 := by
      exact (γ.property ⟨0, Or.inl rfl⟩).trans (zero_smul ℝ e)
    have h1 : γ.val 1 = e := by
      exact (γ.property ⟨1, Or.inr rfl⟩).trans (one_smul ℝ e)
    have hmem : r ∈ Set.Icc ‖γ.val 0‖ ‖γ.val 1‖ := by
      rw [h0, h1, norm_zero]
      exact ⟨hr.le, he.le⟩
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 γ.val.continuous.norm hmem
    exact (hsphere _ ht).trans ((maxEnergy_isGreatest hJ.continuous γ).2 ⟨t, rfl⟩)
  have boundary : (⨆ b : passEndpoints, J (passBoundary e b)) ≤ max 0 (J e) := by
    let _ : Nonempty ↥passEndpoints := hb.to_subtype
    apply ciSup_le
    rintro ⟨t, ht⟩
    change J (t.val • e) ≤ _
    rcases (show t = 0 ∨ t = 1 from ht) with rfl | rfl
    · change J ((0 : ℝ) • e) ≤ _
      rw [zero_smul, hzero]
      exact le_max_left _ _
    · change J ((1 : ℝ) • e) ≤ _
      rw [one_smul]
      exact le_max_right _ _
  exact ⟨lower, (fixedBoundaryMinimax hJ hb hc ha
    (boundary.trans_lt ((max_lt hα hend).trans_le lower))).2⟩

end FourVolumeAnalysis.AN17
