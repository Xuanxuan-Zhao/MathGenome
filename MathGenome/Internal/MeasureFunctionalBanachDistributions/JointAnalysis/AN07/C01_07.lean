import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C01_07
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Hilbert.RieszRepresentation

namespace JointAnalysis.AN07.C01_07

theorem functional_representation : Spec.FunctionalRepresentation :=
  ExpandedFA.Hilbert.RieszRepresentation.functional_representation

theorem form_norm_eq_sup {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [NormedSpace 𝕜 H] (a : H →L⋆[𝕜] H →L[𝕜] 𝕜) :
    ‖a‖ = sSup {r : ℝ | ∃ x y : H, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ ‖a x y‖ = r} := by
  symm
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨_, 0, 0, by simp, by simp, rfl⟩ ?_ ?_
  · rintro _ ⟨x, y, hx, hy, rfl⟩
    calc
      ‖a x y‖ ≤ ‖a x‖ := by simpa using (a x).le_opNorm_of_le hy
      _ ≤ ‖a‖ := by simpa using a.le_opNorm_of_le hx
  · intro r hr
    obtain ⟨x, hx, hax⟩ := a.exists_lt_apply_of_lt_opNorm hr
    obtain ⟨y, hy, hay⟩ := (a x).exists_lt_apply_of_lt_opNorm hax
    exact ⟨_, ⟨x, y, hx.le, hy.le, rfl⟩, hay⟩

theorem form_representation : Spec.FormRepresentation := by
  rintro 𝕜 H _ _ _ _ a ⟨C, hC⟩
  let b := a.mkContinuous₂ C hC
  obtain ⟨A, hA, hn, hu⟩ :=
    ExpandedFA.Hilbert.RieszRepresentation.form_representation 𝕜 H b
  exact ⟨A, hA, hn.trans (form_norm_eq_sup b), hu⟩

end JointAnalysis.AN07.C01_07
