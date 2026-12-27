import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.NullQuotient
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C01_02

namespace JointAnalysis.AN07.Links.Spec
open JointAnalysis.AN07.NullQuotient UniformSpace ExpandedFA.P1.C01Norm

/-- The quotient realizations and the entire compatible family of contractions
are produced simultaneously. The topology on E is needed only for continuity. -/
def System : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E],
  ∃ H : ∀ p : Seminorm 𝕜 E, NullQuotient.Spec.Realization p,
    letI ng : ∀ p : Seminorm 𝕜 E, NormedAddCommGroup (V p) :=
      fun p => normedGroup (H p).choose (H p).choose_spec.choose
    letI ns : ∀ p : Seminorm 𝕜 E, NormedSpace 𝕜 (V p) :=
      fun p => { norm_smul_le := fun a z => (map_smul_eq_mul (H p).choose a z).le }
    let j := fun p : Seminorm 𝕜 E =>
      (Completion.toComplₗᵢ : V p →ₗᵢ[𝕜] Completion (V p)).toLinearMap.comp (proj p)
    (∀ p : Seminorm 𝕜 E, CompleteSpace (Completion (V p)) ∧ DenseRange (j p) ∧
      (∀ x, ‖j p x‖ = p x) ∧
      (∀ [TopologicalSpace E] [IsTopologicalAddGroup E], Continuous p → Continuous (j p))) ∧
    ∃ J : ∀ {p q : Seminorm 𝕜 E}, p ≤ q → Completion (V q) →L[𝕜] Completion (V p),
      (∀ {p q : Seminorm 𝕜 E} (h : p ≤ q),
        (∀ x, J h (j q x) = j p x) ∧ ‖J h‖ ≤ 1 ∧
        (∀ T : Completion (V q) →L[𝕜] Completion (V p),
          (∀ x, T (j q x) = j p x) → T = J h)) ∧
      (∀ p : Seminorm 𝕜 E, J (le_refl p) = ContinuousLinearMap.id 𝕜 _) ∧
      (∀ {p q r : Seminorm 𝕜 E} (h : p ≤ q) (k : q ≤ r),
        (J h).comp (J k) = J (h.trans k))

end JointAnalysis.AN07.Links.Spec
