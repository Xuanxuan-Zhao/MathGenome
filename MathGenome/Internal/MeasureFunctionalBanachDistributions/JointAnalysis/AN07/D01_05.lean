import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.SemiMontelEvaluation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.BidualEmbedding

namespace JointAnalysis.AN07.D01_05

theorem semireflexivity.{u,v} : D01_05Spec.Semireflexivity.{u,v} :=
  SemiMontelEvaluation.surjective

theorem reflexivity.{u,v} : D01_05Spec.Reflexivity.{u,v} := by
  intro 𝕜 E _ _ _ _ _ _ _ hE hM
  let : ContinuousSMul 𝕜 E := hE.1.2
  have he := BidualEmbedding.isEmbedding 𝕜 E hE hM.1
  let e := LinearEquiv.ofBijective (StrongDualSpec.jValue 𝕜 E)
    ⟨he.injective, semireflexivity 𝕜 E hE hM.2⟩
  have hi : Continuous e.symm := by
    apply he.continuous_iff.mpr
    change Continuous (e ∘ e.symm)
    simp only [Function.comp_def, LinearEquiv.apply_symm_apply]
    exact continuous_id
  exact ⟨⟨e, he.continuous, hi⟩, fun _ => rfl⟩

end JointAnalysis.AN07.D01_05
