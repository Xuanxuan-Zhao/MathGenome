import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.ManifoldTests

noncomputable section
open TopologicalSpace
namespace JointAnalysis.AN11.ManifoldTests

abbrev Atlas : ManifoldTestsSpec.AtlasType := @ManifoldTestsSpec.Atlas
abbrev productAtlas : ManifoldTestsSpec.productAtlasType := @ManifoldTestsSpec.productAtlas
abbrev Transitions : ManifoldTestsSpec.TransitionsType := @ManifoldTestsSpec.Transitions
abbrev IsBundle : ManifoldTestsSpec.IsBundleType := @ManifoldTestsSpec.IsBundle
abbrev Bundle : ManifoldTestsSpec.BundleType := @ManifoldTestsSpec.Bundle
abbrev jac : ManifoldTestsSpec.jacType := @ManifoldTestsSpec.jac
abbrev trivial : ManifoldTestsSpec.trivialType := @ManifoldTestsSpec.trivial
abbrev density : ManifoldTestsSpec.densityType := @ManifoldTestsSpec.density
abbrev dualDensity : ManifoldTestsSpec.dualDensityType := @ManifoldTestsSpec.dualDensity
abbrev external : ManifoldTestsSpec.externalType := @ManifoldTestsSpec.external
abbrev tests : ManifoldTestsSpec.testsType := @ManifoldTestsSpec.tests
abbrev step : ManifoldTestsSpec.stepType := @ManifoldTestsSpec.step
abbrev derivativeSeminorm : ManifoldTestsSpec.derivativeSeminormType := @ManifoldTestsSpec.derivativeSeminorm
abbrev stepTopology : ManifoldTestsSpec.stepTopologyType := @ManifoldTestsSpec.stepTopology
abbrev testTopology : ManifoldTestsSpec.testTopologyType := @ManifoldTestsSpec.testTopology
abbrev Distribution : ManifoldTestsSpec.DistributionType := @ManifoldTestsSpec.Distribution

variable {A : Atlas} {R : Type} [Fintype R] (B : Transitions A R)

theorem continuous_inclusion (K : Compacts A.M) :
    Continuous (step B K).subtype := by
  rw [continuous_iff_coinduced_le]
  exact le_sInf fun t ht => ht.1 K

omit [Fintype R] in
theorem dualDensity_apply (i j : A.I) (p : A.M) :
    dualDensity B j i p = jac A i j p • (B i j p).transpose := rfl

theorem topology_tests : (inferInstance : TopologicalSpace (tests B)) = testTopology B := rfl

theorem topology_step (K : Compacts A.M) :
    (inferInstance : TopologicalSpace (step B K)) = stepTopology B K := rfl

theorem dualDensity_trivial (M : Atlas) : dualDensity (trivial M) = density M := by
  funext i j p
  simp [dualDensity, trivial, density, ManifoldTestsSpec.dualDensity,
    ManifoldTestsSpec.trivial, ManifoldTestsSpec.density]

theorem trivial_isBundle (M : Atlas) : IsBundle (trivial M) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => one_mul _, ?_⟩
  exact fun _ _ _ _ _ _ _ => contDiffAt_const

end JointAnalysis.AN11.ManifoldTests
