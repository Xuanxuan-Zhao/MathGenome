import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.GeneratorLaws
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C06_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.GeneratorDeterminesSemigroup

open ExpandedFA.Semigroups SemigroupGrowthAndGenerator

namespace FourVolumeAnalysis.AN09

theorem semigroup_growth_and_graph : GeneratorLawsSpec.growthAndGraph := by
  intro 𝕜 X _ _ _ _ T
  exact ⟨exponential_growth T, generator_closed T, generator_dense T⟩

theorem generator_integrated_orbit : GeneratorLawsSpec.integratedOrbit := by
  intro 𝕜 X _ _ _ _ T t x
  refine ⟨T.integratedOperator_mem_domain t x, ?_⟩
  exact generator_limit_unique T _ _ _
    (generator_has_limit T ⟨_, T.integratedOperator_mem_domain t x⟩)
    (T.integratedOperator_hasGeneratorLimit t x)

theorem generator_orbit_derivative : GeneratorLawsSpec.orbitDerivative := by
  intro 𝕜 X _ _ _ _ T x t ht
  have h := domain_invariant T t.toNNReal x x.property
  exact ⟨h, generator_commutes T t.toNNReal x h, orbit_derivative T x t ht⟩

theorem semigroup_eq_of_generator_graph_eq : GeneratorLawsSpec.uniqueness := by
  intro 𝕜 X _ _ _ _ S T h
  have he : S.operators = T.operators :=
    funext (GeneratorDeterminesSemigroup.generator_determines_semigroup S T
      (LinearPMap.eq_of_eq_graph h))
  cases S
  cases T
  cases he
  rfl

end FourVolumeAnalysis.AN09
