import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.ConjugacyQuotient
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.WeylFaithful

open scoped ContDiff Manifold

namespace Specs.GeoEleven.WeylConjugacy

open TorusDefs WeylDefs

/-- The Weyl group is finite and its conjugation action is faithful on a
maximal torus and, by differentiation, on the torus's Lie algebra.
The inclusion induces a homeomorphism of the orbit space onto the space
of ambient conjugacy classes. -/
def weylConjugacyType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    {T : Subgroup G} (hT : IsMaximalTorusValue T),
    Finite (WeylGroupValue T) ∧
    Function.Injective (weylTorusActionValue hT.1) ∧
    (∃ e : WeylOrbitQuotientValue hT.1 ≃ₜ ConjugacyQuotientValue G,
      ∀ t : T, e (weylOrbitProjectionValue hT.1 t) = conjugacyProjectionValue (t : G)) ∧
    (∃ (F : Submodule ℝ E) (c : ChartedSpace F T),
      letI := c
      ∃ (m : IsManifold 𝓘(ℝ, F) ∞ T) (l : LieGroup 𝓘(ℝ, F) ∞ T),
        letI := m
        letI := l
        _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (T.subtype : T → G) ∧
        (∀ w : WeylGroupValue T,
          ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (weylTorusActionValue hT.1 w : T → T)) ∧
        Function.Injective (weylLieDifferentialValue (F := F) hT.1) ∧
        weylLieDifferentialValue (F := F) hT.1 1 = ContinuousLinearMap.id ℝ _ ∧
        ∀ w z : WeylGroupValue T,
          weylLieDifferentialValue (F := F) hT.1 (w * z) =
            (weylLieDifferentialValue (F := F) hT.1 w).comp
              (weylLieDifferentialValue (F := F) hT.1 z))

end Specs.GeoEleven.WeylConjugacy
