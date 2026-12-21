import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactFundamentalGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactDatumDetermines
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactDatumFunctor
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactDatumRealization
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CentralJointKernel

open scoped ContDiff Manifold TensorProduct

namespace Specs.GeoEleven.D02.CompactClassification

open _root_.GeoEleven.D02 (IntegralRootDatum)
open CoverRootComparison (TorusChart)
open LieGroups (SmoothGroupIsoValue)
open C05.Complexification (space)


set_option backward.isDefEq.respectTransparency false in
/-- The normalized integral data at any two maximal tori classify their
ambient compact connected Lie groups up to smooth group isomorphism. -/
def classifiedByDatumType.{u,g,v,h} : Prop :=
  ∀ {E : Type u} {G : Type g}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    {F : Type v} {H : Type h}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace F H] [IsManifold 𝓘(ℝ, F) ∞ H] [LieGroup 𝓘(ℝ, F) ∞ H]
    [CompactSpace H] [ConnectedSpace H],
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    let M := GroupLieAlgebra 𝓘(ℝ, F) H
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    letI := TangentLie.tangentLieRingValue (E := F) (G := H)
    letI := TangentLie.tangentLieAlgebraValue (E := F) (G := H)
    let D := LieAlgebra.derivedSeries ℝ L 1
    let D' := LieAlgebra.derivedSeries ℝ M 1
    letI : FiniteDimensional ℂ (space D) :=
      inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D))
    letI : FiniteDimensional ℂ (space D') :=
      inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D'))
    ∀ (T : Subgroup G) (S : Subgroup H)
      (hT : TorusDefs.IsMaximalTorusValue T) (hS : TorusDefs.IsMaximalTorusValue S)
      (t : TorusChart (W := E) T) (s : TorusChart (W := F) S)
      (A : IntegralRootDatum (t.lattice hT)) (B : IntegralRootDatum (s.lattice hS))
      (a : IntegralRootDatum.Realification (t.lattice hT) ≃ₗ[ℝ] t.model)
      (b : IntegralRootDatum.Realification (s.lattice hS) ≃ₗ[ℝ] s.model),
      t.HasNormalized hT A a → s.HasNormalized hS B b →
      (Nonempty (SmoothGroupIsoValue (E := E) (F := F) G H) ↔
        Nonempty (IntegralRootDatum.Iso A B))

/-- Result D02.08 in the full-turn convention. The first conjunct supplies
the normalized datum for every chosen maximal torus and identifies the
fundamental group via the classes of based exponential loops. -/
def compactClassificationType.{u,g,v,h} : Prop :=
  CompactFundamentalGroup.compactFundamentalGroupType.{u,g} ∧
    classifiedByDatumType.{u,g,v,h} ∧
    CompactDatumRealization.realizationType.{u} ∧
    CentralJointKernel.centralJointKernelProp.{u,g}

end Specs.GeoEleven.D02.CompactClassification
