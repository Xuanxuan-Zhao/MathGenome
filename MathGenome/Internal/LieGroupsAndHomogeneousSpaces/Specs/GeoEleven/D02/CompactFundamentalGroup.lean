import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactCoverKernel
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CoverLoops

open scoped ContDiff Manifold TensorProduct unitInterval

namespace Specs.GeoEleven.D02.CompactFundamentalGroup

open CoverRootComparison (TorusChart)
open Exponential (expValue)
open GeoElevenSpecs.D02 (Pi1)

universe u v

set_option backward.isDefEq.respectTransparency false in
/-- At every maximal torus of a compact connected Lie group, the inverse of
the fundamental group isomorphism sends a period modulo the coroot lattice
to the class of its based exponential loop. -/
def compactFundamentalGroupType : Prop :=
  ∀ {E : Type u} {G : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G],
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    let S := LieAlgebra.derivedSeries ℝ L 1
    letI : FiniteDimensional ℝ L := FiniteDimensional.of_injective
      (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).toLinearEquiv.toLinearMap
      (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).injective
    letI : FiniteDimensional ℝ S := FiniteDimensional.of_injective
      S.incl.toLinearMap Subtype.val_injective
    letI : FiniteDimensional ℂ (C05.Complexification.space S) :=
      inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] S))
    ∀ (T : Subgroup G) (hT : TorusDefs.IsMaximalTorusValue T),
    ∃ (g : TorusChart (W := E) T)
      (B : GeoEleven.D02.IntegralRootDatum (g.lattice hT))
      (b : GeoEleven.D02.IntegralRootDatum.Realification (g.lattice hT) ≃ₗ[ℝ] g.model),
      let Λ := g.lattice hT
      let Q := GeoEleven.D02.IntegralDatumSpecs.corootLatticeValue B
      g.HasNormalized hT B b ∧
      (∀ X : g.model, X ∈ Λ ↔ g.IsPeriod X) ∧
      ∃ e : Pi1 G (1 : G) ≃* (Multiplicative Λ ⧸ Q.toAddSubgroup.toSubgroup),
        ∀ X : Λ, ∃ a : Path (1 : G) 1,
          (∀ t : unitInterval, a t =
            expValue (E := E) ((t : ℝ) • (g.coordinates (X : g.model) : L))) ∧
          e.symm (QuotientGroup.mk (Multiplicative.ofAdd X)) =
            P202Specs.Topology.loopClass a

end Specs.GeoEleven.D02.CompactFundamentalGroup
