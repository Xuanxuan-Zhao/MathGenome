import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CoverPeriodImage
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CoverRootComparison
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.SimplyConnectedPeriods
import Mathlib.GroupTheory.QuotientGroup.Basic

open scoped ContDiff Manifold TensorProduct

namespace Specs.GeoEleven.D02.CompactCoverKernel

open _root_.GeoEleven.D02
open CoverRootComparison (TorusChart)
open ClosedDirections (directionsValue)
open Exponential (expValue)
open C05.Complexification (space)

universe u v w x

set_option backward.isDefEq.respectTransparency false in
/-- In the compact universal covering decomposition, pull the exponential of
the lifted maximal torus back along the covering differential. Its kernel
is the integral span of the coroots of the base torus. Its restriction to
the base period lattice induces the displayed isomorphism with the
covering kernel. The input identifications are those of the product cover
and its torus lift. -/
def coverKernelType : Prop :=
  ∀ {E : Type u} {G : Type v} {F : Type w} {K : Type x}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group K] [TopologicalSpace K] [T2Space K] [SecondCountableTopology K]
    [ChartedSpace F K] [IsManifold 𝓘(ℝ, F) ∞ K] [LieGroup 𝓘(ℝ, F) ∞ K]
    [CompactSpace K] [SimplyConnectedSpace K],
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    let N := GroupLieAlgebra 𝓘(ℝ, F) K
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    letI := TangentLie.tangentLieRingValue (E := F) (G := K)
    letI := TangentLie.tangentLieAlgebraValue (E := F) (G := K)
    let Z := LieAlgebra.center ℝ L
    let S := LieAlgebra.derivedSeries ℝ L 1
    letI : FiniteDimensional ℝ L := FiniteDimensional.of_injective
      (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).toLinearEquiv.toLinearMap
      (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).injective
    letI : FiniteDimensional ℝ Z := FiniteDimensional.of_injective Z.incl.toLinearMap Subtype.val_injective
    letI : FiniteDimensional ℝ S := FiniteDimensional.of_injective S.incl.toLinearMap Subtype.val_injective
    letI : FiniteDimensional ℂ (space S) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] S))
    letI normZ : NormedAddCommGroup Z := VectorGroup.basisNormValue Z
    letI : NormedSpace ℝ Z := VectorGroup.basisNormedSpaceValue Z
    letI : TopologicalSpace Z :=
      normZ.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    let A := Multiplicative Z
    letI : ChartedSpace Z A := VectorGroup.chartedSpaceValue Z
    letI : ChartedSpace (Z × F) (A × K) := prodChartedSpace Z A F K
    ∀ [IsManifold 𝓘(ℝ, Z × F) ∞ (A × K)] [LieGroup 𝓘(ℝ, Z × F) ∞ (A × K)]
      (p : (A × K) →* G) (m : N ≃ₗ⁅ℝ⁆ S),
    let dp := LieGroups.groupHomDifferentialValue (E := Z × F) (F := E) p
    ContMDiff 𝓘(ℝ, Z × F) 𝓘(ℝ, E) ∞ p →
    IsCompl Z S → LieAlgebra.radical ℝ S = ⊥ →
    (∀ v : GroupLieAlgebra 𝓘(ℝ, Z × F) (A × K),
      dp v =
        (VectorGroup.tangentCoordinatesValue (1 : A)
          (LieGroups.groupHomDifferentialValue (MonoidHom.fst A K) v) : Z).val +
        (m (LieGroups.groupHomDifferentialValue (MonoidHom.snd A K) v)).val) →
    ∀ (T : Subgroup G) (TK : Subgroup K)
      (hT : TorusDefs.IsMaximalTorusValue T) (_ : TorusDefs.IsMaximalTorusValue TK),
    (∀ v : N, v ∈ directionsValue TK ↔ (m v : L) ∈ directionsValue T) →
    let U := (⊤ : Subgroup A).prod TK
    T.comap p = U → IsConnected (U : Set (A × K)) →
    Set.BijOn dp (directionsValue (E := Z × F) U) (directionsValue (E := E) T) →
    ∃ (g : TorusChart (W := E) T)
      (B : IntegralRootDatum (g.lattice hT))
      (b : IntegralRootDatum.Realification (g.lattice hT) ≃ₗ[ℝ] g.model)
      (f : Multiplicative g.model →* U),
      let Λ := g.lattice hT
      let Q := IntegralDatumSpecs.corootLatticeValue B
      g.HasNormalized hT B b ∧
      (∀ X : g.model, X ∈ Λ ↔ g.IsPeriod X) ∧
      (∀ (X : g.model) (v : GroupLieAlgebra 𝓘(ℝ, Z × F) (A × K)),
        v ∈ directionsValue (E := Z × F) U → dp v = (g.coordinates X : L) →
        (f (Multiplicative.ofAdd X) : A × K) = expValue (E := Z × F) v) ∧
      Function.Surjective f ∧
      (∀ X : g.model, p (f (Multiplicative.ofAdd X) : A × K) = 1 ↔ X ∈ Λ) ∧
      (∀ X : g.model, f (Multiplicative.ofAdd X) = 1 ↔
        X ∈ Submodule.span ℤ ((↑) '' B.coroots : Set g.model)) ∧
      ∃ φ : (Multiplicative Λ ⧸ Q.toAddSubgroup.toSubgroup) ≃* p.ker,
        ∀ X : Λ, (φ (QuotientGroup.mk (Multiplicative.ofAdd X)) : A × K) =
          (f (Multiplicative.ofAdd (X : g.model)) : A × K)

end Specs.GeoEleven.D02.CompactCoverKernel
