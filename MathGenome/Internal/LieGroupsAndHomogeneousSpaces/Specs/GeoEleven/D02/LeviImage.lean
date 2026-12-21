import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CoverDefinitions
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.ImmersedSubgroup
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic

open scoped ContDiff Manifold Pointwise

namespace Specs.GeoEleven.D02.LeviImage

open _root_.GeoEleven (SmoothEmbedding)
open _root_.Specs.GeoEleven

/-- Descent of the Levi factor of a supplied splitting of the universal cover.
The quotient has its quotient topology from the simply connected Levi factor. -/
def leviImageType : Prop :=
  ∀ {E U G F S : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group U] [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
    [ChartedSpace E U] [IsManifold 𝓘(ℝ, E) ∞ U] [LieGroup 𝓘(ℝ, E) ∞ U]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group S] [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace F S] [IsManifold 𝓘(ℝ, F) ∞ S] [LieGroup 𝓘(ℝ, F) ∞ S]
    [SimplyConnectedSpace S],
    let I := 𝓘(ℝ, E)
    let J := 𝓘(ℝ, F)
    letI := TangentLie.tangentLieRingValue (E := E) (G := U)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := U)
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    letI := TangentLie.tangentLieRingValue (E := F) (G := S)
    letI := TangentLie.tangentLieAlgebraValue (E := F) (G := S)
    ∀ (π : U →* G) (p : U →* S) (i : S →* U)
      (L : LieSubalgebra ℝ (GroupLieAlgebra I G))
      (D : GroupLieAlgebra I U ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
      (m : GroupLieAlgebra J S ≃ₗ⁅ℝ⁆ L),
      _root_.GeoElevenSpecs.D02.BasedUniversalCover π 1 1 →
      IsLocalDiffeomorph I I ∞ π →
      DiscreteTopology π.ker →
      π.ker ≤ Subgroup.center U →
      Function.RightInverse i p →
      SmoothEmbedding J I (i : S → U) →
      (∀ v, D v = LieGroups.groupHomDifferentialValue π v) →
      (∀ v, D (LieGroups.groupHomDifferentialValue i v) = (m v : GroupLieAlgebra I G)) →
      let f := π.comp i
      let K := π.ker.comap i
      let Q := S ⧸ K
      let q : S →* Q := QuotientGroup.mk' K
      let RG := p.ker.map π
      let SG := f.range
      let Δ := π.ker.map p
      (RG : Set G) * (SG : Set G) = Set.univ ∧
      RG ⊓ SG = Δ.map f ∧
      ∃ (_ : T2Space Q) (_ : SecondCountableTopology Q) (_ : ConnectedSpace Q)
        (B : Submodule ℝ F) (_ : ChartedSpace B Q)
        (_ : IsManifold 𝓘(ℝ, B) ∞ Q) (_ : LieGroup 𝓘(ℝ, B) ∞ Q),
        IsLocalDiffeomorph J 𝓘(ℝ, B) ∞ (q : S → Q) ∧
        ∃ j : ImmersedSubgroup.Inclusion B Q E G,
          j.inclusion.comp q = f ∧
          j.inclusion.range = SG ∧
          (RG ⊓ SG).comap j.inclusion ≤ Subgroup.center Q ∧
          ImmersedSubgroup.algebraImageValue j = L.toSubmodule ∧
          ∀ {A H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
            [FiniteDimensional ℝ A] [Group H] [TopologicalSpace H] [T2Space H]
            [SecondCountableTopology H] [ConnectedSpace H] [ChartedSpace A H]
            [IsManifold 𝓘(ℝ, A) ∞ H] [LieGroup 𝓘(ℝ, A) ∞ H]
            (k : ImmersedSubgroup.Inclusion A H E G),
            ImmersedSubgroup.algebraImageValue k = L.toSubmodule →
            ∃! φ : LieGroups.SmoothGroupIsoValue (E := B) (F := A) Q H,
              k.inclusion.comp φ.val.toMonoidHom = j.inclusion
end Specs.GeoEleven.D02.LeviImage
