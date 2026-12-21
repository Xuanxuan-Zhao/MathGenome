import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.MarkedUniqueness
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CoverDescent

open scoped ContDiff Manifold

namespace Specs.GeoEleven.MarkedQuotients

open MarkedIntegration LieGroups

section

variable {E L B A : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group L] [TopologicalSpace L] [ChartedSpace E L] [LieGroup 𝓘(ℝ, E) ∞ L]
  [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A]
  (mL : LieGroupMarkingValue E L A) (Γ : Subgroup L) [Γ.Normal]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [ChartedSpace B (L ⧸ Γ)] [LieGroup 𝓘(ℝ, B) ∞ (L ⧸ Γ)]

/-- The quotient carries the marking obtained by composing the marking upstairs
with the inverse of the projection's identity differential. -/
def IsMarkedQuotientValue (mQ : LieGroupMarkingValue B (L ⧸ Γ) A) : Prop :=
  let q := QuotientGroup.mk' Γ
  IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ q ∧
  GeoElevenSpecs.D02.BasedCover q (1 : L) (1 : L ⧸ Γ) ∧
  ∀ v : GroupLieAlgebra 𝓘(ℝ, E) L,
    mQ (groupHomDifferentialValue q v) = mL v

end


/-- Every discrete central subgroup gives a connected marked integration. -/
def exists_markedQuotientType : Prop :=
  ∀ {E L A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group L] [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
    [ChartedSpace E L] [IsManifold 𝓘(ℝ, E) ∞ L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [SimplyConnectedSpace L]
    [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A]
    (mL : LieGroupMarkingValue E L A)
    (Γ : Subgroup L) (hc : Γ ≤ Subgroup.center L), IsDiscrete (Γ : Set L) →
    letI := Γ.normal_of_le_center hc
    T2Space (L ⧸ Γ) ∧ SecondCountableTopology (L ⧸ Γ) ∧ ConnectedSpace (L ⧸ Γ) ∧
    ∃ (B : Submodule ℝ E) (charts : ChartedSpace B (L ⧸ Γ)),
      letI := charts
      IsManifold 𝓘(ℝ, B) ∞ (L ⧸ Γ) ∧
      ∃ law : LieGroup 𝓘(ℝ, B) ∞ (L ⧸ Γ),
        letI := law
        ∃ mQ : LieGroupMarkingValue B (L ⧸ Γ) A, IsMarkedQuotientValue mL Γ mQ

/-- Every connected marked integration of the same algebra is a marked quotient. -/
def exists_iso_markedQuotientType : Prop :=
  ∀ {E L A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group L] [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
    [ChartedSpace E L] [IsManifold 𝓘(ℝ, E) ∞ L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [SimplyConnectedSpace L]
    [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A]
    (mL : LieGroupMarkingValue E L A)
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace F G] [IsManifold 𝓘(ℝ, F) ∞ G] [LieGroup 𝓘(ℝ, F) ∞ G]
    [ConnectedSpace G] (mG : LieGroupMarkingValue F G A),
  ∃ (Γ : Subgroup L) (hc : Γ ≤ Subgroup.center L), IsDiscrete (Γ : Set L) ∧
    letI := Γ.normal_of_le_center hc
    T2Space (L ⧸ Γ) ∧ SecondCountableTopology (L ⧸ Γ) ∧ ConnectedSpace (L ⧸ Γ) ∧
    ∃ (B : Submodule ℝ E) (charts : ChartedSpace B (L ⧸ Γ)),
      letI := charts
      IsManifold 𝓘(ℝ, B) ∞ (L ⧸ Γ) ∧
      ∃ law : LieGroup 𝓘(ℝ, B) ∞ (L ⧸ Γ),
        letI := law
        ∃ mQ : LieGroupMarkingValue B (L ⧸ Γ) A,
          IsMarkedQuotientValue mL Γ mQ ∧ Nonempty (MarkedGroupIsoValue mQ mG)

/-- The subgroup of the fixed simply connected integration is determined by the
marking-preserving isomorphism class of its quotient. -/
def markedQuotient_iso_iffType : Prop :=
  ∀ {E L A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group L] [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
    [ChartedSpace E L] [IsManifold 𝓘(ℝ, E) ∞ L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [SimplyConnectedSpace L]
    [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A]
    (mL : LieGroupMarkingValue E L A)
    (Γ Δ : Subgroup L) [Γ.Normal] [Δ.Normal]
    {B C : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    [T2Space (L ⧸ Γ)] [SecondCountableTopology (L ⧸ Γ)]
    [ChartedSpace B (L ⧸ Γ)] [IsManifold 𝓘(ℝ, B) ∞ (L ⧸ Γ)]
    [LieGroup 𝓘(ℝ, B) ∞ (L ⧸ Γ)]
    [T2Space (L ⧸ Δ)] [SecondCountableTopology (L ⧸ Δ)]
    [ChartedSpace C (L ⧸ Δ)] [IsManifold 𝓘(ℝ, C) ∞ (L ⧸ Δ)]
    [LieGroup 𝓘(ℝ, C) ∞ (L ⧸ Δ)]
    (mΓ : LieGroupMarkingValue B (L ⧸ Γ) A) (mΔ : LieGroupMarkingValue C (L ⧸ Δ) A),
  IsMarkedQuotientValue mL Γ mΓ → IsMarkedQuotientValue mL Δ mΔ →
    (Nonempty (MarkedGroupIsoValue mΓ mΔ) ↔ Γ = Δ)

end Specs.GeoEleven.MarkedQuotients
