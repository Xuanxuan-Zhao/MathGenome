import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.QuotientLie
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Covering.Basic

open Function Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.DiscreteQuotient

open _root_.GeoEleven

/-- The canonical coset projection by a discrete central subgroup is a smooth
covering homomorphism and a local diffeomorphism, inducing a Lie algebra
equivalence at the identity. -/
def discreteCentralQuotientType : Prop :=
  ∀ {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group L] [TopologicalSpace L] [T2Space L]
    [SecondCountableTopology L] [ConnectedSpace L] [ChartedSpace E L]
    [IsManifold 𝓘(ℝ, E) ∞ L] [LieGroup 𝓘(ℝ, E) ∞ L]
    (Γ : Subgroup L) (hcentral : Γ ≤ Subgroup.center L),
    IsDiscrete (Γ : Set L) →
    letI := Γ.normal_of_le_center hcentral
    let Q := L ⧸ Γ
    let p : L →* Q := QuotientGroup.mk' Γ
    IsClosed (Γ : Set L) ∧
    T2Space Q ∧ SecondCountableTopology Q ∧
    ∃ (B : Submodule ℝ E) (c : ChartedSpace B Q),
      letI := c
      ∃ (mQ : IsManifold 𝓘(ℝ, B) ∞ Q) (lQ : LieGroup 𝓘(ℝ, B) ∞ Q),
      letI := mQ
      letI := lQ
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ (p : L → Q) ∧
      IsCoveringMap (p : L → Q) ∧ Surjective p ∧
      IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ (p : L → Q) ∧
      letI := TangentLie.tangentLieRingValue (E := E) (G := L)
      letI := TangentLie.tangentLieAlgebraValue (E := E) (G := L)
      letI := TangentLie.tangentLieRingValue (E := B) (G := Q)
      letI := TangentLie.tangentLieAlgebraValue (E := B) (G := Q)
      ∃ d : GroupLieAlgebra 𝓘(ℝ, E) L ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, B) Q,
        ∀ v, d v = LieGroups.groupHomDifferentialValue p v

end Specs.GeoEleven.DiscreteQuotient
