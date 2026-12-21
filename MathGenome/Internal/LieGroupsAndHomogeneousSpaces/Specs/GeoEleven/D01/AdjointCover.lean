import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.AutomorphismLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.LieCoverCriterion
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.SemisimpleAlgebra
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Adjoint
import Mathlib.Topology.Maps.Proper.Basic

open scoped ContDiff Manifold
open Set

noncomputable section

namespace Specs.GeoEleven.AdjointCover

set_option backward.isDefEq.respectTransparency false

attribute [local instance] AutomorphismLie.coordinateNorm
  AutomorphismLie.coordinateNormedSpace AutomorphismLie.endComplete

section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "L" => GroupLieAlgebra I G
local notation "R" => AutomorphismLie.End L
local notation "H" => AutomorphismLie.identityComponentValue L

/-- The identity component has its embedded Lie group structure. Its inclusion
identifies the identity differential of the cover with the infinitesimal adjoint. -/
def adjointCoverConclusion [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
    [IsManifold 𝓘(ℝ, E) ∞ G] : Prop :=
    letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
    letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    LieAlgebra.radical ℝ L = ⊥ → (Subgroup.center G : Set G).Finite →
    ∃ A : Submodule ℝ R, ∃ c : ChartedSpace A H,
      let J := 𝓘(ℝ, A)
      letI := c
      ∃ (m : IsManifold J ∞ H) (h : LieGroup J ∞ H),
        letI := m
        letI := h
        letI := TangentLie.tangentLieRingValue (E := A) (G := H)
        letI := TangentLie.tangentLieAlgebraValue (E := A) (G := H)
        _root_.GeoEleven.SmoothEmbedding J 𝓘(ℝ, R) (Subgroup.subtype H : H → Rˣ) ∧
        ∃ e : GroupLieAlgebra J H ≃ₗ⁅ℝ⁆ LieDerivation ℝ L L,
          (∀ v (x : L), e v x =
            (show R from mfderiv J 𝓘(ℝ, R) (fun a : H => (a.val : R)) 1 v) x) ∧
          ∃ f : G →* H,
            (∀ (g : G) (x : L), (f g).val.val x =
              (show L from Adjoint.adjointLinearValue (E := E) g (show E from x))) ∧
            Function.Surjective f ∧
            ContMDiff I J ∞ f ∧ IsLocalDiffeomorph I J ∞ f ∧
            IsCoveringMap f ∧ f.ker = Subgroup.center G ∧
            (∀ a : H, (f ⁻¹' {a}).Finite) ∧ IsProperMap f ∧
            (∀ X : L, e (LieGroups.groupHomDifferentialValue f X) = LieDerivation.ad ℝ L X)

end

/-- For a connected real semisimple Lie group with finite center, the adjoint action
is a proper finite covering of the identity component of its automorphism group. -/
def adjointCoverType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G], adjointCoverConclusion (E := E) (G := G)

end Specs.GeoEleven.AdjointCover
