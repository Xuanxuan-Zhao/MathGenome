import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedWeyl
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ClosedDirections

/-! Finiteness and the action of the restricted Weyl group in D01.11. -/

open scoped ContDiff Manifold

namespace Specs.GeoEleven.D01.RestrictedWeylFinite

open RestrictedWeyl RestrictedRootDefs CartanData AutomorphismLie

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.overlappingInstances false

section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G]

local notation "L" => GroupLieAlgebra 𝓘(ℝ, E) G

/-- For the Cartan subgroup, the setwise and pointwise stabilizers are closed
and have the same embedded Lie algebra, expressed by their ambient exponential
directions. The quotient acts faithfully, preserves the Killing form on the
given subspace, and carries each weight space onto the transformed weight
space, preserving the nonzero weights and their multiplicities. -/
def restrictedWeylFiniteConclusion : Prop :=
    letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ (d : Data L), (Subgroup.center G : Set G).Finite →
    ∀ (A : G →* identityComponentValue L),
      (∀ g (x : L), (A g).val.val x = Adjoint.adjointLinearValue (E := E) g x) →
    ∀ (a : Submodule ℝ L), isMaximalAbelianValue L d a →
      let K := cartanSubgroupValue d A
      let ρ := cartanActionValue d A
      let N := normalizerValue ρ a
      let Z := centralizerValue ρ a
      IsClosed (N : Set K) ∧ IsClosed (Z : Set K) ∧
      ClosedDirections.directionsValue (E := E) (N.map K.subtype) =
        ClosedDirections.directionsValue (E := E) (Z.map K.subtype) ∧
      Finite (WeylGroupValue ρ a) ∧
      Function.Injective (actionValue ρ a) ∧
      (∀ (w : WeylGroupValue ρ a) (x y : a),
        killingFormValue L (actionValue ρ a w x : L) (actionValue ρ a w y : L) =
          killingFormValue L (x : L) (y : L)) ∧
      (∀ (w : WeylGroupValue ρ a) (χ : a →ₗ[ℝ] ℝ),
        let ψ := dualActionValue ρ a w χ
        (ψ ∈ restrictedRootsValue L a ↔ χ ∈ restrictedRootsValue L a) ∧
        Module.finrank ℝ (rootSpaceValue L a ψ) = Module.finrank ℝ (rootSpaceValue L a χ))

end

def restrictedWeylFiniteType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G], restrictedWeylFiniteConclusion (E := E) (G := G)

end Specs.GeoEleven.D01.RestrictedWeylFinite
