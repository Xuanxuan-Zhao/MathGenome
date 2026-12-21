import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedWeyl

/-! Triviality of the stabilizer of a restricted-regular element in D01.13. -/

open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false

namespace Specs.GeoEleven.D01.RestrictedRegularFree

open AutomorphismLie RestrictedRootDefs RestrictedWeyl

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete

universe u v

/-- For the Cartan compact subgroup, a restricted Weyl element fixing a
restricted-regular vector is the identity in the Weyl quotient. -/
def RestrictedRegularFreeType : Prop :=
  ∀ {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [ConnectedSpace G],
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ (d : CartanData.Data L), (Subgroup.center G : Set G).Finite →
    ∀ A : G →* identityComponentValue L,
      (∀ g (x : L), (A g).val.val x =
        (show L from Adjoint.adjointLinearValue (E := E) g (show E from x))) →
      ∀ a : Submodule ℝ L, isMaximalAbelianValue L d a →
      ∀ H : a, isRegularValue L a H →
        let ρ := cartanActionValue d A
        ∀ w : WeylGroupValue ρ a, actionValue ρ a w H = H → w = 1

end Specs.GeoEleven.D01.RestrictedRegularFree
