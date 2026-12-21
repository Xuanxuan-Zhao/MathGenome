import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedWeylGeneration

open Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.D01.ChamberFundamental

open CartanData AutomorphismLie RestrictedRootDefs RestrictedWeyl
open GeoEleven.D01.MirrorChambers

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete

set_option backward.isDefEq.respectTransparency false
set_option linter.overlappingInstances false

/-- Every restricted Weyl orbit meets the closure of every chamber in exactly one point. -/
def chamberFundamentalType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G],
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ (d : Data L), (Subgroup.center G : Set G).Finite →
    ∀ (A : G →* identityComponentValue L),
      (∀ g (x : L), (A g).val.val x = Adjoint.adjointLinearValue (E := E) g x) →
    ∀ (a : Submodule ℝ L), isMaximalAbelianValue L d a →
      letI := CartanData.normedAddCommGroup d
      letI := CartanData.innerProductSpace d
      let ρ := cartanActionValue d A
      let act := actionValue ρ a
      let forms : restrictedRootsValue L a → (a →ₗ[ℝ] ℝ) := Subtype.val
      let regular := regularSet forms
      ∀ x ∈ regular, ∀ y : a,
        ∃! z : a, z ∈ closure (connectedComponentIn regular x) ∧
          ∃ w : WeylGroupValue ρ a, act w y = z

end Specs.GeoEleven.D01.ChamberFundamental
