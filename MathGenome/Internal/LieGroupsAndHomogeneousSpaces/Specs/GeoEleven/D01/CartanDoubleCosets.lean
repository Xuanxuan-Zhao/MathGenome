import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ChamberFundamental
import Mathlib.GroupTheory.DoubleCoset

open scoped ContDiff Manifold

namespace Specs.GeoEleven.D01.CartanDoubleCosets

open CartanData AutomorphismLie RestrictedRootDefs RestrictedWeyl
open _root_.GeoEleven.D01.MirrorChambers
open DoubleCoset Set

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete
set_option backward.isDefEq.respectTransparency false
set_option linter.overlappingInstances false

/-- The polar double-coset criterion and the unique closed-chamber representative
in D01.13. Chambers are indexed by any point of the corresponding component. -/
def cartanDoubleCosetsType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G],
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    let exp := Exponential.expValue (E := E) (G := G)
    ∀ (d : Data L), (Subgroup.center G : Set G).Finite →
    ∀ (A : G →* identityComponentValue L),
      (∀ g (X : L), (A g).val.val X = Adjoint.adjointLinearValue (E := E) g X) →
      let K := cartanSubgroupValue d A
      let P := pValue L d
      (∀ X Y : P, exp Y.val ∈ doubleCoset (exp X.val) (K : Set G) K ↔
        ∃ k : K, cartanActionValue d A k X.val = Y.val) ∧
      (P = ⊥ → K = ⊤) ∧
      ∀ (a : Submodule ℝ L), isMaximalAbelianValue L d a →
        letI := CartanData.normedAddCommGroup d
        letI := CartanData.innerProductSpace d
        let regular := regularSet (fun χ : restrictedRootsValue L a => χ.val)
        ∀ x ∈ regular,
          let C := closure (connectedComponentIn regular x)
          let expA := fun H : a => exp H.val
          (∀ g : G,
            (∃! q : G, q ∈ doubleCoset g (K : Set G) K ∧ q ∈ expA '' C) ∧
            (∃! H : a, H ∈ C ∧ ∃ k₁ k₂ : K, g = (k₁ : G) * expA H * (k₂ : G))) ∧
          (P = ⊥ → C = {0})

end Specs.GeoEleven.D01.CartanDoubleCosets
