import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanDoubleCosets
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.MaximalCompact

open Set DoubleCoset
open scoped ContDiff Manifold

namespace Specs.GeoEleven.D01.CartanChamberTheorem

open AutomorphismLie CartanData RestrictedRootDefs RestrictedWeyl
open _root_.GeoEleven.D01.MirrorChambers

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete

set_option backward.isDefEq.respectTransparency false

/-- D01.13 for the Cartan subgroup defined by the adjoint representation.
The orthogonal Weyl action is expressed by preservation of the Killing form
and equality of the two images in the linear automorphism group. A regular
point indexes the chamber containing it. -/
def cartanChamberTheoremType.{u,v} : Prop :=
  ∀ {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [ConnectedSpace G],
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    let exp := Exponential.expValue (E := E) (G := G)
    ∀ (d : Data L), (Subgroup.center G : Set G).Finite →
    ∃ A : G →* identityComponentValue L,
      (∀ g (X : L), (A g).val.val X = Adjoint.adjointLinearValue (E := E) g X) ∧
      let K := cartanSubgroupValue d A
      MaximalCompact.IsMaximalCompact K ∧
      (∀ Q : Subgroup G, IsCompact (Q : Set G) →
        ∃ g : G, Q.map (MulAut.conj g⁻¹).toMonoidHom ≤ K) ∧
      (∀ Q : Subgroup G, MaximalCompact.IsMaximalCompact Q →
        ∃ g : G, Q.map (MulAut.conj g⁻¹).toMonoidHom = K) ∧
      (pValue L d = ⊥ → K = ⊤) ∧
      ∀ (a : Submodule ℝ L), isMaximalAbelianValue L d a →
        letI := CartanData.normedAddCommGroup d
        letI := CartanData.innerProductSpace d
        let ρ := cartanActionValue d A
        let act := actionValue ρ a
        let forms : restrictedRootsValue L a → (a →ₗ[ℝ] ℝ) := Subtype.val
        let regular := regularSet forms
        Function.Injective act ∧
        (∀ (w : WeylGroupValue ρ a) (x y : a),
          killingFormValue L (act w x : L) (act w y : L) =
            killingFormValue L (x : L) (y : L)) ∧
        act.range = Subgroup.closure (Set.range fun i => (forms i).ker.reflection.toLinearEquiv) ∧
        ∀ x ∈ regular,
          let C := closure (connectedComponentIn regular x)
          let expA := fun H : a => exp H.val
          (∀ g : G,
            (∃! q : G, q ∈ doubleCoset g (K : Set G) K ∧ q ∈ expA '' C) ∧
            (∃! H : a, H ∈ C ∧ ∃ k₁ k₂ : K, g = (k₁ : G) * expA H * (k₂ : G))) ∧
          (pValue L d = ⊥ → C = {0})

end Specs.GeoEleven.D01.CartanChamberTheorem
