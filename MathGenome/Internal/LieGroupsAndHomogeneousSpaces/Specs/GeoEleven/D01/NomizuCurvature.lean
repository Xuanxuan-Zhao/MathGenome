import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.NomizuBijection

open Function
open scoped ContDiff Manifold

namespace Specs.GeoEleven.NomizuCurvature

open ReductiveDefs NomizuConstruction NomizuBijection AffineDefs ConnectionDifference TensorFields

/-- The torsion and curvature of the connection corresponding to a Nomizu map,
evaluated at the identity coset in the reductive complement. Curvature is
evaluated on its third input to express the endomorphism identity pointwise. -/
def nomizuCurvatureType.{u,v} : Prop :=
  ∀ {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (H : Subgroup G) (P : ReductivePresentationValue (E := E) H),
    T2Space (G ⧸ H) ∧ SecondCountableTopology (G ⧸ H) ∧
    ∃ (B : Submodule ℝ E) (c : ChartedSpace B (G ⧸ H)),
      letI := c
      ∃ m : IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H),
        letI := m
        let I := 𝓘(ℝ, E)
        let J := 𝓘(ℝ, B)
        let π : G → G ⧸ H := QuotientGroup.mk
        let o := π 1
        GeoEleven.SmoothSubmersion I J π ∧
        ∃ (hs : SmoothActions.SmoothLeftActionValue (E := E) (G := G) (M := G ⧸ H) J)
          (hb : ∀ g : G, Bijective
            ((frameValue (E := E) (H := H) (B := B) g).toLinearMap.comp P.m.subtype))
          (e : P.m ≃ₗ[ℝ] TangentSpace J o),
          (∀ x : P.m, e x = mfderiv I J π (1 : G) x.val) ∧
          ∃ correspondence :
            {α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m // EquivariantValue P α} ≃
            {A : AffineConnectionValue (M := G ⧸ H) J //
              InvariantAffineConnectionValue (leftActionValue hs) A},
            (∀ α, RealizesValue P α.val hs hb (correspondence α).val) ∧
            (∀ (A : {A : AffineConnectionValue (M := G ⧸ H) J //
                InvariantAffineConnectionValue (leftActionValue hs) A})
              (T : SmoothTensorFieldValue 1 2 B (G ⧸ H)),
              RepresentsDifferenceValue A.val (correspondence (zeroParameter P)).val T.val →
              ∀ x y : P.m, e ((correspondence.symm A).val x y) =
                contractValue (V := TangentSpace J o) (T.val o) (e x) (e y)) ∧
            ∀ (α : {α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m // EquivariantValue P α}),
              let A := (correspondence α).val
              (∀ (x y : P.m) (X Y : SmoothVectorFieldValue (M := G ⧸ H) J),
                X o = e x → Y o = e y →
                affineTorsionValue A X Y o = e (α.val x y - α.val y x - bracketMValue P x y)) ∧
              (∀ (x y z : P.m) (X Y Z : SmoothVectorFieldValue (M := G ⧸ H) J),
                X o = e x → Y o = e y → Z o = e z →
                ((e.symm (affineCurvatureValue A X Y Z o) : P.m) : GroupLieAlgebra I G) =
                  (α.val x (α.val y z) : GroupLieAlgebra I G) -
                  (α.val y (α.val x z) : GroupLieAlgebra I G) -
                  (α.val (bracketMValue P x y) z : GroupLieAlgebra I G) -
                  InfinitesimalAdjoint.adValue (E := E) (G := G) (bracketHValue P x y) z)

end Specs.GeoEleven.NomizuCurvature
