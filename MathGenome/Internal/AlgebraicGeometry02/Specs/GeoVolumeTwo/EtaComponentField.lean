import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Local
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Geometrically.Connected

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeoVolumeTwo
universe u

namespace Specs.GeoVolumeTwo.EtaComponentField

/-- ETA-A11, the component of the rational section, including its formation
under arbitrary extensions of the ground field. -/
def component : Prop :=
  ∀ {k : Type u} [Field k] (X : SchemeOverRing k) [IsAffine X.left]
    [Smooth X.hom] (s : Spec (.of k) ⟶ X.left), s ≫ X.hom = 𝟙 _ →
    ∃ U : X.left.Opens,
      (U : Set X.left) = connectedComponent (s (IsLocalRing.closedPoint k)) ∧
      IsClosed (U : Set X.left) ∧
      GeometricallyConnected (U.ι ≫ X.hom) ∧
      GeometricallyIntegral (U.ι ≫ X.hom) ∧
      ∀ (K : Type u) [Field K] [Algebra k K],
        let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
        ∀ y : ↥(pullback X.hom g),
          pullback.fst X.hom g y = s (IsLocalRing.closedPoint k) →
          connectedComponent y = (pullback.fst X.hom g) ⁻¹' (U : Set X.left)

end Specs.GeoVolumeTwo.EtaComponentField
