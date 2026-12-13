import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EllipticData

open AlgebraicGeometry CategoryTheory
open GeoVolumeTwo.Elliptic GeoVolumeTwo.Elliptic.Object
universe u

namespace Specs.GeoVolumeTwo.EllipticOpenDescent

def effective : Prop :=
  ∀ {T P : Over base.{u}} (f : P ⟶ T),
    (∀ t : T.left, ∃ O : T.left.Opens, t ∈ O ∧
      ∃ s : Over.mk (O.ι ≫ T.hom) ⟶ P, s ≫ f = Over.homMk O.ι rfl) →
    ∀ (y : Object P)
    (d : ∀ (V : Over base) (p q : V ⟶ P), p ≫ f = q ≫ f →
      Arrow (pull p y) (pull q y)),
    (∀ V p q e (W : Over base) (k : W ⟶ V),
      HEq ((d V p q e).pre k) (d W (k ≫ p) (k ≫ q) (by simp [e]))) →
    (∀ V p q r (e : p ≫ f = q ≫ f) (e' : q ≫ f = r ≫ f),
      (d V p q e).trans (d V q r e') = d V p r (e.trans e')) →
    ∃ (x : Object T) (a : Arrow (pull f x) y),
      ∀ V p q e, HEq ((a.pre p).trans (d V p q e)) (a.pre q)

end Specs.GeoVolumeTwo.EllipticOpenDescent
