import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotLocal
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotFiltered
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotGerms

open CategoryTheory MonoidalClosed
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotCoherentDetection
open MotSite Mot Mot.Motivic Mot.Relations

def Expected.detection : Prop :=
  ∀ (k : Type u) [Field k] (M : Model k)
    (Q : ∀ (X : Site k) (x : (obj X).left),
      Mapping (nerve (MotGerms.Neighborhood x)).op Spaces.{u} ⟶ Spaces.{u}),
    (∀ X x, Mot.Filtered.ColimitFunctor _ _ (Q X x)) →
    ∀ a : Arrow (P k), Local (maps M.empty ∪ maps M.squares) ((P k).δ 1 a) →
      Local (maps M.empty ∪ maps M.squares) ((P k).δ 0 a) →
      (∀ X x, Inverts {a}
        ((pre (SSet.opFunctor.map (nerveMap (MotGerms.forgetN x)))).app Spaces.{u} ≫ Q X x)) →
      IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' a))
end GeoVolumeTwo.MotCoherentDetection
