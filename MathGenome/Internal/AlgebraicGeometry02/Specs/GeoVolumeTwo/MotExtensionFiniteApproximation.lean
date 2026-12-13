import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCompactSmash
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaFreeReduction

open CategoryTheory
universe u
namespace GeoVolumeTwo.Mot.ExtensionFiniteApproximation
open Motivic Pointed CompactSmash MotYonedaFree

def Expected.preservation : Prop :=
  ∀ (k : Type u) [Field k] (M : Model k) (p : Construction M), Result p →
    ∀ D : SSet.{u+1}, Presentable.{u+1,u} D →
    ∀ F : category p ⟶ D, CompactGeneration.PreservesFiltered F →
    (∀ K : SSet.{u+1}, Small.{u} K.N →
      ∀ (g : K ⟶ (fullPart (category p) (Compact.{u+1,u}) : SSet)) c,
        IsColimit (g ≫ (fullPart (category p) (Compact.{u+1,u})).ι) c →
        ∃ d, Diagram.imageCocone F (g ≫ (fullPart (category p) (Compact.{u+1,u})).ι) c d ∧
          IsColimit _ d) →
    ∀ K : SSet.{u+1}, Filtered.Below Cardinal.aleph0.{u} K →
      ∀ (f : K ⟶ category p) c, IsColimit f c →
        ∃ d, Diagram.imageCocone F f c d ∧ IsColimit _ d

end GeoVolumeTwo.Mot.ExtensionFiniteApproximation
