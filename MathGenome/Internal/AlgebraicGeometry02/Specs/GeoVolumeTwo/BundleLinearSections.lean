import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.LineMaps

open AlgebraicGeometry CategoryTheory Opposite GeoVolumeTwo
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)

universe u
namespace Specs.GeoVolumeTwo.BundleLinearSections

def linearSections : Prop :=
  ∀ (S : Scheme.{u}) (n : ℕ) (P : Over S) (C : StandardCharts S n)
    (e : P ≅ projectiveSpace S n) (v : Tuple (projectiveSpace S n).left n)
    (t : Tuple P.left n), IsUniversal C v → IsPulledBack e.hom.left v t →
    HasChartCoordinates C t e.hom →
    ∀ f : SheafOfModules.free (R := S.ringCatSheaf) (ULift.{u} (Fin (n+1))) ⟶
      (Scheme.Modules.pushforward P.hom).obj t.line.val,
      (∀ i, (((Scheme.Modules.pushforward P.hom).obj t.line.val).freeHomEquiv f
        (ULift.up i)).val (op ⊤) = t.sectionAt i) → IsIso f

end Specs.GeoVolumeTwo.BundleLinearSections
