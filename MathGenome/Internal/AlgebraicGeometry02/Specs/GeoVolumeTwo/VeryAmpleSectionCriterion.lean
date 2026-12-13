import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CurveRR
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.LineMaps

open AlgebraicGeometry CategoryTheory
open SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.VeryAmpleDegreeOnCurves

universe u
namespace Specs.GeoVolumeTwo.VeryAmpleSectionCriterion

def closedOfSurjective : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (r : Y ⟶ Spec (CommRingCat.of k))
    [IsProper p] [IsSeparated r] (f : X ⟶ Y), f ≫ r = p →
    ∀ (N : LineBundle Y) (L : LineBundle X)
      (e : (Scheme.Modules.pullback f).obj N.val ≅ L.val),
    IsVeryAmple p L →
    Function.Surjective (fun t : Γ(N.val, ⊤) => e.hom.app ⊤ (pullSection f t)) →
    IsClosedImmersion f

end Specs.GeoVolumeTwo.VeryAmpleSectionCriterion
