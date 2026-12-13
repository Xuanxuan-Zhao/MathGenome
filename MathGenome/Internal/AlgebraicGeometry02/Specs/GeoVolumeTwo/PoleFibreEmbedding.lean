import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.VeryAmpleSectionCriterion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeoVolumeTwo
open SchemeFoundations.LineBundleSpecs (IsLineBundle)
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open Specs.SchemeFoundations.RepresentableProjectivePoints

universe u
namespace Specs.GeoVolumeTwo.PoleFibreEmbedding

def closedOnFibre : Prop :=
  ∀ {B X : Scheme.{u}} (p : X ⟶ B) [IsProper p] (C : StandardCharts B 2)
    (v : Tuple X 2) (i : Over.mk p ⟶ GeoVolumeTwo.projectiveSpace B 2),
    HasChartCoordinates C (T := Over.mk p) v i →
    ∀ {K : Type u} [Field K] [IsAlgClosed K] (g : Spec (CommRingCat.of K) ⟶ B),
    let a := pullback.fst p g
    let q := pullback.snd p g
    ∀ h : IsLineBundle ((Scheme.Modules.pullback a).obj v.line.val),
    Specs.SchemeFoundations.VeryAmpleDegreeOnCurves.IsVeryAmple q ⟨_, h⟩ →
    Function.Bijective (fun c : Fin 3 → Γ(Spec (CommRingCat.of K), ⊤) =>
      ∑ j, q.appTop (c j) • (show Γ((Scheme.Modules.pullback a).obj v.line.val, ⊤) from
        pullSection a (v.sectionAt j))) →
    IsClosedImmersion ((GeoVolumeTwo.baseChange g).map i).left

end Specs.GeoVolumeTwo.PoleFibreEmbedding
