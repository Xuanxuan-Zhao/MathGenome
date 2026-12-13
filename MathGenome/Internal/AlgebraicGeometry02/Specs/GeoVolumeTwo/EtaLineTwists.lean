import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Serre
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.LineMaps
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CohBase

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open Specs.SchemeFoundations.CoherentBaseChange (fiberCohomology)
universe u
namespace Specs.GeoVolumeTwo.EtaLineTwists
open _root_.GeoVolumeTwo

def geometry : Prop :=
  ∀ (K : Type u) [Field K],
    let P := projectiveSpace (Spec (CommRingCat.of K)) 1
    ∀ (C : StandardCharts (Spec (CommRingCat.of K)) 1) (q : Tuple P.left 1),
      IsUniversal C q → HasChartCoordinates C q (𝟙 P) →
      ∃ _ : CompactSpace P.left, ClassicallyProjective P.hom ∧ IsAmple q.line ∧
        ∀ E : P.left.Modules, IsFiniteLocallyFree E →
          IsCoherent E ∧ ∀ n : ℕ, IsFiniteLocallyFree (tensor E (intPower q.line.val (.ofNat n)))

def specialZero : Prop :=
  ∀ (K : Type u) [Field K],
    let P := projectiveSpace (Spec (CommRingCat.of K)) 1
    ∀ E : P.left.Modules, IsFiniteLocallyFree E →
      IsZero ((cohomology ⊤ 1).obj E) →
      IsZero (fiberCohomology P.hom E 1 ⟨IsLocalRing.maximalIdeal K, inferInstance⟩)

end Specs.GeoVolumeTwo.EtaLineTwists
