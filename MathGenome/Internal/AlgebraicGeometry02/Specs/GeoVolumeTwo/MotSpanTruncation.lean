import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSpanEdges
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSpanRealization

open CategoryTheory SSet
noncomputable section
universe u
namespace GeoVolumeTwo.MotSpanTruncation
open Mot Mot.Motivic MotSpanEdges

def Expected : Prop :=
  ∀ (F : Span ⟶ Spaces.{u}) (W U V : Vertex Spaces.{u}) (a : Edge W U) (b : Edge W V),
    SSet.yonedaEquiv (branch 2 (by decide) ≫ F) = a.edge →
    SSet.yonedaEquiv (branch 1 (by decide) ≫ F) = b.edge →
    Truncated (Filtered.Obj W) → Truncated (Filtered.Obj U) → Truncated (Filtered.Obj V) →
    Mono (onComponents b) →
    ∃ c : Vertex (cocones F), IsColimit F c ∧ Truncated (Filtered.Obj (apex F c))

end GeoVolumeTwo.MotSpanTruncation
