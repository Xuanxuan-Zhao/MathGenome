import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolarStep

open MeasureTheory Set
open scoped Pointwise RealInnerProductSpace
namespace A056.Geometry

def PolarTranslatedSectionsSpec : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ K : ConvexBody (E n),
    let C := (K : Set (E n))
    (interior C).Nonempty → santaloPoint C = 0 → -C = C →
    ∀ u : E n, ‖u‖ = 1 →
    let D := diamondPolar (steiner u (diamondPolar C))
    volume C * volume (diamondPolar C) = volume D * volume (diamondPolar D) →
    ∀ a ∈ Ioo 0 (bodySupport K u),
      ∃ w : (ℝ ∙ u)ᗮ, {x : (ℝ ∙ u)ᗮ | a • u + (x : E n) ∈ C} =
        (fun x => w + x) '' {x : (ℝ ∙ u)ᗮ | a • u + (x : E n) ∈ D}

end A056.Geometry
