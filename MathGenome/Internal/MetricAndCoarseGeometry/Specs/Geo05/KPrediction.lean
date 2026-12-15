import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KGerms
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KChord

set_option autoImplicit false

noncomputable section

namespace Geo05.PredictionSpec

universe u

variable {X : Type u} [MetricSpace X] {x p q : X}

/-- A choice of two segments issued from the same center, including constant legs. -/
structure Hinge (x p q : X) where
  left : SegmentSpec.UnitSegment x p
  right : SegmentSpec.UnitSegment x q

abbrev HingeValue (x p q : X) := Hinge x p q

def HingeType := ∀ {X : Type u} [MetricSpace X], X → X → X → Type u

def totalLength (_ : Hinge x p q) : ℝ :=
  dist x p + dist x q

/-- The Euclidean prediction uses the joint germ angle at zero curvature for
positive legs. If a leg is constant, only the other leg contributes. -/
def prediction (h : Hinge x p q) : ℝ :=
  if hp : 0 < dist x p then
    if hq : 0 < dist x q then
      Specs.Geo05.KChord.chordValue (dist x p) (dist x q)
        (GermSpec.germAngle 0
          (GermSpec.GermRepresentative.toGerm ⟨p, hp, h.left⟩)
          (GermSpec.GermRepresentative.toGerm ⟨q, hq, h.right⟩))
    else dist x p
  else dist x q

def SatisfiesComparison (h : Hinge x p q) : Prop :=
  dist p q ≤ prediction h

def FailsComparison (h : Hinge x p q) : Prop :=
  prediction h < dist p q

def HingeRealType := ∀ {X : Type u} [MetricSpace X] {x p q : X}, Hinge x p q → ℝ

def HingePropType := ∀ {X : Type u} [MetricSpace X] {x p q : X}, Hinge x p q → Prop

def prediction_of_angle : Prop :=
  ∀ {X : Type u} [MetricSpace X] {x p q : X} (h : Hinge x p q)
    (hp : 0 < dist x p) (hq : 0 < dist x q) {θ : ℝ},
    GermSpec.HasGermAngle 0
      (GermSpec.GermRepresentative.toGerm ⟨p, hp, h.left⟩)
      (GermSpec.GermRepresentative.toGerm ⟨q, hq, h.right⟩) θ →
    prediction h = Specs.Geo05.KChord.chordValue (dist x p) (dist x q) θ

def prediction_eq_dist_of_zero_leg : Prop :=
  ∀ {X : Type u} [MetricSpace X] {x p q : X} (h : Hinge x p q),
    dist x p = 0 ∨ dist x q = 0 → prediction h = dist p q

def comparison_of_same_endpoint : Prop :=
  ∀ {X : Type u} [MetricSpace X] {x p : X} (h : Hinge x p p), SatisfiesComparison h

def failsComparison_iff_not : Prop :=
  ∀ {X : Type u} [MetricSpace X] {x p q : X} (h : Hinge x p q),
    FailsComparison h ↔ ¬ SatisfiesComparison h

end Geo05.PredictionSpec
