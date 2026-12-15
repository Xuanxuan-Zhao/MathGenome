import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KShortHinges

set_option autoImplicit false

open Set

namespace Geo05.HingeStepSpec

open PredictionSpec GermSpec

universe u

/-- Moving the center along the longer leg preserves failure and weakly
decreases both the prediction and the total length. The initial, backward
and forward segments have the indicated arclength coordinates on that leg. -/
def step : Prop :=
  ∀ {X : Type u} [MetricSpace X], SegmentSpec.Geodesic X →
    ComparisonSpec.locallyCBB 0 X →
    ∀ (p : X) (ell : ℝ), 0 < ell →
    (∀ {y c d : X} (K : Hinge y c d),
      (c ∈ Metric.ball p ell ∨ d ∈ Metric.ball p ell) →
      totalLength K < 2 * ell / 3 → SatisfiesComparison K) →
    ∀ {x a b : X} (H : Hinge x a b), (a = p ∨ b = p) →
    ∀ (hs : 0 < dist x a) (ht : 0 < dist x b),
    dist x a ≤ dist x b → 2 * ell / 3 ≤ totalLength H →
    totalLength H < ell → FailsComparison H →
    let s := dist x a
    let t := dist x b
    let h := (2 * ell / 3 - s) / 3
    let θ := germAngle 0 (GermRepresentative.toGerm ⟨a, hs, H.left⟩)
      (GermRepresentative.toGerm ⟨b, ht, H.right⟩)
    ∃ hh : h ∈ Ioo 0 t,
      let x' := H.right.val ⟨h, hh.1.le, hh.2.le⟩
      let u := dist x' a
      ell / 18 < h ∧ h ≤ 2 * ell / 9 ∧
      dist x x' = h ∧ dist x' b = t - h ∧
      a ∈ Metric.ball p ell ∧ s + h < 2 * ell / 3 ∧
      u + h ≤ s + 2 * h ∧ s + 2 * h < 2 * ell / 3 ∧
      ∃ (initial : SegmentSpec.UnitSegment x x')
        (backward : SegmentSpec.UnitSegment x' x)
        (forward : SegmentSpec.UnitSegment x' b),
        (∀ r, ∃ hr, initial.val r = H.right.val ⟨r.val, hr⟩) ∧
        (∀ r, ∃ hr, backward.val r = H.right.val ⟨h - r.val, hr⟩) ∧
        (∀ r, ∃ hr, forward.val r = H.right.val ⟨h + r.val, hr⟩) ∧
        SatisfiesComparison (Hinge.mk H.left initial) ∧
        u ^ 2 ≤ s ^ 2 + h ^ 2 - 2 * s * h * Real.cos θ ∧
        Nonempty (SegmentSpec.UnitSegment x' a) ∧
        (∀ join : SegmentSpec.UnitSegment x' a,
          let H' : Hinge x' a b := ⟨join, forward⟩
          let bound := u ^ 2 + (t - h) ^ 2 + (t - h) * (h ^ 2 + u ^ 2 - s ^ 2) / h
          SatisfiesComparison (Hinge.mk join backward) ∧
          prediction H' ^ 2 ≤ bound ∧ bound ≤ prediction H ^ 2 ∧
          prediction H' ≤ prediction H ∧ FailsComparison H' ∧ totalLength H' ≤ totalLength H)

end Geo05.HingeStepSpec
