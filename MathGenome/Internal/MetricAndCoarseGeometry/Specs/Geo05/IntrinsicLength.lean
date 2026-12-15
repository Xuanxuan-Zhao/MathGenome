import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.IntrinsicMetric

/-! The finite-distance component clause of C01.02. -/

namespace Specs.Geo05.IntrinsicLength

universe u

/-- Each finite-distance component is a length space for the intrinsic metric. -/
def ComponentLengthSpace : Prop :=
  ∀ {X : Type u} [MetricSpace X] (o : X),
    ∃ m : MetricSpace (IntrinsicMetric.componentValue o),
      (∀ x y : IntrinsicMetric.componentValue o,
        m.toEDist.edist x y = Intrinsic.intrinsicDistValue x.val.point y.val.point) ∧
      @Intrinsic.lengthSpaceValue (IntrinsicMetric.componentValue o) m

end Specs.Geo05.IntrinsicLength
