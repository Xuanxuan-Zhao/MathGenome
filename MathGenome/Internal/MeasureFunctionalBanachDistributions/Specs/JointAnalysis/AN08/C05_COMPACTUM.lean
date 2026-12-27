import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C05_BM_METRIC

namespace JointAnalysis.AN08.BM.Spec

def compactumType : Prop :=
  ∀ (n : ℕ) [NeZero n] [m : MetricSpace (classesValue ℝ n)],
    (∀ p q : CoordinateNorm ℝ n,
      @dist _ m.toDist (Quotient.mk (CoordinateNorm.isometrySetoid ℝ n) p)
        (Quotient.mk (CoordinateNorm.isometrySetoid ℝ n) q) =
      Real.log (distanceValue ℝ p.Space q.Space)) →
    CompactSpace (classesValue ℝ n)

end JointAnalysis.AN08.BM.Spec
