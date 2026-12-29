import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C02_RATIONAL_DEFINITION
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace JointExpansions.AN13.Expected
open Polynomial

def rationalLimit : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ (m n : ℕ) (f : C(Set.Icc a b, ℝ)),
    ∃ p q : ℝ[X], p.natDegree ≤ m ∧ q.natDegree ≤ n ∧ q ≠ 0 ∧
      ∀ x : Set.Icc a b, 0 ≤ q.eval x.val ∧
        |f x * q.eval x.val - p.eval x.val| ≤
          Metric.infDist f (rationalClass a b m n) * q.eval x.val

end JointExpansions.AN13.Expected
