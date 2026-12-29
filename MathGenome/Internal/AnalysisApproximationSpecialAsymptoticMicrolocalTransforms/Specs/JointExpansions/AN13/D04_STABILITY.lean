import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Quadrature
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Best
import Mathlib.Topology.ContinuousMap.Compact

open MeasureTheory
namespace JointExpansions.AN13.Quadrature.Spec

def stability : Prop :=
  ∀ {n : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ] (q : Rule n)
    {a b : ℝ} (h : onInterval μ q a b) (V : Submodule ℝ C(Set.Icc a b, ℝ)),
    exactOnInterval μ q h.1 V →
    ∀ f : C(Set.Icc a b, ℝ),
      |integral μ (representative h.1 f) - evaluate q (representative h.1 f)| ≤
        (mass μ + ∑ i, |q.weight i|) * Metric.infDist f (V : Set C(Set.Icc a b, ℝ))

def positive_prefactor : Prop :=
  ∀ {n : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ] (q : Rule n)
    {a b : ℝ} (h : onInterval μ q a b) (V : Submodule ℝ C(Set.Icc a b, ℝ)),
    exactOnInterval μ q h.1 V → 1 ∈ V → (∀ i, 0 ≤ q.weight i) →
    mass μ + (∑ i, |q.weight i|) = 2 * mass μ

def data_perturbation : Prop :=
  ∀ {n : ℕ} (q : Rule n) (u v : Fin n → ℝ) (δ : ℝ),
    (∀ i, |u i - v i| ≤ δ) →
    |(∑ i, q.weight i * u i) - ∑ i, q.weight i * v i| ≤ δ * ∑ i, |q.weight i|

end JointExpansions.AN13.Quadrature.Spec
