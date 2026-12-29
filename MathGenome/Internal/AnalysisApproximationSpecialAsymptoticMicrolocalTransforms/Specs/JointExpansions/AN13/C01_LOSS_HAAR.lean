import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C01_HAAR
import Mathlib.Analysis.Complex.Basic

namespace JointExpansions.AN13.Expected

def lossHaar : Prop :=
  ∀ {K : Type*} [TopologicalSpace K] (e : Metric.closedBall (0 : ℂ) 1 → K),
    Topology.IsEmbedding e →
    ∀ (V : Submodule ℝ C(K, ℝ)) [FiniteDimensional ℝ V] {d : ℕ},
      2 ≤ d → Module.finrank ℝ V = d → ¬ IsHaar V d

def cubeLossHaar : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {a b : ℝ}, a < b →
    ∀ (V : Submodule ℝ C(Fin n → Set.Icc a b, ℝ)) [FiniteDimensional ℝ V] {d : ℕ},
      2 ≤ d → Module.finrank ℝ V = d →
      ¬ ∀ f : C(Fin n → Set.Icc a b, ℝ), ∃! v, Specs.JointExpansions.AN13.IsBest f V v

end JointExpansions.AN13.Expected
