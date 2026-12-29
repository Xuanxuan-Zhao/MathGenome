import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.GraphMatchData

noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.GraphMatchRemainder
open GraphMatchData

def Expected.remainder : Prop :=
  ∀ {n N M : ℕ}, 0 < N → 0 < M →
  ∀ (P : Global n N) (Q : Global n M) (d : Data P Q)
    (T : FioLimits.Op (n := n) (m := n) ⊤ ⊤),
    (∀ v u, FioLimits.pair v (T u) = phaseAction Q.K u v) →
    ∃ (α : E N → ℂ) (β : E M → ℂ) (g : E n × E n → ℂ),
      FrequencyCutoff α ∧ FrequencyCutoff β ∧ ContDiff ℝ ∞ g ∧
      ∀ u v, Tendsto (fun j : ℕ => phaseAction P.K (T u) v -
        ∫ z, d.matched α β j z * productTest v u z)
        atTop (𝓝 (∫ z, g z * productTest v u z))

end JointExpansions.AN19.GraphMatchRemainder
