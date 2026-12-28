import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.LocalVanishing

open MeasureTheory Filter
open scoped ENNReal Topology
namespace FourVolumeAnalysis.AN17.D03_02.Spec
open WholeSobolev LocalVanishing

def Vanishing : Prop :=
  ∀ d, 1 ≤ d → ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
    (∀ u : Space d,
      MemLp (scalar d u) (ENNReal.ofReal (s₀ d)) volume ∧
      (eLpNorm (scalar d u) (ENNReal.ofReal (s₀ d)) volume).toReal ^ s₀ d ≤
        C * mass R u ^ ((s₀ d - 2) / 2) * ‖u‖ ^ 2) ∧
    ∀ u : ℕ → Space d, (∃ M : ℝ, ∀ n, ‖u n‖ ≤ M) →
      Tendsto (fun n => mass R (u n)) atTop (𝓝 0) →
      ∀ s : ℝ, 2 < s → (3 ≤ d → s < (critical d).toReal) →
        (∀ n, MemLp (scalar d (u n)) (ENNReal.ofReal s) volume) ∧
        Tendsto (fun n => (eLpNorm (scalar d (u n)) (ENNReal.ofReal s) volume).toReal)
          atTop (𝓝 0)

end FourVolumeAnalysis.AN17.D03_02.Spec
