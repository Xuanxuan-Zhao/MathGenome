import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.KummerSeries
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.TricomiIntegral

open Filter Topology Set
namespace JointExpansions.AN14.Specs

def tricomi_unique : Prop :=
  ∀ a b : ℂ, 0 < a.re → ∀ y : ℂ → ℂ,
    DifferentiableOn ℂ y {z | 0 < z.re} →
    (∀ z : ℂ, 0 < z.re → kummerOperator a b y z = 0) →
    Tendsto (fun x : ℝ => (x : ℂ) ^ a * y x) atTop (𝓝 1) →
    EqOn y (tricomiU a b) {z | 0 < z.re}

def normalized_kummer_integrals : Prop :=
  kummer_normal ∧ kummer_solution ∧ kummer_unique ∧ kummer_euler ∧
  tricomi_integrable ∧ tricomi_holomorphic ∧ tricomi_equation ∧
  tricomi_normalization ∧ tricomi_unique

end JointExpansions.AN14.Specs
