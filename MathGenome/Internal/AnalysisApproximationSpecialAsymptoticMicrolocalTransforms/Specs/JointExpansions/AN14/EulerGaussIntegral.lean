import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C02_GAUSS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C01_BETA

open Complex MeasureTheory Filter Topology
namespace JointExpansions.AN14.Specs

def gaussF_euler : Prop :=
  ∀ a b c : ℂ, 0 < b.re → b.re < c.re → ∀ z ∈ gaussDomain,
    let f := fun t : ℝ =>
      (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) * (1 - z * t) ^ (-a)
    IntervalIntegrable f volume 0 1 ∧
    gaussF a b c z = Gamma c / (Gamma b * Gamma (c-b)) * ∫ t in (0:ℝ)..1, f t

def gaussF_euler_limit : Prop :=
  ∀ a b c : ℂ, 0 < b.re → b.re < c.re → 0 < (c-a-b).re →
    Tendsto (fun x : ℝ => gaussF a b c x) (𝓝[<] 1)
      (𝓝 (Gamma c * Gamma (c-a-b) / (Gamma (c-a) * Gamma (c-b))))

end JointExpansions.AN14.Specs
