import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C02_GAUSS

open Complex Filter Topology
namespace JointExpansions.AN14.Specs

def gaussEndpoint_normal : Prop :=
  ∀ K : Set (ℂ × ℂ × ℂ), IsCompact K →
    (∀ p ∈ K, allowed p.2.2 ∧ 0 < (p.2.2 - p.1 - p.2.1).re) →
    ∃ v : ℕ → ℝ, Summable v ∧ ∀ n p, p ∈ K → ‖gaussCoeff p.1 p.2.1 p.2.2 n‖ ≤ v n

def gaussEndpoint : Prop :=
  ∀ a b c : ℂ, allowed c → 0 < (c-a-b).re →
    Summable (fun n => ‖gaussCoeff a b c n‖) ∧
    HasSum (gaussCoeff a b c) (gaussSeries a b c 1) ∧
    Tendsto (fun x : ℝ => gaussF a b c x) (𝓝[<] 1) (𝓝 (gaussSeries a b c 1)) ∧
    gaussSeries a b c 1 = Gamma c * Gamma (c-a-b) / (Gamma (c-a) * Gamma (c-b))

end JointExpansions.AN14.Specs
