import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.UniformQLimit
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D01_Q_CHU

open Filter Topology Finset
namespace JointExpansions.AN14.Specs

def ordinaryQLimit : Prop := uniformQLimit

def terminatingQLimit : Prop :=
  ∀ (m : ℕ) (b c : ℂ), 0 < c.re →
    Tendsto (fun q : ℝ => ∑ n ∈ range (m+1),
      basicTerm ![((q : ℂ)^m)⁻¹, qExponent q b] ![qExponent q c] q q n)
      (𝓝[<] 1) (𝓝 (gaussSeries (-m) b c 1)) ∧
    Tendsto (fun q : ℝ =>
      (∏ j ∈ range m, (qExponent q b - qExponent q c * (q : ℂ)^j)) /
        qProd (qExponent q c) q m)
      (𝓝[<] 1) (𝓝 (rising (c-b) m / rising c m))

def ordinaryChu : Prop :=
  ∀ (m : ℕ) (b c : ℂ), allowed c →
    gaussSeries (-m) b c 1 = rising (c-b) m / rising c m

end JointExpansions.AN14.Specs
