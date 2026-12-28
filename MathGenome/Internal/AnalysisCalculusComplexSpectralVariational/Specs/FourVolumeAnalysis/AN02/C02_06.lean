import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C02_01

open Filter Set Topology Specs.D04.C03.HigherInterfaces.Model

namespace Specs.FourVolumeAnalysis.AN02

def compactTaylor : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℕ) (K U : Set E) (f : E → F),
    IsCompact K → IsOpen U → K ⊆ U → ContDiffOn ℝ k f U →
    ∃ (ρ : ℝ) (ω : ℝ → ℝ), 0 < ρ ∧ (∀ s ∈ Icc 0 ρ, 0 ≤ ω s) ∧
      Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      ∀ x ∈ K, ∀ h : E, ‖h‖ ≤ ρ →
        (∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ U) ∧
        ‖f (x+h) - taylorPolynomial k f x h‖ ≤ ω ‖h‖ / (k.factorial : ℝ) * ‖h‖^k

def compactTaylorNext : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℕ) (K U : Set E) (f : E → F),
    IsCompact K → IsOpen U → K ⊆ U → ContDiffOn ℝ (↑(k+1 : ℕ)) f U →
    ∀ r : ℝ, 0 < r → ∃ (ρ M : ℝ), 0 < ρ ∧ ρ ≤ r ∧ 0 ≤ M ∧
      ∀ x ∈ K, ∀ h : E, ‖h‖ ≤ ρ →
        (∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ U) ∧
        ‖f (x+h) - taylorPolynomial k f x h‖ ≤ M * ‖h‖^(k+1) / ((k+1).factorial : ℝ)

end Specs.FourVolumeAnalysis.AN02
