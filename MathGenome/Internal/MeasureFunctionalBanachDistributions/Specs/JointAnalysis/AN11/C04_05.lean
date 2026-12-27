import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.SobolevFirstWhole
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.LipschitzDomains
import MathGenome.Internal.FourierSobolev.Specs.P102.Sobolev.CriticalMorreyEmbeddings

open Set TopologicalSpace MeasureTheory P102.U4 P102.Sobolev
open scoped ENNReal NNReal
namespace JointAnalysis.AN11.Expected

def DomainSubcritical : Prop :=
  ∀ (m : ℕ), 2 ≤ m + 1 →
  ∀ (e : GraphPieces.Ambient m ≃ₗᵢ[ℝ] Space (m + 1)) (Ω : Opens (Space (m + 1))),
    Geometry.IsLipschitzOpen (Extension.geometricOpen e Ω : Set (GraphPieces.Ambient m)) →
    ∀ (p q : ℝ≥0), 1 ≤ p → p < ((m + 1 : ℕ) : ℝ≥0) →
    1 ≤ q → q ≤ criticalExponent (m + 1) p →
    ∃ C : ℝ≥0, ∀ (𝕜 : Type) [RCLike 𝕜] [Fact (1 ≤ (p : ℝ≥0∞))]
      (u : Sobolev 𝕜 Ω 1 p),
      MemLp (sobolevUnderlying u) q (volume.restrict (Ω : Set (Space (m+1)))) ∧
      eLpNorm (sobolevUnderlying u) q (volume.restrict (Ω : Set (Space (m+1)))) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal ‖u‖

/-- One class has no locally Hölder representative at an interior point,
even if the exponent and constant may depend on the neighborhood. -/
def LineObstruction : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space 1)), (Ω : Set (Space 1)).Nonempty →
  ∃ u : Sobolev 𝕜 Ω 1 1, ∃ z ∈ Ω, ∀ f : Space 1 → 𝕜,
    IntegerEmbeddings.RepresentsOn u f → ∀ r β C : ℝ, 0 < r → 0 < β →
    ∃ x ∈ (Ω : Set (Space 1)) ∩ Metric.ball z r,
    ∃ y ∈ (Ω : Set (Space 1)) ∩ Metric.ball z r,
      C * ‖x - y‖ ^ β < ‖f x - f y‖

def FirstEmbeddings : Prop :=
  WholeSubcritical ∧ DomainSubcritical ∧ IntegerEmbeddings.Expected.Critical ∧
  WholeMorrey ∧ IntegerEmbeddings.Expected.Finite ∧ IntegerEmbeddings.Expected.Infinity ∧
  WholeLineAC ∧ IntegerEmbeddings.Expected.DimensionOne ∧ LineObstruction

end JointAnalysis.AN11.Expected
