import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.HigherContinuous
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.HigherOne
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C05_01

open MeasureTheory TopologicalSpace P102.U4 P102.Fractional
open scoped ENNReal NNReal
namespace JointAnalysis.AN11.Expected

/-- The ambient representative restricts to the given class at every order. -/
def AgreesOn {d m : ℕ} {𝕜 : Type} [RCLike 𝕜] {Ω : Opens (Space d)}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Sobolev 𝕜 Ω m p)
    (w : Sobolev 𝕜 (⊤ : Opens (Space d)) m p) : Prop :=
  ∀ α, (sobolevDerivative u α : Space d → 𝕜) =ᵐ[volume.restrict Ω] sobolevDerivative w α

def DomainHigherLp : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (Ω : Opens (Space (n+1))),
    IsBoundedLipschitzOpen (n := n) Ω →
  ∀ (m k : ℕ), k < m →
  ∀ (p q : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))],
    (((m-k : ℕ) : ℝ) * p < ↑(n+1 : ℕ) ∧
      (q : ℝ) ≤ ↑(n+1 : ℕ) * (p : ℝ) / (↑(n+1 : ℕ) - ((m-k : ℕ) : ℝ) * p) ∨
     ((m-k : ℕ) : ℝ) * p = ↑(n+1 : ℕ) ∧ 1 < p) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Sobolev 𝕜 Ω m p,
      ∃ v : Sobolev 𝕜 Ω k q,
        (sobolevUnderlying v : Space (n+1) → 𝕜) =ᵐ[volume.restrict Ω] sobolevUnderlying u ∧
        ‖v‖ ≤ C * ‖u‖

def DomainHigherContinuous : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (Ω : Opens (Space (n+1))),
    IsBoundedLipschitzOpen (n := n) Ω →
  ∀ (m k : ℕ), k < m →
  ∀ (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))], 1 < p →
  ∀ β : ℝ, 0 < β → β ≤ 1 → β ≤ m - (↑(n+1 : ℕ) : ℝ) / p - k →
    (β = 1 → 1 < m - (↑(n+1 : ℕ) : ℝ) / p - k) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Sobolev 𝕜 Ω m p,
      ∃ w, AgreesOn u w ∧ BoundedHolderJet w k β (C * ‖u‖)

def DomainHigherInfinity : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (Ω : Opens (Space (n+1))),
    IsBoundedLipschitzOpen (n := n) Ω →
  ∀ m : ℕ, 1 ≤ m →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Sobolev 𝕜 Ω m ⊤,
      ∃ w, AgreesOn u w ∧ BoundedHolderJet w (m-1) 1 (C * ‖u‖)

def DomainHigherOne : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (Ω : Opens (Space (n+1))),
    IsBoundedLipschitzOpen (n := n) Ω →
  ∀ m : ℕ, n+1 ≤ m →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Sobolev 𝕜 Ω m 1,
      ∃ f : Space (n+1) → 𝕜, ContDiff ℝ (m - (n+1) : ℕ) f ∧
      ∀ α : SobolevIndex (n+1) m, α.val.card ≤ m - (n+1) →
        (sobolevDerivative u α : Space (n+1) → 𝕜) =ᵐ[volume.restrict Ω] multiPartial f α.val ∧
        Continuous (multiPartial f α.val) ∧
        (∀ x, ‖multiPartial f α.val x‖ ≤ C * ‖u‖) ∧
        (α.val.card < m - (n+1) → ∀ x y,
          ‖multiPartial f α.val x - multiPartial f α.val y‖ ≤
            ↑(n+1 : ℕ) * (C * ‖u‖) * ‖x - y‖)

def HigherEmbedding : Prop :=
  HigherLp ∧ HigherContinuous ∧ HigherOne ∧ HigherInfinity ∧
  DomainHigherLp ∧ DomainHigherContinuous ∧ DomainHigherOne ∧ DomainHigherInfinity

end JointAnalysis.AN11.Expected
