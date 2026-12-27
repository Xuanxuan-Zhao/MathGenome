import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.HigherLp

open MeasureTheory TopologicalSpace P102.U4
open scoped ENNReal NNReal
namespace JointAnalysis.AN11.Expected

/-- Bounded classical C^{k,β} in the continuous partial derivative convention.
The zero component represents u. Each successive partial is required on
every parallel coordinate line, at every point. -/
def BoundedHolderJet {d m : ℕ} {𝕜 : Type} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Sobolev 𝕜 (⊤ : Opens (Space d)) m p)
    (k : ℕ) (β B : ℝ) : Prop :=
  ∃ f : SobolevIndex d m → Space d → 𝕜,
    (∀ α : SobolevIndex d m, α.val.card ≤ k →
      Continuous (f α) ∧ (sobolevDerivative u α : Space d → 𝕜) =ᵐ[volume] f α ∧
      (∀ x, ‖f α x‖ ≤ B) ∧
      ∀ x y, ‖f α x - f α y‖ ≤ B * ‖x - y‖ ^ β) ∧
    ∀ (α γ : SobolevIndex d m) (i : Fin d), γ.val = {i} + α.val →
      γ.val.card ≤ k → ∀ (z : ACL.Transverse i) (t : ℝ),
        HasDerivAt (fun s => f α (ACL.line i z s)) (f γ (ACL.line i z t)) t

def HigherContinuous : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (d m k : ℕ), k < m →
  ∀ (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))], 1 < p →
  ∀ β : ℝ, 0 < β → β ≤ 1 → β ≤ m - (d : ℝ) / p - k →
    (β = 1 → 1 < m - (d : ℝ) / p - k) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Sobolev 𝕜 (⊤ : Opens (Space d)) m p,
      BoundedHolderJet u k β (C * ‖u‖)

def HigherInfinity : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (d m : ℕ), 1 ≤ m →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Sobolev 𝕜 (⊤ : Opens (Space d)) m ⊤,
      BoundedHolderJet u (m-1) 1 (C * ‖u‖)

end JointAnalysis.AN11.Expected
