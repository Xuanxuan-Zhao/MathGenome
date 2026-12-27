import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.RealCouple
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.RealLebesgueInterpolation

open MeasureTheory Set AN06.Interpolation.RearrangementSpec
open scoped ENNReal NNReal
noncomputable section
namespace JointAnalysis.AN11.Lebesgue

variable {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω}

def Q (p : ℝ) (q : ℝ≥0∞) (f : Ω →ₘ[μ] 𝕜) := lorentzSizeValue μ p q f

def NormLaws (N : (Ω →ₘ[μ] 𝕜) → ℝ≥0∞) : Prop :=
  (∀ f, N f = 0 ↔ f = 0) ∧
  (∀ (c : 𝕜) f, N (c • f) = ‖c‖ₑ * N f) ∧
  (∀ f g, N (f + g) ≤ N f + N g)

def Comparison {a b : ℝ≥0∞} [Fact (1 ≤ a)] [Fact (1 ≤ b)]
    (C : RealCouple 𝕜 (Ω →ₘ[μ] 𝕜) (Lp 𝕜 a μ) (Lp 𝕜 b μ))
    (s p : ℝ) (q : ℝ≥0∞) : Prop :=
  (∀ x, C.left x = x.val) ∧ (∀ y, C.right y = y.val) ∧
  C.space s q = {f | Q p q f < ∞} ∧ NormLaws (C.size s q) ∧
  ∃ A B : ℝ≥0, 0 < A ∧ 0 < B ∧ ∀ f,
    Q p q f ≤ A * C.size s q f ∧ C.size s q f ≤ B * Q p q f

def Statement : Prop :=
  ∀ {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] (μ : Measure Ω) [SigmaFinite μ]
    {a b : ℝ≥0∞} {θ p : ℝ} {q : ℝ≥0∞},
    ∀ (ha : 1 ≤ a) (hab : a < b), 0 < θ → θ < 1 →
    1 / p = (1 - θ) * a.toReal⁻¹ + θ * b.toReal⁻¹ → 1 ≤ q →
    letI : Fact (1 ≤ a) := ⟨ha⟩
    letI : Fact (1 ≤ b) := ⟨ha.trans hab.le⟩
    (∃ C : RealCouple 𝕜 (Ω →ₘ[μ] 𝕜) (Lp 𝕜 a μ) (Lp 𝕜 b μ), Comparison C θ p q) ∧
    (∃ D : RealCouple 𝕜 (Ω →ₘ[μ] 𝕜) (Lp 𝕜 1 μ) (Lp 𝕜 ∞ μ),
      Comparison D (1 - 1 / p) p q) ∧
    (∀ f : Ω →ₘ[μ] 𝕜, Q p q f = 0 ↔ f = 0) ∧
    (∀ (c : 𝕜) (f : Ω →ₘ[μ] 𝕜), Q p q (c • f) = ‖c‖ₑ * Q p q f) ∧
    ∃ M : ℝ≥0, 0 < M ∧ ∀ f g : Ω →ₘ[μ] 𝕜, Q p q (f + g) ≤ M * (Q p q f + Q p q g)

end JointAnalysis.AN11.Lebesgue
