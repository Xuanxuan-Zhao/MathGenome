import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.BoxPoincare

noncomputable section
open Set TopologicalSpace MeasureTheory P102.U4
open scoped ENNReal ContDiff
namespace JointAnalysis.AN11.BoxPoly

variable {d n : ℕ} {𝕜 : Type} [RCLike 𝕜]

/-- We write m = n + 1. Coordinates are Taylor coefficients in the factorial-normalized basis. -/
abbrev Coeff (d n : ℕ) (𝕜 : Type) := SobolevIndex d n → 𝕜

def basisFn (α : MultiIndex d) (x : Space d) : ℝ :=
  ∏ i, (x i - (0 : Space d) i) ^ α.count i / (α.count i).factorial

def polynomial (c : Coeff d n 𝕜) (x : Space d) : 𝕜 :=
  ∑ α, basisFn α.val x • c α

def means (Ω : Opens (Space d)) (c : Coeff d n 𝕜) : Coeff d n 𝕜 :=
  fun α => ⨍ x in Ω, multiPartial (polynomial c) α.val x

/-- Allows arbitrary convex boxes sandwiched at scale r, with shape parameter A. -/
def AtScale (Ω : Opens (Space d)) (z : Space d) (r A : ℝ) : Prop :=
  Convex ℝ (Ω : Set (Space d)) ∧ Metric.ball z (r / A) ⊆ Ω ∧
    (Ω : Set (Space d)) ⊆ Metric.ball z (A * r)

def lowerIndex (α : SobolevIndex d n) : SobolevIndex d (n+1) :=
  ⟨α.val, α.property.trans (Nat.le_succ _)⟩

def data {Ω : Opens (Space d)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Sobolev 𝕜 Ω (n+1) p) : Coeff d n 𝕜 :=
  fun α => ⨍ x in Ω, sobolevDerivative u (lowerIndex α) x

def smoothData (Ω : Opens (Space d)) (f : Space d → 𝕜) : Coeff d n 𝕜 :=
  fun α => ⨍ x in Ω, multiPartial f α.val x

namespace Expected

def Interpolation : Prop :=
  ∀ {d n : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Opens (Space d)),
    Bornology.IsBounded (Ω : Set (Space d)) → (Ω : Set (Space d)).Nonempty →
    ∃ L : Coeff d n 𝕜 ≃ₗ[𝕜] Coeff d n 𝕜, ∀ c, L c = means Ω c

def Projection : Prop :=
  ∀ {d n : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Opens (Space d)),
    Bornology.IsBounded (Ω : Set (Space d)) → (Ω : Set (Space d)).Nonempty →
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
    ∃ P : Sobolev 𝕜 Ω (n+1) p →ₗ[𝕜] Coeff d n 𝕜,
      ∀ u c, means Ω c = data u ↔ c = P u

def SmoothProjection : Prop :=
  ∀ {d n : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Opens (Space d)),
    Bornology.IsBounded (Ω : Set (Space d)) → (Ω : Set (Space d)).Nonempty →
    ∃ P : (Space d → 𝕜) → Coeff d n 𝕜,
      (∀ f, ContDiff ℝ ∞ f → ∀ c, means Ω c = smoothData Ω f ↔ c = P f) ∧
      ∀ f g, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ a : 𝕜,
        P (fun x => a * f x + g x) = a • P f + P g

def Estimate : Prop :=
  ∀ {d n : ℕ} {𝕜 : Type} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
    ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Opens (Space d)) (z : Space d) (r : ℝ), 0 < r → AtScale Ω z r A →
    ∀ (u : Sobolev 𝕜 Ω (n+1) p) (c : Coeff d n 𝕜), means Ω c = data u →
    ∀ α : SobolevIndex d (n+1),
      (eLpNorm (fun x => sobolevDerivative u α x - multiPartial (polynomial c) α.val x)
        p (volume.restrict (Ω : Set (Space d)))).toReal ≤
      C * r ^ (n+1-α.val.card) *
        ∑ β : SobolevIndex d (n+1), if β.val.card = n+1 then ‖sobolevDerivative u β‖ else 0

def SupEstimate : Prop :=
  ∀ {d n : ℕ} {𝕜 : Type} [RCLike 𝕜] (A : ℝ), 1 ≤ A → ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Opens (Space d)) (z : Space d) (r : ℝ), 0 < r → AtScale Ω z r A →
    ∀ (f : Space d → 𝕜), ContDiff ℝ ∞ f →
    ∀ c : Coeff d n 𝕜, means Ω c = smoothData Ω f →
    ∀ B : ℝ, 0 ≤ B → (∀ β : MultiIndex d, β.card = n+1 →
      ∀ x ∈ Ω, ‖multiPartial f β x‖ ≤ B) →
    ∀ α : MultiIndex d, α.card ≤ n+1 → ∀ x ∈ Ω,
      ‖multiPartial f α x - multiPartial (polynomial c) α x‖ ≤ C * r ^ (n+1-α.card) * B

def Comparison : Prop :=
  ∀ {d n : ℕ} {𝕜 : Type} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : ℝ), 1 ≤ A → ∃ C : ℝ, 0 < C ∧
    ∀ (Ω U : Opens (Space d)) (z w : Space d) (r : ℝ), 0 < r →
    AtScale Ω z r A → AtScale U w r A → dist z w ≤ A * r →
    ∀ (c : Coeff d n 𝕜) (α : MultiIndex d),
      eLpNorm (multiPartial (polynomial c) α) p (volume.restrict (U : Set (Space d))) ≤
      ENNReal.ofReal C * eLpNorm (multiPartial (polynomial c) α) p
        (volume.restrict (Ω : Set (Space d)))

end Expected
end JointAnalysis.AN11.BoxPoly
