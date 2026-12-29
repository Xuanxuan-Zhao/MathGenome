import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C05_01

noncomputable section
open MeasureTheory Set Metric P201
open P201Specs.Caccioppoli (IsLocalH1)
namespace FourVolumes.EQ01.C05_02.Spec

abbrev region {n : ℕ} (a : Space n) (R : ℝ) : Domain n := ⟨ball a R, isOpen_ball⟩

def coefficients {n : ℕ} (Ω : Domain n) (A : C05_01.Field n) (l L : ℝ) : Prop :=
  AEStronglyMeasurable A (domainMeasure Ω) ∧
  ∀ᵐ x ∂domainMeasure Ω, (A x).IsSymmetric ∧
    ∀ ξ, l * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ ∧ inner ℝ (A x ξ) ξ ≤ L * ‖ξ‖ ^ 2

def estimate : Prop :=
  ∀ l L : ℝ, 0 < l → l ≤ L → ∃ C : ℝ, 0 < C ∧
    ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n) (A : C05_01.Field n)
      (u : Space n → ℝ) (g : Space n → Space n),
      coefficients Ω A l L → IsLocalH1 Ω u g →
      (∀ φ : Test ℝ Ω, (∫ x in Ω, inner ℝ (A x (g x)) (gradient φ x)) = 0) →
      ∀ (a : Space n) (r R : ℝ), 0 < r → r < R →
      Spatial.Spec.CompactlyContained (region a R) Ω → ∀ c : ℝ,
      (∫ x in ball a r, ‖g x‖ ^ 2) ≤
        C / (R - r) ^ 2 * ∫ x in ball a R, |u x - c| ^ 2

/-- On any relatively compact open U, the local source acts on the shifted test. -/
def sourceTerm : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω U : Domain n), Spatial.Spec.CompactlyContained U Ω →
    ∀ (A : C05_01.Field n) (u : Space n → ℝ) (g : Space n → Space n)
      (l L : ℝ), 0 < l → l ≤ L → coefficients Ω A l L → IsLocalH1 Ω u g →
    ∀ f : Hminus1 ℝ U, (∀ (φ : Test ℝ U) (w : H10 ℝ U),
      hZeroUnderlying U w = P102.U4.testToDomainLp U 2 φ →
      (∫ x in U, inner ℝ (A x (g x)) (gradient φ x)) = f w) →
    ∀ (η : Test ℝ U) (c : ℝ), ∃ v : H10 ℝ U,
      (hZeroUnderlying U v : Space n → ℝ) =ᵐ[domainMeasure U]
        (fun x => η x ^ 2 * (u x - c)) ∧
      (∫ x in U, inner ℝ (A x (g x))
        ((η x ^ 2) • g x + (2 * η x * (u x - c)) • gradient η x)) = f v

end FourVolumes.EQ01.C05_02.Spec
