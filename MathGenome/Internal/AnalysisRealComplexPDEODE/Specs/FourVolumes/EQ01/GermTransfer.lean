import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Series
import Mathlib.Analysis.Complex.Liouville

noncomputable section
open Filter Topology MvPowerSeries FourVolumes.EQ01.Series.Spec
namespace FourVolumes.EQ01.GermTransfer.Spec

variable {K D : Type} [RCLike K] [Fintype D]

def Expands (x : D → K) (f : (D → K) → K) (a : Scalar D K) : Prop :=
  ∀ᶠ z in 𝓝 (0 : D → K),
    let term := fun α : D →₀ ℕ => coeff α a * ∏ i, z i ^ α i
    Summable (fun α => ‖term α‖) ∧ HasSum term (f (x + z))

def transferType : Prop :=
  ∀ {K D : Type} [RCLike K] [Fintype D] (x : D → K) (f : (D → K) → K)
    (a : Scalar D K), Expands x f a ↔ AnalyticGerm x f ∧ a = taylor x f

def complexifyType : Prop :=
  ∀ {D : Type} [Fintype D] (x : D → ℝ) (f : (D → ℝ) → ℝ), AnalyticGerm x f →
    ∃ F : (D → ℂ) → ℂ, AnalyticGerm (fun i => (x i : ℂ)) F ∧
      (∀ᶠ y in 𝓝 x, F (fun i => (y i : ℂ)) = (f y : ℂ)) ∧
      taylor (fun i => (x i : ℂ)) F = MvPowerSeries.map Complex.ofRealHom (taylor x f)

def estimateType : Prop :=
  ∀ {D : Type} [Fintype D] (x : D → ℂ) (f : (D → ℂ) → ℂ) (R M : ℝ), 0 < R →
    AnalyticOnNhd ℂ f (Metric.closedBall x R) →
    (∀ y ∈ Metric.closedBall x R, ‖f y‖ ≤ M) →
    ∀ α : D →₀ ℕ, ‖coeff α (taylor x f)‖ ≤ M / R ^ (∑ i, α i)

def arithmeticType : Prop :=
  ∀ {K D : Type} [RCLike K] [Fintype D] (x : D → K) (f g : (D → K) → K),
    AnalyticGerm x f → AnalyticGerm x g →
    (AnalyticGerm x (f + g) ∧ taylor x (f + g) = plus (taylor x f) (taylor x g)) ∧
    (AnalyticGerm x (f * g) ∧ taylor x (f * g) = times (taylor x f) (taylor x g))

def differentiateType : Prop :=
  ∀ {K D : Type} [RCLike K] [Fintype D] (x : D → K) (f : (D → K) → K),
    AnalyticGerm x f → ∀ i, AnalyticGerm x (partialAt i f) ∧
      taylor x (partialAt i f) = diff i (taylor x f)

def substituteType : Prop :=
  ∀ {K D I : Type} [RCLike K] [Fintype D] [Fintype I] (x : D → K)
    (f : (I → K) → K) (g : (D → K) → I → K),
    AnalyticAt K g x → AnalyticGerm (g x) f →
    AnalyticGerm x (f ∘ g) ∧
      taylor x (f ∘ g) = compose (taylor (g x) f) (vectorTaylor x (fun y => g y - g x))

end FourVolumes.EQ01.GermTransfer.Spec
