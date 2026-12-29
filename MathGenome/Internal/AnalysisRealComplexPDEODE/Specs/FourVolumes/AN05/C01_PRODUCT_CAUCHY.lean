import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CauchyKernel
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PowerCalculus
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section
open Complex Real
namespace FourVolumes.AN05.Expected

def productCauchy : Prop :=
  ∀ {n : ℕ} {a : Cn n} {r : Polyradius n} {U : Set (Cn n)} {f : Cn n → ℂ},
    closedPolydisc a r ⊆ U → ContinuousOn f U → SeparatelyHolomorphicOn f U →
    (∀ z ∈ polydisc a r,
      f z = 1 / (2 * π * I : ℂ)^n * orderedCircleIntegral a r.val (cauchyIntegrand f z)) ∧
    ∃ M : ℝ, IsGreatest ((fun w => ‖f w‖) '' distinguishedBoundary a r) M ∧
      ∃ c : MultiIndex n → ℂ, HasPolydiscSeries f c a r ∧
        (∀ α, c α = mixedDeriv α f a / (multiFactorial α : ℂ) ∧ ‖c α‖ ≤ M / radiusPow r α) ∧
        ∀ s : Polyradius n, (∀ j, s.val j < r.val j) →
          TendstoUniformlyOn (fun t : Finset (MultiIndex n) => fun z =>
            ∑ α ∈ t, c α * multiPow (z - a) α) f Filter.atTop (closedPolydisc a s)

def holomorphicOfSeparate : Prop :=
  ∀ {n : ℕ} {U : Set (Cn n)} {f : Cn n → ℂ},
    ContinuousOn f U → SeparatelyHolomorphicOn f U → HolomorphicOn f U

def holomorphicOfCR : Prop :=
  ∀ {n : ℕ} {U : Set (Cn n)} {f : Cn n → ℂ}, IsOpen U → ContDiffOn ℝ 1 f U →
    (∀ z ∈ U, ∀ j, partialZBar j f z = 0) → HolomorphicOn f U

def holomorphicIff : Prop :=
  ∀ {n : ℕ} {U : Set (Cn n)} {f : Cn n → ℂ}, IsOpen U →
    (HolomorphicOn f U ↔ DifferentiableOn ℂ f U)

def holomorphicMapIff : Prop :=
  ∀ {n m : ℕ} {U : Set (Cn n)} {F : Cn n → Cn m}, IsOpen U →
    (HolomorphicMapOn F U ↔ DifferentiableOn ℂ F U)

def regroupHolomorphic : Prop :=
  ∀ {n m : ℕ} {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (e : E ≃L[ℂ] Cn n) (g : Cn m ≃L[ℂ] G)
    {U : Set (Cn n)} {F : Cn n → Cn m}, IsOpen U →
    (HolomorphicMapOn F U ↔ DifferentiableOn ℂ (g ∘ F ∘ e) (e ⁻¹' U))

end FourVolumes.AN05.Expected
