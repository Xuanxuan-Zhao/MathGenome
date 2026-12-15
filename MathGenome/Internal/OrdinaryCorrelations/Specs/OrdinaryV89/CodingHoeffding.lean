import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory

namespace OrdinaryV89.CodingHoeffding.Specs

/-- Average over the summands for one hypothetical message. -/
noncomputable def average {m : ℕ} {Ω : Type*} (Y : Fin m → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i, Y i ω) / (m : ℝ)

/-- The event is formed before the actual message is substituted. -/
def exceptional {m K : ℕ} {Ω : Type*} (X : Fin K → Fin m → Ω → ℝ) (δ : ℝ) :
    Set Ω :=
  {ω | ∃ j, δ < |average (X j) ω|}

noncomputable def tailBound (m K : ℕ) (R δ : ℝ) : ℝ :=
  2 * (K : ℝ) * Real.exp (-(m : ℝ) * δ ^ 2 / (2 * R ^ 2))

/-- Centering and independence are required separately for each fixed message. -/
def FamilyHypotheses {Ω : Type*} [MeasurableSpace Ω] {m K : ℕ}
    (μ : Measure Ω) (X : Fin K → Fin m → Ω → ℝ) (R : ℝ) : Prop :=
  ∀ j, iIndepFun (X j) μ ∧
    (∀ i, AEMeasurable (X j i) μ) ∧
    (∀ i, ∫ ω, X j i ω ∂μ = 0) ∧
    ∀ i, ∀ᵐ ω ∂μ, |X j i ω| ≤ R

/-- Concentration on a single probability law, with an arbitrary measurable selector. -/
def MessageBounds : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m K : ℕ}, 0 < m → 0 < K →
    ∀ (X : Fin K → Fin m → Ω → ℝ) (R δ : ℝ), 0 < R → 0 < δ →
    FamilyHypotheses μ X R →
    μ.real (exceptional X δ) ≤ tailBound m K R δ ∧
      ∀ J : Ω → Fin K, AEMeasurable J μ →
        (∫ ω, |average (X (J ω)) ω| ∂μ) ≤ δ + R * tailBound m K R δ

/-- The conditional laws are taken given the background alone. The joint law
can include the actual message in its sample coordinate, with any dependence. -/
def ConditionalMessageBounds : Prop :=
  ∀ {B Ω : Type*} [MeasurableSpace B] [MeasurableSpace Ω]
    (ν : Measure B) [IsProbabilityMeasure ν] (κ : Kernel B Ω) [IsMarkovKernel κ]
    {m K : ℕ}, 0 < m → 0 < K →
    ∀ (X : B → Fin K → Fin m → Ω → ℝ) (R δ : ℝ), 0 < R → 0 < δ →
    (∀ j i, Measurable (fun p : B × Ω => X p.1 j i p.2)) →
    (∀ᵐ b ∂ν, FamilyHypotheses (κ b) (X b) R) →
    (∀ᵐ b ∂ν, (κ b).real (exceptional (X b) δ) ≤ tailBound m K R δ) ∧
      ∀ J : B × Ω → Fin K, Measurable J →
        (∀ᵐ b ∂ν, (∫ ω, |average (X b (J (b, ω))) ω| ∂κ b) ≤
          δ + R * tailBound m K R δ) ∧
        (∫ p, |average (X p.1 (J p)) p.2| ∂(ν ⊗ₘ κ)) ≤
          δ + R * tailBound m K R δ

end OrdinaryV89.CodingHoeffding.Specs
