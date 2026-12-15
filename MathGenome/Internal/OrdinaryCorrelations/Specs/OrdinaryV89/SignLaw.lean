import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SignSymmetry
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDisintegration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal ProbabilityTheory

namespace OrdinaryV89.SignLawSpec

open SingleSignSpec SignSymmetrySpec
open ApDisintegration.Specs (Disintegrates)

universe u

noncomputable section

/-- The conditioning kernel retains the observed magnitudes as parameters.
At a zero magnitude the two atoms in that coordinate coincide. -/
def conditionalSignLawStatement : Prop :=
  ∀ (r : ℕ) (B : AffineObservations r), RealTargets B →
    Function.Injective (fun i => (B.forms i).ratio) → (∀ i, E (B.factors i)) →
    ∀ (k : ℕ) (Z : AffineObservations k),
      (∀ i j, (B.forms i).ratio ≠ (Z.forms j).ratio) →
      ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
        [MeasurableSpace Y] [BorelSpace Y]
        (T : Y → Y), Continuous T → LocalUniformity.HasZeroOrbitBallEntropy T →
        ∀ (y : Y) (μ : ProbabilityMeasure (SignVector r × ((Fin k → ↥K) × Y)))
          (l : Filter ℕ) [l.NeBot], l ≤ atTop →
          Tendsto (empiricalLaw (fun n : ℕ => (targetPoint B n, Z.point n, (T^[n]) y))) l (𝓝 μ) →
          ∃ κ : Kernel ((Fin r → Magnitude) × ((Fin k → ↥K) × Y)) (SignVector r),
            IsMarkovKernel κ ∧
            Disintegrates (μ : Measure _) (fun p => (magnitude p.1, p.2)) Prod.fst κ ∧
            ∀ p, κ p = Measure.pi (fun i : Fin r =>
              (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (positivePoint (p.1 i)) +
                Measure.dirac (negative (positivePoint (p.1 i)))))

/-- Magnitudes and targets have full empirical limits in the absence of observations. -/
def unobservedLawsStatement : Prop :=
  magnitudeLawConvergenceStatement ∧ targetLawConvergenceStatement

abbrev reciprocal : ArithmeticSequence := fun n => (n : ℂ)⁻¹

/-- A strictly positive completely multiplicative example whose limiting law is
concentrated at zero. -/
def positiveTargetZeroLimitStatement : Prop :=
  CompletelyMultiplicative reciprocal ∧ E reciprocal ∧
    (∀ n : ℕ, 0 < n → 0 < (reciprocal n).re ∧ (reciprocal n).im = 0) ∧
    ∃ hb : OneBounded reciprocal,
      Tendsto (empiricalLaw (fun n : ℕ => signedPoint reciprocal hb (n : ℤ))) atTop
        (𝓝 (⟨Measure.dirac (⟨0, by norm_num⟩ : SignedUnit), inferInstance⟩ :
          ProbabilityMeasure SignedUnit))

/-- A fair real sign viewed as a complex random variable has zero conditional
first moment with no observations and constant unit magnitude. Rotation by
the imaginary unit changes its law. -/
def zeroMomentNonuniformPhaseStatement : Prop :=
  let μ : Measure ℂ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (1 : ℂ) + Measure.dirac (-1 : ℂ))
  IsProbabilityMeasure μ ∧ (∀ᵐ z ∂μ, ‖z‖ = 1) ∧
    μ[(fun z : ℂ => z) | ⊥] = 0 ∧
    μ.map (fun z => Complex.I * z) ≠ μ

end

end OrdinaryV89.SignLawSpec
