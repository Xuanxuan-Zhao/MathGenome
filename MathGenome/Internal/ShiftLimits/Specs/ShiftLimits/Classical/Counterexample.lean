import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.Nonmultiplicative
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.Prediction
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.RandomCorrelation

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.Classical.CounterexampleSpec

open OrdinaryV89
open OrdinaryV89.NonmultiplicativeSpec (Signs ShiftCancellation)
open OrdinaryV89.PredictionSpec (squaredLossDifference)
open OrdinaryV89.RandomCorrelationSpec
open Specs.OrdinaryV89.ApSampling (unitLaw)

/-- The prime-sign construction, its square-pair second moment, and simultaneous
ordinary cancellation for all finite nonempty families of distinct natural shifts. -/
def randomPrimeCorrelationsStatement : Prop :=
  Extension ∧ FinitePrimeLaw ∧ SecondMomentIdentity ∧ SecondMomentBound ∧
  (∀ (k : ℕ) (h : Fin (k + 1) → ℕ), Function.Injective h →
    Summable (fun j : ℕ => ∫ x, |correlationMean h (j ^ 4) x| ^ 2 ∂unitLaw)) ∧
  (∀ᵐ x ∂unitLaw, ∀ (k : ℕ) (h : Fin (k + 1) → ℕ), Function.Injective h →
    Tendsto (fun N : ℕ => correlationMean h N x) atTop (𝓝 0))

/-- The translated sign sequence passes the cube tests and is recovered exactly
by the coordinate predictor from the permitted observation at `n+1`. -/
def counterexampleStatement : Prop :=
  ∃ g u : ArithmeticSequence,
    CompletelyMultiplicative g ∧ Signs g ∧ ShiftCancellation g ∧
    g 2 = 1 ∧ g 3 = 1 ∧ g 7 = -1 ∧
    (∀ n : ℕ, 0 < n → u n = g (n + 1)) ∧
    Signs u ∧ ShiftCancellation u ∧ B u ∧ U u ∧ C u ∧
    u 2 * u 3 = 1 ∧ u 6 = -1 ∧ u 2 * u 3 ≠ u 6 ∧ ¬ Multiplicative u ∧
    (∀ n : ℕ, 0 < n → u n * g (n + 1) = 1) ∧
    (∃ F : ExternalObservations 1, (F.forms 0).a = 1 ∧ (F.forms 0).c = 1 ∧
      F.factors 0 = g ∧ (∀ n : ℕ, 0 < n → (F.point (n : ℤ) 0 : ℂ) = u n) ∧
      ∃ G : C(Fin 1 → ↥K, ℂ),
        (∀ z, G z = (z 0 : ℂ)) ∧
        ∀ N : ℕ, 0 < N → squaredLossDifference u F G N = -1) ∧
    ¬ P u

end ShiftLimits.Classical.CounterexampleSpec
