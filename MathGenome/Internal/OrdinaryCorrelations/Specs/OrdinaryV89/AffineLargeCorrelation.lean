import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRecover
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffinePhaseAverage

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OrdinaryV89.AffineLargeCorrelationSpec

open AffineRecords AffineModelSpec AffinePredictionSpec AffineRecoverSpec

noncomputable section

/-- The array after replacing each signed shifted reading by the zero-extended
prediction. The label can be fixed before exposing the row phases. -/
def predictedArray {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
    {A : Model v} (d : CorrelationData k) {B : ℕ} {P J : ℕ+} {ν : Measure Aux}
    (D : VectorPrediction A d.period B P J ν) :
    Fin D.context.messageCount.val → Sample k Aux → Nat.Primes → Fin (P * J).val → ℂ :=
  fun m x q i => recoveryWeight A d q i.val x.1 *
    ∏ j, zeroExtendWord (D.decode m x j) ((i.val : ℤ) + (q.val : ℤ) * d.shifts j)

/-- The expectation of the full interval mean in (lowerpublic). -/
def fullCorrelation {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
    {A : Model v} (d : CorrelationData k) {B : ℕ} {P J : ℕ+} {ν : Measure Aux}
    (D : VectorPrediction A d.period B P J ν) : ℂ :=
  ∫ x, primeMean ℂ (largePrimes P) (fun q =>
    intervalMean ℂ P J (predictedArray d D (D.context.message x) x q)) ∂law A P ν

/-- Along any simultaneous vector prediction with the stated asymptotic message
and discrepancy bounds, the large primes retain at least half the original
correlation in modulus. -/
def lowerCorrelationStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (d : CorrelationData k) (B : ℕ),
    AdmissibleB B →
    ∀ (Aux : ℕ → Type) [∀ n, MeasurableSpace (Aux n)]
      (P J : ℕ → ℕ+) (ν : ∀ n, Measure (Aux n))
      (D : ∀ n, VectorPrediction A d.period B (P n) (J n) (ν n))
      (M : ℕ → ℕ+) (γ : ℂ),
      correlation A d = γ →
      Tendsto (fun n => (P n).val) atTop atTop →
      Tendsto (fun n => (J n).val) atTop atTop →
      (∀ n, ∀ᵐ x ∂law A (P n) (ν n),
        (conditionalMessageSupport (D n).context x).card ≤ (M n).val) →
      Tendsto (fun n => Real.log (M n).val / ((P n).val / Real.log (P n).val)) atTop (𝓝 0) →
      Tendsto (fun n => combinedError (D n)) atTop (𝓝 0) →
      ‖γ‖ / 2 ≤ liminf (fun n => ‖fullCorrelation d (D n)‖) atTop

end

end OrdinaryV89.AffineLargeCorrelationSpec
