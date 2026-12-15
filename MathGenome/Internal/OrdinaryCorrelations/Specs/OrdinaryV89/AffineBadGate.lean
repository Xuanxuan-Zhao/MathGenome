import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineGates
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineGroups

open Filter MeasureTheory

namespace OrdinaryV89.AffineBadGateSpec

open AffineCentreSpec AffineGatesSpec AffineGroupsSpec

/-- Equation (badgate) in Lemma 18.3. The tolerance formulation applies to
every family of partitions whose group masses tend to the prescribed beta,
and is uniform over intervals satisfying the fixed reciprocal-mass bound. -/
def badGateStatement : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 10 →
    ∃ Λ : ℝ, 10 < Λ ∧ ∀ lam : ℝ, Λ ≤ lam → ∀ massConstant : ℝ, 0 < massConstant →
      ∀ (r : ℕ) (readings : Fin r → Reading), 0 < r →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ᶠ Y in atTop, ∀ T₀ : ℝ, intervalMassBound massConstant lam Y T₀ →
            let P := primeWindow lam Y
            let K := productLength Y
            let b := cutoffCount lam
            let E := divisorSet P K T₀
            ∀ partition : PrimePartition P r (extraCount lam),
              (∀ i, |reciprocalSum (partition.groups i) - beta lam r| < δ) →
              (∫ z in {z | gateAverage partition readings E b z < gateConstant lam r / 2},
                centreWeight E P b z ∂ProfiniteInt.haar) ≤ η / 10 + ε

end OrdinaryV89.AffineBadGateSpec
