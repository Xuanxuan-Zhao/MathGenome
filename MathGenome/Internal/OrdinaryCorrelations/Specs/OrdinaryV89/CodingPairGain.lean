import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingPairData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingBins
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApResidueLaws

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OrdinaryV89.CodingPairGainSpec

open CodingPairDataSpec CodingDrawsSpec

noncomputable section

def symmetryStatement : Prop :=
  ∀ {H : ℕ} {C : ℝ} (r q : PrimePair H C), pairCoefficient r q = pairCoefficient q r

def columnBoundStatement : Prop :=
  ∀ {H : ℕ} {C : ℝ} (q : PrimePair H C), ∑ r : PrimePair H C, pairCoefficient r q ≤ 1

def productComparisonStatement : Prop :=
  ∀ {H : ℕ} {C : ℝ} (r q : PrimePair H C), pairBinIndex r = pairBinIndex q →
    1 / 4 ≤ (pairProduct q : ℝ) / pairProduct r ∧
    (pairProduct q : ℝ) / pairProduct r ≤ 4

def sizeComparisonStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ C D : ℝ, 1 < D → D + 20 < C →
    ∀ᶠ H : ℕ in atTop,
      ∀ r q : PrimePair H C, pairBinIndex r = pairBinIndex q →
        (pairBinSize q : ℝ) ≤ K * (pairBinSize r : ℝ) ∧
        (pairBinSize r : ℝ) ≤ K * (pairBinSize q : ℝ)

/-- The canonical finite-valuation representative is used on the conull set
where all pool coordinates are nonzero. -/
def gainBoundsStatement : Prop :=
  ∀ (H : ℕ) (C : ℝ) (b : ℕ), ∀ z : ProfiniteInt,
    (∀ p ∈ pool H C, z p ≠ 0) → 0 ≤ gainWeight H C b z ∧ gainWeight H C b z ≤ 1

/-- At a zero pool coordinate the source denominator has infinite valuation.
Extend the finite-valuation representative with the resulting value zero. -/
def boundedGainWeight (H : ℕ) (C : ℝ) (b : ℕ) (z : ProfiniteInt) : ℝ := by
  classical
  exact if ∀ p ∈ pool H C, z p ≠ 0 then gainWeight H C b z else 0

def gainPointwiseStatement : Prop :=
  ∀ (H : ℕ) (C : ℝ) (b : ℕ),
    Measurable (boundedGainWeight H C b) ∧
    (∀ z : ProfiniteInt, 0 ≤ boundedGainWeight H C b z ∧ boundedGainWeight H C b z ≤ 1) ∧
    boundedGainWeight H C b =ᵐ[ProfiniteInt.haar] gainWeight H C b


def gainLowerStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ C D : ℝ, 1 < D → D + 20 < C →
    ∀ᶠ H : ℕ in atTop, ∀ b : ℕ, AdmissibleMultiplier H C b →
      c ≤ ∫ z, gainWeight H C b z ∂ProfiniteInt.haar

end

end OrdinaryV89.CodingPairGainSpec
