import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.FixedRank
import Mathlib.Algebra.Order.Floor.Semiring

open D12Complex.OrderDivisorDefinitions D12Complex.ExponentCountingRank
open scoped ENNReal

namespace Specs.FourVolumeAnalysis.AN04

/-- AN04-C06-03. The test at rank p is summability at p + 1, including
when p + 1 equals the exponent of convergence. -/
def exponentAndCanonicalProductsType : Prop :=
  (∀ {ι : Type} (a : ι → ℂ), LocallyFiniteDivisor a → (∀ i, a i ≠ 0) →
    divisorExponent a = countingExponent a ∧
    ((¬ ∃ s, AdmissibleExponent a s) → divisorExponent a = ⊤) ∧
    (canonicalRank a = ⊤ ↔ ¬ ∃ q, RankSummable a q) ∧
    (∀ q : ℕ, canonicalRank a = (q : ℕ∞) ↔
      RankSummable a q ∧ ∀ p < q, ¬ RankSummable a p) ∧
    (∀ q : ℕ, canonicalRank a = (q : ℕ∞) →
      (q : ℝ≥0∞) ≤ divisorExponent a ∧ divisorExponent a ≤ ((q + 1 : ℕ) : ℝ≥0∞))) ∧
  (∀ {ι : Type} [Finite ι] (a : ι → ℂ),
    canonicalRank a = 0 ∧ divisorExponent a = 0) ∧
  fixedRankProductType ∧
  (∀ f : NonzeroEntireFunction, order f ≠ ⊤ →
    divisorExponent (zeroLocation f) ≤ order f ∧
    canonicalRank (zeroLocation f) ≤ (⌊(order f).toReal⌋₊ : ℕ∞))

end Specs.FourVolumeAnalysis.AN04
