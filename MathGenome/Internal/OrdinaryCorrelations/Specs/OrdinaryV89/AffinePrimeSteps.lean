import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineSignedEmbedding

namespace OrdinaryV89.AffinePrimeStepsSpec

open LocalUniformity (finiteAverage primeBand)
open AffineSignedEmbeddingSpec (addresses innerMean)

/-- Lemma 19.3. The constant and threshold depend only on the fixed signed
slopes and their number. The absolute value is taken at each prime step. -/
def primeStepsStatement : Prop :=
  ∀ {l : ℕ} (d : Fin l → ℤ), 1 ≤ l → Function.Injective d →
    (∀ j, d j ≠ 0) →
    ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ, ∀ P : ℕ, P₀ ≤ P →
      ∀ (f : ℤ → ℂ) (v : Fin l → ℤ → ℂ),
        (∀ i ∈ (blockInterval P).integers, ‖f i‖ ≤ 1) →
        (∀ j a, a ∈ addresses P (d j) → ‖v j a‖ ≤ 1) →
        finiteAverage (primeBand P) (fun q => ‖innerMean P d f v (q : ℤ)‖) ≤
          C * blockGowers (l + 1) P f

end OrdinaryV89.AffinePrimeStepsSpec
