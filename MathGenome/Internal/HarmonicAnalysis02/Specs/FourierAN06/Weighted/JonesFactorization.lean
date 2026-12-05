import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.Muckenhoupt

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.FourierAN06.Weighted

open Specs.AN06.Geometry Specs.AN06.Weighted

/-- The two positive factors have characteristics bounded uniformly on each
bounded set of Muckenhoupt characteristics. -/
def JonesFactorizationUniform : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {p : ℝ}, 1 < p → ∀ B : ℝ≥0, 1 ≤ B →
    ∃ K : ℝ≥0, 1 ≤ K ∧ ∀ w : Point d → ℝ,
      isApValue p w → apCharacteristicValue p w ≤ (B : ℝ≥0∞) →
      ∃ u v : Point d → ℝ, isApValue 1 u ∧ isApValue 1 v ∧
        a1CharacteristicValue u ≤ (K : ℝ≥0∞) ∧
        a1CharacteristicValue v ≤ (K : ℝ≥0∞) ∧
        w =ᵐ[volume] fun x => u x * v x ^ (1 - p)

/-- The explicit product of the two factors is a weight with the stated bound. -/
def A1FactorProduct : Prop :=
  ∀ {d : ℕ} {p : ℝ} {u v : Point d → ℝ}, 1 < p → isApValue 1 u → isApValue 1 v →
    let w := fun x => u x * v x ^ (1 - p)
    isApValue p w ∧
      apCharacteristicValue p w ≤ a1CharacteristicValue u * a1CharacteristicValue v ^ (p - 1)

/-- Jones factorization for each positive locally integrable weight. -/
def JonesFactorizationIff : Prop :=
  ∀ {d : ℕ} {p : ℝ} {w : Point d → ℝ}, 1 < p → isWeightValue w →
    (isApValue p w ↔ ∃ u v : Point d → ℝ, isApValue 1 u ∧ isApValue 1 v ∧
      w =ᵐ[volume] fun x => u x * v x ^ (1 - p))

/-- The weighted geometric mean of two endpoint weights, including the endpoints. -/
def A1GeometricMean : Prop :=
  ∀ {d : ℕ} {θ : ℝ} {u v : Point d → ℝ}, 0 ≤ θ → θ ≤ 1 →
    isApValue 1 u → isApValue 1 v →
    let w := fun x => u x ^ (1 - θ) * v x ^ θ
    isApValue 1 w ∧
      a1CharacteristicValue w ≤ a1CharacteristicValue u ^ (1 - θ) * a1CharacteristicValue v ^ θ

end Specs.FourierAN06.Weighted
