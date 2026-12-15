import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs
import Mathlib.NumberTheory.LSeries.Basic

open Filter
open scoped Topology

namespace Specs.OrdinaryV89.NegativeHigh

/-- The large-frequency case in the proof of Theorem 25.3. At the argument
shown here the (L)-series has the paper's exponent (-1-1/\log X+2it). -/
def NegativeHighEstimate : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (A : ℝ), 0 < A →
    ∀ {ι : Type} (l : Filter ι) (X t : ι → ℝ),
      Tendsto X l atTop →
      Tendsto (fun i => |2 * t i|) l atTop →
      (∀ᶠ i in l, |t i| ≤ X i ^ A) →
      Tendsto (fun i =>
        ‖LSeries (fun n => OrdinaryV89.characterSequence χ n ^ 2)
          ((↑(1 + 1 / Real.log (X i)) : ℂ) - (↑(2 * t i) : ℂ) * Complex.I)‖ /
          Real.log (X i)) l (𝓝 0)

end Specs.OrdinaryV89.NegativeHigh
