import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvSize
import Mathlib.Algebra.Order.Round
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

open scoped Pointwise

namespace LocalUniformity.InvGraphSpec

noncomputable section
open Classical in
/-- The tuples in the four domains satisfying the original approximate additive relation. -/
def approximateQuadruples {d : ℕ} (H : Fin 4 → Finset ℕ)
    (f : Fin 4 → ℕ → Fin d → ℝ) (ε : Fin d → ℝ) : Finset (Fin 4 → ℕ) :=
  (Fintype.piFinset H).filter fun h =>
    h 0 + h 1 = h 2 + h 3 ∧
    ∀ i, |f 0 (h 0) i + f 1 (h 1) i - f 2 (h 2) i - f 3 (h 3) i| ≤ ε i

/-- Coordinatewise rounding in the prescribed units. -/
def rounded {d : ℕ} (ε : Fin d → ℝ) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  ε i * (round (x i / ε i) : ℝ)

open Classical in
/-- A graph retains the integer base coordinate. -/
def roundedGraph {d : ℕ} (H : Finset ℕ) (f : ℕ → Fin d → ℝ)
    (ε : Fin d → ℝ) : Finset (ℤ × (Fin d → ℝ)) :=
  H.image fun (h : ℕ) => ((h : ℤ), rounded ε (f h))

open Classical in
/-- Exact agreement after translation of the fourth rounded map. -/
def exactQuadruples {d : ℕ} (H : Fin 4 → Finset ℕ)
    (f : Fin 4 → ℕ → Fin d → ℝ) (ε c : Fin d → ℝ) : Finset (Fin 4 → ℕ) :=
  (approximateQuadruples H f ε).filter fun h =>
    rounded ε (f 0 (h 0)) + rounded ε (f 1 (h 1)) =
      rounded ε (f 2 (h 2)) + (rounded ε (f 3 (h 3)) + c)

open Classical in
/-- The graph extraction used in Lemma P.1, with a single enlarged bound for all stages. -/
def extractionStatement : Prop :=
  ∀ (Cdim Cin L : ℕ), ∃ Cout : ℕ,
  ∀ (A : ℝ) (N d : ℕ), 2 ≤ A → 0 < N →
    InvSizeSpec.ControlledCount A Cdim d →
    ∀ (H : Fin 4 → Finset ℕ) (f : Fin 4 → ℕ → Fin d → ℝ) (ε : Fin d → ℝ),
      (∀ j, H j ⊆ initialSegment N) → (∀ i, 0 < ε i) →
      (N : ℝ)^3 / InvSizeSpec.Q A Cin ≤ (approximateQuadruples H f ε).card →
      let Q := InvSizeSpec.Q A Cout
      let B := roundedGraph (H 0) (f 0) ε
      (∃ z : Fin d → ℤ, (N : ℝ)^3 / Q ≤
        (exactQuadruples H f ε (fun i => ε i * z i)).card) ∧
      (N : ℝ)^3 / Q ≤ Finset.addEnergy B B ∧
      ∃ B' : Finset (ℤ × (Fin d → ℝ)), B' ⊆ B ∧ (N : ℝ) / Q ≤ B'.card ∧
        ((B' - B').card : ℝ) ≤ Q * N ∧
        ∀ j l : ℕ, j ≤ L → l ≤ L → ((j • B' - l • B').card : ℝ) ≤ Q * N

end
end LocalUniformity.InvGraphSpec
