import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.AffineSignCount
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory ProbabilityTheory

namespace ArithmeticShiftLaws.ColourBlock.Specs

/-- The joint law of independent uniform choices of a colour at each prime. -/
noncomputable def colourLaw (P : Finset ℕ) (k : ℕ) : Measure (P → Fin k) :=
  Measure.pi fun _ : P => uniformOn (Set.univ : Set (Fin k))

/-- Reciprocal mass in one colour minus its uniform share of the total. -/
noncomputable def discrepancy {P : Finset ℕ} {k : ℕ}
    (colour : P → Fin k) (i : Fin k) (f : P → ℝ) : ℝ :=
  (∑ p : P, (f p / (p.val : ℝ)) * (if colour p = i then 1 else 0)) -
    (1 / (k : ℝ)) * ∑ p : P, f p / (p.val : ℝ)

def InBlock (l : ℕ) (P : Finset ℕ) : Prop :=
  ∀ p ∈ P, p.Prime ∧ l ≤ p ∧ p < 2 * l

noncomputable def initialWeight {P : Finset ℕ} (x : ℝ) (p : P) : ℝ :=
  if (p.val : ℝ) ≤ x then 1 else 0

noncomputable def thresholdWeight {P : Finset ℕ} {d : ℕ} (a : P → Fin d → ℝ)
    (u : Fin d → ℝ) (c s : ℝ) (p : P) : ℝ :=
  if s < |∑ j : Fin d, u j * a p j - c * Real.log (p.val : ℝ)| then 1 else 0

noncomputable def cosineWeight {P : Finset ℕ} (v : ℝ) (p : P) : ℝ :=
  1 - Real.cos (v * Real.log (p.val : ℝ))

/-- The endpoints of the grid are −l and l, and consecutive points are l⁻² apart. -/
noncomputable def gridPoint (l : ℕ) (j : Fin (2 * l ^ 3 + 1)) : ℝ :=
  -(l : ℝ) + (j.val : ℝ) / (l : ℝ) ^ 2

def DiscrepancyTail : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (l k : ℕ) (P : Finset ℕ),
    2 ≤ l → 0 < k → InBlock l P →
    ∀ (i : Fin k) (f : P → ℝ), (∀ p, 0 ≤ f p ∧ f p ≤ 2) →
    ∀ z : ℝ, 0 < z →
    (colourLaw P k).real {colour | z ≤ |discrepancy colour i f|} ≤
      2 * Real.exp (-c₀ * (l : ℝ) * z ^ 2)

def GridCovers : Prop :=
  ∀ (l : ℕ), 2 ≤ l → ∀ v : ℝ, |v| ≤ (l : ℝ) →
    ∃ j : Fin (2 * l ^ 3 + 1),
      |gridPoint l j| ≤ (l : ℝ) ∧ |v - gridPoint l j| ≤ 1 / (l : ℝ) ^ 2

def BalancedBlock : Prop :=
  ∀ (d k : ℕ), 0 < k → ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) (P : Finset ℕ), 2 ≤ l → InBlock l P →
    ∀ (a : P → Fin d → ℝ), ∃ colour : P → Fin k,
      let B := C * Real.sqrt (Real.log (2 * (l : ℝ)) / (l : ℝ))
      (∀ (i : Fin k) (x : ℝ), 1 ≤ x → |discrepancy colour i (initialWeight x)| ≤ B) ∧
      (∀ (i : Fin k) (u : Fin d → ℝ) (c s : ℝ), 0 ≤ s →
        |discrepancy colour i (thresholdWeight a u c s)| ≤ B) ∧
      (∀ (i : Fin k) (j : Fin (2 * l ^ 3 + 1)),
        |discrepancy colour i (cosineWeight (gridPoint l j))| ≤ B)

end ArithmeticShiftLaws.ColourBlock.Specs
