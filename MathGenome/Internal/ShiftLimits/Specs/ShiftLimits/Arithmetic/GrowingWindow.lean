import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.EqualityChain
import Mathlib.Analysis.Real.Sqrt

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.GrowingWindowSpec

open ProcessSpec PowerDataSpec ArcSpec

/-- The eventwise total-variation estimate for a block at offset `p`. -/
def empiricalBlockOffsetBoundStatement : Prop :=
  ∀ (a : Path Circle) (K : ℕ+) (p ℓ : ℕ) (S : Set (Fin ℓ → Circle)), MeasurableSet S →
    let Q := (uniformPrefix K).map (fun n (i : Fin ℓ) => a ((n : ℤ) + p + (i : ℕ)))
    |(Q : Measure (Fin ℓ → Circle)).real S -
      (empiricalWordLaw a K ℓ : Measure (Fin ℓ → Circle)).real S| ≤ (p : ℝ) / (K : ℝ)

/-- A long empirical word has no larger limiting entropy per site than any
fixed block of its limiting process. In a joint limit this applies to the
component of interest. -/
def growingWindowUpperStatement : Prop :=
  ∀ (α : ℝ), IsArcLength α →
    ∀ (rows : ℕ → Path Circle) (K : ℕ → ℕ+) (X : ProcessLaw Circle),
      IsShiftLimitAlong rows K X →
      ∀ (m : ℕ → ℕ+), Tendsto (fun j => (m j : ℕ)) atTop atTop →
        Tendsto (fun j => (m j : ℝ) / (K j : ℝ)) atTop (𝓝 0) →
        ∀ ℓ : ℕ+,
          limsup (fun j => arcWordEntropy α (empiricalWordLaw (rows j) (K j) (m j : ℕ)) /
              (m j : ℝ)) atTop ≤ arcBlockEntropy α X (ℓ : ℕ) / (ℓ : ℝ)

/-- The growing-window asymptotic for a single choice of arithmetic data. -/
def WindowAsymptotic (α : ℝ) {f : Phase} {N : ℕ → ℕ+}
    (d : PowerData f N) (m : ℕ → ℕ+) : Prop :=
  Tendsto (fun j => (m j : ℕ)) atTop atTop ∧
  Tendsto (fun j => (m j : ℝ) / (selectedCutoffs d j : ℝ)) atTop (𝓝 0) ∧
  Tendsto (fun j =>
    arcWordEntropy α (empiricalWordLaw f.circleExtend (selectedCutoffs d j) (m j : ℕ)) /
      (m j : ℝ) - arcEntropy α (powerNoiseLaw d j)) atTop (𝓝 0)

def growingWindowIffStatement : Prop :=
  ∀ (α : ℝ), IsArcLength α →
    ∀ {f : Phase} {N : ℕ → ℕ+}, Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∀ d : PowerData f N,
      (∀ m, ArithmeticEntropyBound α d m) ↔ ∃ m, WindowAsymptotic α d m

def growingWindowSelectionStatement : Prop :=
  ∀ (α : ℝ), IsArcLength α →
    ∀ {f : Phase} {N : ℕ → ℕ+}, Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∀ d : PowerData f N, (∀ m, ArithmeticEntropyBound α d m) →
      ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
        ∃ m, WindowAsymptotic α d m ∧
          ∀ᶠ j in atTop, (m j : ℝ) ≤ min (b j) (Real.sqrt (selectedCutoffs d j : ℝ))

end ShiftLimits.GrowingWindowSpec
