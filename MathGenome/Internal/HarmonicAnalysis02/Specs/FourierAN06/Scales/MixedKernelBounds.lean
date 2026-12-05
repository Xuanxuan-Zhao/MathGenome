import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.PeetreMaximal
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.Data.Int.Interval

open MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace Specs.FourierAN06.Scales.MixedKernelBounds

open Specs.AN06.Fourier (Euclidean Schwartz)
open Specs.FourierAN06.Scales.PeetreMaximal (frequencySupportIn scaledKernel)

noncomputable section

def besovNormType := ∀ {d : ℕ}, ℝ≥0∞ → ℝ≥0∞ → ℝ → (ℤ → Euclidean d → ℂ) → ℝ≥0∞

def triebelLizorkinNormType :=
  ∀ {d : ℕ}, ℝ≥0∞ → ℝ≥0∞ → ℝ → (ℤ → Euclidean d → ℂ) → ℝ≥0∞

def bandConvolutionType :=
  ∀ {d : ℕ}, Set ℤ → ℕ → (ℤ → ℤ → Schwartz d) →
    (ℤ → Euclidean d → ℂ) → ℤ → Euclidean d → ℂ

def profilesBoundedByType := ∀ {d : ℕ}, (ℤ → ℤ → Schwartz d) → (ℕ → ℕ → ℝ≥0) → Prop

/-- The extended Besov sequence norm. Arrays on fewer scales are extended by zero. -/
def besovNorm {d : ℕ} (p q : ℝ≥0∞) (s : ℝ)
    (g : ℤ → Euclidean d → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun j : ℤ => ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
    eLpNorm (g j) p volume) q Measure.count

/-- The extended Triebel–Lizorkin sequence norm. Counting measure gives a
supremum on the scale index when the inner exponent is infinite. -/
def triebelLizorkinNorm {d : ℕ} (p q : ℝ≥0∞) (s : ℝ)
    (g : ℤ → Euclidean d → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun x => eLpNorm (fun j : ℤ => ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
    ‖g j x‖ₑ) q Measure.count) p volume

/-- The kernel profile in slot `(k,r)` acts from input scale `k+r` to output scale
`k` and is dilated at the input scale. The output is extended by zero off `I`. -/
def bandConvolution {d : ℕ} (I : Set ℤ) (N : ℕ) (L : ℤ → ℤ → Schwartz d)
    (g : ℤ → Euclidean d → ℂ) : ℤ → Euclidean d → ℂ := by
  classical
  exact fun k => if k ∈ I then
    fun x => ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Specs.AN06.Convolution.convolution (scaledKernel (k + r) (L k r)) (g (k + r)) x
    else 0

/-- Uniform Schwartz seminorm bounds for the profiles before dilation. -/
def profilesBoundedBy {d : ℕ} (L : ℤ → ℤ → Schwartz d)
    (B : ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ m n k r, SchwartzMap.seminorm ℝ m n (L k r) ≤ B m n

/-- Here and below one may take `I = Set.univ` for homogeneous arrays or
`I = Set.Ici 0` for inhomogeneous arrays. At scale zero the kernel and
frequency support conditions are those of a single undilated ball piece. -/
def besovEstimateType : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (s : ℝ) (N : ℕ) (p q : ℝ≥0∞), 1 ≤ p → 1 ≤ q →
    ∀ B : ℕ → ℕ → ℝ≥0, ∃ A : ℝ≥0, 0 < A ∧
      ∀ (I : Set ℤ) (L : ℤ → ℤ → Schwartz d) (g : ℤ → Euclidean d → ℂ),
        profilesBoundedBy L B →
        (∀ j, j ∉ I → g j = 0) →
        (∀ j, MemLp (g j) p volume) →
        besovNorm p q s (bandConvolution I N L g) ≤ (A : ℝ≥0∞) * besovNorm p q s g

def triebelLizorkinEstimateType : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (s C : ℝ), 0 < C →
    ∀ (N : ℕ) (p q : ℝ≥0∞) [Fact (1 ≤ p)], p < ⊤ → 1 ≤ q →
    ∀ B : ℕ → ℕ → ℝ≥0, ∃ A : ℝ≥0, 0 < A ∧
      ∀ (I : Set ℤ) (L : ℤ → ℤ → Schwartz d) (g : ℤ → Euclidean d → ℂ),
        profilesBoundedBy L B →
        (∀ j, j ∉ I → g j = 0) →
        (∀ j, ContDiff ℝ ∞ (g j)) →
        ∀ hg : ∀ j, MemLp (g j) p volume,
          (∀ j, frequencySupportIn ((hg j).toLp (g j)) (C * (2 : ℝ) ^ j)) →
          triebelLizorkinNorm p q s (bandConvolution I N L g) ≤
            (A : ℝ≥0∞) * triebelLizorkinNorm p q s g

end

end Specs.FourierAN06.Scales.MixedKernelBounds
