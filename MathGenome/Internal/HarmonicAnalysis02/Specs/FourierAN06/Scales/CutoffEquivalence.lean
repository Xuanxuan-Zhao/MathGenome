import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.DyadicReconstruction
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.MixedKernelBounds

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Specs.FourierAN06.Scales

open Specs.AN06.Fourier
open MixedKernelBounds (bandConvolution profilesBoundedBy)
open PeetreMaximal (scaledKernel)

noncomputable section

/-- The convolution kernel whose Fourier transform is the given symbol. -/
def cutoffKernel {d : ℕ} (a : CompactSymbol d) : Schwartz d :=
  (schwartzFourier d).symm (a.compactSupport.toSchwartzMap a.smooth)

/-- Extend a nonnegative scale array to the integer scales by zero. -/
def extendScales {E : Type*} [Zero E] (v : ℕ → E) (j : ℤ) : E :=
  if 0 ≤ j then v j.toNat else 0

/-- Data of the finite-band convolution identity for a change of resolution. -/
def CutoffAssembly {d : ℕ} {X : Type*} (I : Set ℤ)
    (a b : ℤ → CompactSymbol d) (g u : X → ℤ → Euclidean d → ℂ) : Prop :=
  ∃ (N : ℕ) (C : ℝ) (L : ℤ → ℤ → Schwartz d) (B : ℕ → ℕ → ℝ≥0),
    0 < C ∧ profilesBoundedBy L B ∧
    (∀ j ∈ I, tsupport (a j : Euclidean d → ℂ) ⊆ Metric.closedBall 0 (C * (2 : ℝ) ^ j)) ∧
    (∀ j k, j ∈ I → k ∈ I → j - k ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) →
      Disjoint (tsupport (a j : Euclidean d → ℂ)) (tsupport (b k : Euclidean d → ℂ))) ∧
    (∀ k ∈ I, ∀ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      scaledKernel (k + r) (L k r) = (cutoffKernel (b k) : Euclidean d → ℂ)) ∧
    ∀ T, u T = bandConvolution I N L (g T)

def inhomogeneousCutoffAssemblyType : Prop :=
  ∀ {d : ℕ} (a b : InhomogeneousResolution d),
    CutoffAssembly (Ici 0) (fun j => a.symbol j.toNat) (fun j => b.symbol j.toNat)
      (fun T => extendScales (fun j => inhomogeneousBlockFun a j T))
      (fun T => extendScales (fun j => inhomogeneousBlockFun b j T))

def homogeneousCutoffAssemblyType : Prop :=
  ∀ {d : ℕ} (a b : HomogeneousResolution d),
    CutoffAssembly univ (fun j => a.annular.toCompactSymbol.dyadicDilate j)
      (fun j => b.annular.toCompactSymbol.dyadicDilate j)
      (fun T j => homogeneousBlockFun a j T) (fun T j => homogeneousBlockFun b j T)

/-- Uniform two-sided comparison of extended norms on the same ambient space. -/
def EquivalentDyadicNorms {X : Type*} (f g : X → ℝ≥0∞) : Prop :=
  ∃ A B : ℝ≥0, 0 < A ∧ 0 < B ∧ ∀ T,
    g T ≤ (A : ℝ≥0∞) * f T ∧ f T ≤ (B : ℝ≥0∞) * g T

def inhomogeneousBesovCutoffEquivalenceType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (a b : InhomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
    1 ≤ p → 1 ≤ q →
    EquivalentDyadicNorms (inhomogeneousBesovNorm a s p q) (inhomogeneousBesovNorm b s p q)

def homogeneousBesovCutoffEquivalenceType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (a b : HomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
    1 ≤ p → 1 ≤ q →
    EquivalentDyadicNorms (homogeneousBesovNorm a s p q) (homogeneousBesovNorm b s p q)

def inhomogeneousTriebelLizorkinCutoffEquivalenceType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (a b : InhomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
    1 ≤ p → p < ∞ → 1 ≤ q →
    EquivalentDyadicNorms (inhomogeneousTriebelLizorkinNorm a s p q)
      (inhomogeneousTriebelLizorkinNorm b s p q)

def homogeneousTriebelLizorkinCutoffEquivalenceType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (a b : HomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
    1 ≤ p → p < ∞ → 1 ≤ q →
    EquivalentDyadicNorms (homogeneousTriebelLizorkinNorm a s p q)
      (homogeneousTriebelLizorkinNorm b s p q)

end

end Specs.FourierAN06.Scales
