import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.Kernels
import Mathlib.Basic.Real.ConjExponents
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Realization of the radial and maximal truncations

Native Lebesgue measure is used throughout. The input functions are representatives
of Lebesgue classes, and the integral at a positive radius is defined at every
center.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Specs.AN06.SingularIntegrals

open Specs.AN06.Fourier (Euclidean)

noncomputable section

def cutoffKernelType : Type := ∀ {d : ℕ}, Kernel d → ℝ → Euclidean d → Euclidean d → ℂ

def cutoffKernel : cutoffKernelType := fun K ε x =>
  {y | ε < ‖x - y‖}.indicator (K x)

def cutoffKernelLinftyType : Prop :=
  ∀ {d : ℕ} {K : Kernel d} {A : ℝ≥0},
    KernelMeasurable K → KernelSize K A →
    ∀ {ε : ℝ}, 0 < ε → ∀ x,
      MemLp (cutoffKernel K ε x) ∞ volume ∧
      eLpNorm (cutoffKernel K ε x) ∞ volume ≤ ENNReal.ofReal ((A : ℝ) / ε ^ d)

def cutoffKernelLpType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (A : ℝ≥0) {q : ℝ≥0∞}, 1 < q → q < ∞ →
    ∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ≥0,
      ∀ {K : Kernel d}, KernelMeasurable K → KernelSize K A → ∀ x,
        MemLp (cutoffKernel K ε x) q volume ∧
        eLpNorm (cutoffKernel K ε x) q volume ≤ (C : ℝ≥0∞)

def radialTruncationIntegrableType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {K : Kernel d} {A : ℝ≥0},
    KernelMeasurable K → KernelSize K A →
    ∀ {p : ℝ≥0∞}, 1 ≤ p → p < ∞ → ∀ {f : Euclidean d → ℂ},
      MemLp f p volume → ∀ {ε : ℝ}, 0 < ε → ∀ x,
        IntegrableOn (fun y => K x y * f y) {y | ε < ‖x - y‖} volume

def radialTruncationCongrAeType : Prop :=
  ∀ {d : ℕ} (K : Kernel d) {f g : Euclidean d → ℂ},
    f =ᵐ[volume] g → ∀ ε x, radialTruncation K f ε x = radialTruncation K g ε x

def maximalTruncationCongrAeType : Prop :=
  ∀ {d : ℕ} (K : Kernel d) {f g : Euclidean d → ℂ},
    f =ᵐ[volume] g → maximalTruncation K f = maximalTruncation K g

def radialTruncationMeasurableType : Prop :=
  ∀ {d : ℕ} {K : Kernel d}, KernelMeasurable K → ∀ {f : Euclidean d → ℂ},
    AEStronglyMeasurable f volume → ∀ {ε : ℝ}, 0 < ε →
      Measurable (radialTruncation K f ε)

def radialTruncationContinuousRadiusType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {K : Kernel d} {A : ℝ≥0},
    KernelMeasurable K → KernelSize K A →
    ∀ {p : ℝ≥0∞}, 1 ≤ p → p < ∞ → ∀ {f : Euclidean d → ℂ},
      MemLp f p volume → ∀ x, ContinuousOn (fun ε => radialTruncation K f ε x) (Ioi 0)

def maximalTruncationEqRatType : Prop :=
  ∀ {d : ℕ} (K : Kernel d) (f : Euclidean d → ℂ) (x : Euclidean d),
    ContinuousOn (fun ε => radialTruncation K f ε x) (Ioi 0) →
    maximalTruncation K f x = ⨆ (r : ℚ) (_ : 0 < r), ‖radialTruncation K f (r : ℝ) x‖ₑ

def maximalTruncationMeasurableType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {K : Kernel d} {A : ℝ≥0},
    KernelMeasurable K → KernelSize K A →
    ∀ {p : ℝ≥0∞}, 1 ≤ p → p < ∞ → ∀ {f : Euclidean d → ℂ},
      MemLp f p volume → Measurable (maximalTruncation K f)

def radialTruncationLipschitzOneType : Prop :=
  ∀ {d : ℕ} {K : Kernel d} {A : ℝ≥0}, KernelMeasurable K → KernelSize K A →
    ∀ {ε : ℝ}, 0 < ε → ∀ {f g : Euclidean d → ℂ},
      ∀ (hf : MemLp f 1 volume) (hg : MemLp g 1 volume) x,
        ‖radialTruncation K f ε x - radialTruncation K g ε x‖ ≤
          ((A : ℝ) / ε ^ d) * ‖hf.toLp f - hg.toLp g‖

def radialTruncationLipschitzType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (A : ℝ≥0) {p : ℝ≥0∞}, 1 ≤ p → p < ∞ →
    ∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ≥0,
      ∀ {K : Kernel d}, KernelMeasurable K → KernelSize K A →
      ∀ {f g : Euclidean d → ℂ} (hf : MemLp f p volume) (hg : MemLp g p volume) x,
        ‖radialTruncation K f ε x - radialTruncation K g ε x‖ ≤
          (C : ℝ) * ‖hf.toLp f - hg.toLp g‖

def radialTruncationTendstoUniformlyType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {K : Kernel d} {A : ℝ≥0},
    KernelMeasurable K → KernelSize K A →
    ∀ {p : ℝ≥0∞} (hp : 1 ≤ p), p < ∞ →
    ∀ (u : ℕ → Euclidean d → ℂ) (hu : ∀ n, MemLp (u n) p volume)
      {f : Euclidean d → ℂ} (hf : MemLp f p volume),
      letI : Fact (1 ≤ p) := ⟨hp⟩
      Tendsto (fun n => (hu n).toLp (u n)) atTop (𝓝 (hf.toLp f)) →
      ∀ {ε : ℝ}, 0 < ε →
        TendstoUniformly (fun n => radialTruncation K (u n) ε)
          (radialTruncation K f ε) atTop

def maximalTruncationLeLiminfType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {K : Kernel d} {A : ℝ≥0},
    KernelMeasurable K → KernelSize K A →
    ∀ {p : ℝ≥0∞} (hp : 1 ≤ p), p < ∞ →
    ∀ (u : ℕ → Euclidean d → ℂ) (hu : ∀ n, MemLp (u n) p volume)
      {f : Euclidean d → ℂ} (hf : MemLp f p volume),
      letI : Fact (1 ≤ p) := ⟨hp⟩
      Tendsto (fun n => (hu n).toLp (u n)) atTop (𝓝 (hf.toLp f)) →
      ∀ x, maximalTruncation K f x ≤ liminf (fun n => maximalTruncation K (u n) x) atTop

end

end Specs.AN06.SingularIntegrals
