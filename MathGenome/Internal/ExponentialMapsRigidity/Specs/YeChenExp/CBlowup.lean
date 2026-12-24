import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CDiffDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Limits
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Filter MeasureTheory Set
open scoped Topology

namespace Specs.YeChenExp.CBlowup

open Base (planeArea)
open CDiffDef (UniformDifferentiationOn)
open Specs.YeChenExp.Field (pullback LocallyL1ConvergesOn IsLebesguePoint)
open Limits (FreeUltrafilter freeFilter EventuallyBoundedBy)

/-- The compact integral error against the varying nearest-point value tends
to zero along the filter controlling the scales and distances. -/
def affine_blowup_error_type : Prop :=
  ∀ (l : Filter ℕ) (μ : ℂ → ℂ) (E : Set ℂ),
    AEMeasurable μ planeArea → (∀ z, ‖μ z‖ ≤ 1) →
    UniformDifferentiationOn μ E →
    ∀ (x a e : ℕ → ℂ), (∀ n, a n ≠ 0) → Tendsto a l (𝓝 0) →
      EventuallyBoundedBy l (fun n => Metric.infDist (x n) E) (fun n => ‖a n‖) →
      (∀ n, e n ∈ E ∧ dist (x n) (e n) = Metric.infDist (x n) E) →
      ∀ ⦃K : Set ℂ⦄, IsCompact K →
        Tendsto (fun n => ∫ z in K,
          ‖pullback (fun w => x n + a n * w) μ z -
            μ (e n) * (starRingEnd ℂ (a n) / a n)‖ ∂planeArea) l (𝓝 0)

/-- The pullbacks converge locally in L¹ to the unit-modulus ultralimit of
the phase-corrected values at nearest points. -/
def affine_blowup_type : Prop :=
  ∀ (U : FreeUltrafilter) (μ : ℂ → ℂ) (E : Set ℂ),
    AEMeasurable μ planeArea → (∀ z, ‖μ z‖ ≤ 1) →
    UniformDifferentiationOn μ E →
    ∀ (x a : ℕ → ℂ), (∀ n, a n ≠ 0) → Tendsto a (freeFilter U) (𝓝 0) →
      EventuallyBoundedBy (freeFilter U)
        (fun n => Metric.infDist (x n) E) (fun n => ‖a n‖) →
      ∃ (e : ℕ → ℂ) (c : ℂ),
        (∀ n, e n ∈ E ∧ dist (x n) (e n) = Metric.infDist (x n) E) ∧
        ‖c‖ = 1 ∧
        Tendsto (fun n => μ (e n) * (starRingEnd ℂ (a n) / a n))
          (freeFilter U) (𝓝 c) ∧
        LocallyL1ConvergesOn (freeFilter U) (fun _ => univ) univ
          (fun n => pullback (fun z => x n + a n * z) μ) (fun _ => c)

/-- A single unit Lebesgue point qualifies for the compact differentiation hypothesis. -/
def uniformDifferentiationOn_singleton_type : Prop :=
  ∀ (μ : ℂ → ℂ) (p : ℂ), IsLebesguePoint μ p → ‖μ p‖ = 1 →
    UniformDifferentiationOn μ {p}

end Specs.YeChenExp.CBlowup
