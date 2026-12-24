import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

import Mathlib.MeasureTheory.Integral.Bochner.Set
noncomputable section

open Filter MeasureTheory Set
open scoped Topology
open Specs.YeChenExp.Base

namespace Specs.YeChenExp.Lebesgue

/-- Almost every point of a locally integrable function is a Lebesgue point. -/
def ae_lebesgue_point_type : Prop :=
  ∀ f : ℂ → ℂ, LocallyIntegrable f planeArea →
    ∀ᵐ x ∂planeArea,
      Tendsto (fun r : ℝ =>
        (∫ y in disk x r, ‖f y - f x‖ ∂planeArea) / (Real.pi * r ^ 2))
        (𝓝[>] 0) (𝓝 0)

/-- Almost every point of a completed measurable set has density one in open disks. -/
def ae_density_one_type : Prop :=
  ∀ s : Set ℂ, NullMeasurableSet s planeArea →
    ∀ᵐ x ∂planeArea.restrict s,
      Tendsto (fun r : ℝ => planeArea.real (s ∩ disk x r) / (Real.pi * r ^ 2))
        (𝓝[>] 0) (𝓝 1)

/-- A completed measurable set of positive area contains a bounded compact subset of
positive area on which a given almost-everywhere condition holds at every point. -/
def exists_positive_compact_subset_type : Prop :=
  ∀ (s : Set ℂ) (P : ℂ → Prop), NullMeasurableSet s planeArea → 0 < planeArea s →
    (∀ᵐ x ∂planeArea.restrict s, P x) →
    ∃ K : Set ℂ, K ⊆ s ∧ IsCompact K ∧ Bornology.IsBounded K ∧
      0 < planeArea K ∧ ∀ x ∈ K, P x

end Specs.YeChenExp.Lebesgue
