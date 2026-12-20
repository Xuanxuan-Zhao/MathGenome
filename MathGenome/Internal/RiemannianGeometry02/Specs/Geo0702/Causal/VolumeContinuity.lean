import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.GlobalHyperbolicity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false

namespace Specs.Geo0702.Causal.VolumeContinuity

open SmoothManifolds.AtlasData SmoothManifolds.ModelData
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.Relations
open Specs.Geo0702.Causal.GlobalHyperbolicity
open Set MeasureTheory
open scoped ContDiff

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- A Borel measure given in each smooth chart by a smooth strictly positive
Lebesgue density. The density outside the chart target can be chosen to be zero. -/
def HasSmoothPositiveDensity [MeasurableSpace M]
    (S : SmoothManifold n .euclidean M) (μ : Measure M) : Prop :=
  ∀ (e : ModelChart n .euclidean M), e ∈ S.smoothStructure.val →
    ∃ ρ : Euclidean n → ℝ,
      Measurable ρ ∧ ContDiffOn ℝ (⊤ : ℕ∞) ρ (Subtype.val '' e.target) ∧
      (∀ x ∈ Subtype.val '' e.target, 0 < ρ x) ∧
      ∀ A : Set M, MeasurableSet A → A ⊆ e.source →
        μ A = ∫⁻ x in (fun q => (e q).val) '' A, ENNReal.ofReal (ρ x)

/-- No two points of the set are related by future chronology. -/
def Achronal (X : Spacetime S) (A : Set M) : Prop :=
  ∀ ⦃p q : M⦄, p ∈ A → q ∈ A → ¬ Chronological X p q

def FutureFringeNull : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : SmoothManifold n .euclidean M} (X : Spacetime S), GloballyHyperbolic X →
    ∀ μ : Measure M, HasSmoothPositiveDensity S μ → ∀ p : M,
      let A := causalFuture X p \ chronologicalFuture X p
      MeasurableSet A ∧ Achronal X A ∧ μ A = 0

def PastFringeNull : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : SmoothManifold n .euclidean M} (X : Spacetime S), GloballyHyperbolic X →
    ∀ μ : Measure M, HasSmoothPositiveDensity S μ → ∀ p : M,
      let A := causalPast X p \ chronologicalPast X p
      MeasurableSet A ∧ Achronal X A ∧ μ A = 0

/-- The future and past volumes have positive finite measure and are continuous
as real-valued functions. -/
def ChronologicalVolumesContinuous : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : SmoothManifold n .euclidean M} (X : Spacetime S), GloballyHyperbolic X →
    ∀ (μ : Measure M) [IsFiniteMeasure μ], HasSmoothPositiveDensity S μ →
      (∀ p : M, 0 < μ (chronologicalFuture X p) ∧ μ (chronologicalFuture X p) < ⊤ ∧
        0 < μ (chronologicalPast X p) ∧ μ (chronologicalPast X p) < ⊤) ∧
      Continuous (fun p => (μ (chronologicalFuture X p)).toReal) ∧
      Continuous (fun p => (μ (chronologicalPast X p)).toReal)

end Specs.Geo0702.Causal.VolumeContinuity
