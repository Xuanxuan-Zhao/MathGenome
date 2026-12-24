import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Change
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace YeChenII.NullSpec

open GermSpec ChangeSpec

def image_null_type : Prop :=
  ∀ {M N : Model} {U s : Set M.Point} {f : M.Point → N.Point},
    Holomorphic U f → ComponentwiseNonconstant U f → s ⊆ U →
    area M s = 0 → area N (f '' s) = 0

def preimage_null_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {t : Set N.Point} {f : M.Point → N.Point},
    Holomorphic U f → ComponentwiseNonconstant U f →
    area N t = 0 → area M (U ∩ f ⁻¹' t) = 0

def pullback_area_type : Prop := by
  classical
  exact ∀ {M N : Model} {U : Set M.Point} {f : M.Point → N.Point},
    Holomorphic U f → ComponentwiseNonconstant U f →
    ∀ y : N.Point,
      QuasiMeasurePreserving (U.piecewise f (fun _ => y)) ((area M).restrict U) (area N)

/-- The critical locus and its image are area null, as is the pole locus. -/
def exceptional_null_type : Prop :=
  (∀ {M N : Model} {U : Set M.Point} {f : M.Point → N.Point},
    Holomorphic U f → ComponentwiseNonconstant U f →
    area M (criticalPoints U f) = 0 ∧ area N (f '' criticalPoints U f) = 0) ∧
  (∀ {M : Model} {U : Set M.Point} {f : M.Point → DiskSpec.S},
    Holomorphic (N := .sphere) U f → ComponentwiseNonconstant U f →
    area M (U ∩ f ⁻¹' {DiskSpec.sphereInfty}) = 0)

def null_in_charts_type : Prop :=
  ∀ {M : Model} (s : Set M.Point), area M s = 0 ↔
    ∀ e : OpenPartialHomeomorph M.Point ℂ,
      (∀ x ∈ e.source, ConformalChartAt (M := M) e x) →
      DiskSpec.planeArea (e '' (s ∩ e.source)) = 0

/-- Strong local convergence of coefficient representatives, tested on compact sets. -/
def compactL1 {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (U : Set X) (v : ℕ → X → ℂ) (g : X → ℂ) : Prop :=
  ∀ K ⊆ U, IsCompact K →
    (∀ n, IntegrableOn (v n) K μ) ∧ IntegrableOn g K μ ∧
      Tendsto (fun n => ∫⁻ x in K, ‖v n x - g x‖ₑ ∂μ) atTop (𝓝 0)

def compactL1_type :=
  {X : Type} → [TopologicalSpace X] → [MeasurableSpace X] →
    Measure X → Set X → (ℕ → X → ℂ) → (X → ℂ) → Prop

/-- On an overlap with the open domain, a conformal coordinate preserves strong
local L¹ convergence. The Beltrami coordinate phase has modulus one. -/
def compactL1_in_chart_type : Prop :=
  ∀ {M : Model} (U : Set M.Point) (e : OpenPartialHomeomorph M.Point ℂ)
    (v : ℕ → M.Point → ℂ) (g : M.Point → ℂ),
    (∀ x ∈ e.source, ConformalChartAt (M := M) e x) →
    (compactL1 (area M) (U ∩ e.source) v g ↔
      compactL1 DiskSpec.planeArea (e.target ∩ e.symm ⁻¹' U)
        (fun n => v n ∘ e.symm) (g ∘ e.symm))

end YeChenII.NullSpec
