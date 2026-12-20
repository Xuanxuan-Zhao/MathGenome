import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.Conventions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

set_option autoImplicit false

namespace Specs.Geo0702.Causal.LipschitzCalculus

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.PartitionData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData
open P202.CurveData P202.MetricData
open Geo0701.PseudoMetricData.Specs Specs.Geo0702.Causal.Conventions
open Set Filter MeasureTheory
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

/-- The velocity in a fixed chart, extended by zero off its source. -/
noncomputable def chartVelocity (e : ModelChart n .euclidean M)
    (he : e ∈ S.smoothStructure.val) (c : ℝ → M) (t : ℝ) : Euclidean n := by
  classical
  exact if hp : c t ∈ e.source then
    (tangentStructure S).fiberCoordinates.equiv e he (c t) hp (velocity S c t)
    else 0

/-- Evaluate a locally smooth scalar germ on the intrinsic velocity. -/
noncomputable def scalarVelocity (c : ℝ → M) (a b : ℝ) (f : M → ℝ)
    (hf : ∀ t ∈ Icc a b, ScalarContDiffAt ⊤ S.smoothStructure.val f (c t))
    (t : ℝ) : ℝ :=
  if ht : t ∈ Icc a b then
    (velocity S c t).val ⟨Germ.ofFun f,
      Algebra.subset_adjoin ⟨f, hf t ht, rfl⟩⟩
  else 0

def VelocityAE : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {c : ℝ → M} {a b : ℝ}, LocallyLipschitzInChartsOn S c (Icc a b) →
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      HasVelocityAt S c t (velocity S c t) ∧
        ∀ (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val),
          c t ∈ e.source →
          HasDerivAt (fun s => (e (c s)).val) (chartVelocity e he c t) t

def ChartVelocityMeasurable : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {c : ℝ → M} {a b : ℝ}, LocallyLipschitzInChartsOn S c (Icc a b) →
    ∀ (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val),
      AEStronglyMeasurable (chartVelocity e he c) (volume.restrict (Icc a b))

def SpeedsIntegrable : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {c : ℝ → M} {a b : ℝ}, a ≤ b → LocallyLipschitzInChartsOn S c (Icc a b) →
    (∀ h : RiemannianMetric S, IntervalIntegrable (speed h c) volume a b) ∧
    (∀ g : LorentzMetric S, IntervalIntegrable (lorentzianSpeed g.toPseudoMetric c) volume a b)

def ScalarCalculus : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {c : ℝ → M} {a b : ℝ}, a ≤ b → LocallyLipschitzInChartsOn S c (Icc a b) →
    ∀ (f : M → ℝ) (hf : ∀ t ∈ Icc a b, ScalarContDiffAt ⊤ S.smoothStructure.val f (c t)),
      AbsolutelyContinuousOnInterval (f ∘ c) a b ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        HasDerivAt (f ∘ c) (scalarVelocity c a b f hf t) t) ∧
      IntervalIntegrable (scalarVelocity c a b f hf) volume a b ∧
      (∫ t in a..b, scalarVelocity c a b f hf t) = f (c b) - f (c a)

def ChartCalculus : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {c : ℝ → M} {a b : ℝ}, a ≤ b → LocallyLipschitzInChartsOn S c (Icc a b) →
    ∀ (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val),
      MapsTo c (Icc a b) e.source →
      AbsolutelyContinuousOnInterval (fun t => (e (c t)).val) a b ∧
      IntervalIntegrable (chartVelocity e he c) volume a b ∧
      (∫ t in a..b, chartVelocity e he c t) = (e (c b)).val - (e (c a)).val

end Specs.Geo0702.Causal.LipschitzCalculus
