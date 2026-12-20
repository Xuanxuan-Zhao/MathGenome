import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Metric
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.ExteriorCalculus
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0109
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch04.Sard

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Core.Volume

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.TangentBundleData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.LocalIntegrationData
open P202.MetricData P202.VolumeData MeasureTheory
open scoped CompactlySupported ENNReal

universe u
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

/-- The measure characterized by integration against the intrinsic metric density. -/
def measureValue (g : RiemannianMetric S) : @Measure M (borel M) :=
  (P202.Geometry.RiemannianVolume.measure_representation_exists g).exists.choose

abbrev MeasureType := type_of% @measureValue

def MeasureRegular : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S), letI : MeasurableSpace M := borel M
    (measureValue g).Regular ∧
    (∀ C : Set M, IsCompact C → measureValue g C < ⊤) ∧
    ∀ f : C_c(M, ℝ), (∫ p, f p ∂measureValue g) = integral g f

def MeasureUnique : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S), letI : MeasurableSpace M := borel M
    ∀ μ : Measure M, μ.Regular →
      (∀ C : Set M, IsCompact C → μ C < ⊤) →
      (∀ f : C_c(M, ℝ), (∫ p, f p ∂μ) = integral g f) → μ = measureValue g

def MeasureChart : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S), letI : MeasurableSpace M := borel M
    ∀ (K : FiberCoordinates S) (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val),
      (∀ f : M → ℝ≥0∞, Measurable f → Function.support f ⊆ c.source →
        (∫⁻ p, f p ∂measureValue g) = ∫⁻ x, chartLIntegrand g f K c hc x) ∧
      (∀ f : M → ℝ, Integrable f (measureValue g) → Function.support f ⊆ c.source →
        (∫ p, f p ∂measureValue g) = ∫ x, chartIntegrand g f K c hc x)

def MeasureOpenPos : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S), letI : MeasurableSpace M := borel M
    ∀ U : Set M, IsOpen U → U.Nonempty → 0 < measureValue g U

def MeasureChartNull : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S), letI : MeasurableSpace M := borel M
    ∀ (c : ModelChart n a M), c ∈ S.smoothStructure.val →
      ∀ A : Set M, A ⊆ c.source →
        (measureValue g A = 0 ↔ volume ((fun p => (c p).val) '' A) = 0)

def MeasureNull : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S), letI : MeasurableSpace M := borel M
    ∀ A : Set M, measureValue g A = 0 ↔ _root_.SmoothManifolds.SardData.IsNull S A

def EqZeroOfIntegralEqZero : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S), letI : MeasurableSpace M := borel M
    ∀ f : M → ℝ, Continuous f → (∀ p, 0 ≤ f p) → Integrable f (measureValue g) →
      (∫ p, f p ∂measureValue g) = 0 → ∀ p, f p = 0

def OrientedIntegral : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S) (o : Orientation S) (ω : CompactTopForm S),
    letI : MeasurableSpace M := borel M
    ∃ f : C_c(M, ℝ), (∀ p, ω.field p = f p • (volumeForm g o).field p) ∧
      _root_.Specs.Geo06.OrientedIntegration.integralValue o ω = integral g f ∧
      _root_.Specs.Geo06.OrientedIntegration.integralValue o ω = ∫ p, f p ∂measureValue g

def SmoothOrientedIntegral : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S) (o : Orientation S)
    (ω : _root_.Specs.Geo0702.Euler.ExteriorCalculus.smoothFormValue S n)
    (hω : IsCompact (sectionSupport ω.val)), letI : MeasurableSpace M := borel M
    ∃ f : C_c(M, ℝ), (∀ p, ω.val p = f p • (volumeForm g o).field p) ∧
      _root_.Specs.Geo0702.Euler.ExteriorCalculus.integrateValue o ω hω = integral g f ∧
      _root_.Specs.Geo0702.Euler.ExteriorCalculus.integrateValue o ω hω =
        ∫ p, f p ∂measureValue g

def MeasureZeroDimension : Prop :=
  ∀ {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold 0 a M} (g : RiemannianMetric S), letI : MeasurableSpace M := borel M
    measureValue g = Measure.count

abbrev DensityType := P202Specs.Geometry.RiemannianVolume.densityType
abbrev densityValue : DensityType.{u} := @density
abbrev IntegralType := P202Specs.Geometry.RiemannianVolume.integralType
abbrev integralValue : IntegralType.{u} := @integral
abbrev DensityCoordinates := _root_.Specs.Geo0701.C0109.densityCoordinatesType.{u}
abbrev VolumeFormCoordinates := _root_.Specs.Geo0701.C0109.volumeFormCoordinatesType.{u}
abbrev ChartWeightFormula := P202Specs.Geometry.RiemannianVolume.chart_weight_formulaType.{u}

end Specs.Geo0702.Core.Volume
