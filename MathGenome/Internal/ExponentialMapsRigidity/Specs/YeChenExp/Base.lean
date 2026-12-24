import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch11.ChordalMetric
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Specs.YeChenExp.Base

abbrev planeArea_type := Measure ℂ
abbrev Jac_type := (ℂ → ℂ) → ℂ → ℝ
abbrev T_type := Set ℂ
abbrev disk_type := ℂ → ℝ → Set ℂ
abbrev unitDisk_type := Set ℂ
abbrev UnivalentOn_type := Set ℂ → (ℂ → ℂ) → Prop
abbrev Sphere_type := Type

/-- Planar Lebesgue measure. Its completed notions use `NullMeasurableSet` and
`AEMeasurable` with respect to this measure. -/
abbrev planeArea : planeArea_type := volume

/-- The signed determinant of the real Fréchet derivative. -/
def Jac : Jac_type := fun f z => (fderiv ℝ f z).det

/-- The unit circle, using the Euclidean metric on the complex plane. -/
def T : T_type := Metric.sphere 0 1

def disk : disk_type := Metric.ball

def unitDisk : unitDisk_type := disk 0 1

/-- A total representative is tested for holomorphy and injectivity on the open set. -/
def UnivalentOn : UnivalentOn_type :=
  fun U f => D12Complex.HolomorphicOn U f ∧ Set.InjOn f U

abbrev Sphere : Sphere_type := D12Complex.RiemannSphere

abbrev finiteChart_type := PartialEquiv Sphere ℂ
abbrev infinityChart_type := PartialEquiv Sphere ℂ
abbrev chordal_type := Sphere → Sphere → ℝ

abbrev finiteChart : finiteChart_type := D12Complex.finiteChart
abbrev infinityChart : infinityChart_type := D12Complex.infinityChart
abbrev chordal : chordal_type := D12Complex.Chordal.chordal

instance sphereMeasurableSpace : MeasurableSpace Sphere := borel Sphere
instance sphereBorelSpace : BorelSpace Sphere := ⟨rfl⟩

abbrev sphericalLineElement_type := ℂ → ℂ → ℝ
abbrev sphericalAreaDensity_type := ℂ → ℝ≥0∞
abbrev sphericalArea_type := Measure Sphere

/-- Length of a tangent vector in either the finite or the reciprocal coordinate,
with the half-chord normalization. -/
def sphericalLineElement : sphericalLineElement_type :=
  fun z v => ‖v‖ / (1 + ‖z‖ ^ 2)

/-- Spherical area density relative to planar Lebesgue measure. -/
def sphericalAreaDensity : sphericalAreaDensity_type :=
  fun z => ENNReal.ofReal ((1 / (1 + ‖z‖ ^ 2)) ^ 2)

/-- Spherical area is the pushforward of weighted planar area through the finite chart. -/
def sphericalArea : sphericalArea_type :=
  (planeArea.withDensity sphericalAreaDensity).map D12Complex.sphereFinite

def chordal_metric_type : Prop :=
  ∃ m : MetricSpace Sphere,
    m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace Sphere) ∧
    (∀ p q, @dist Sphere m.toDist p q = chordal p q) ∧
    @CompactSpace Sphere m.toUniformSpace.toTopologicalSpace ∧
    @CompleteSpace Sphere m.toUniformSpace

def finite_line_element_type : Prop :=
  ∀ z v : ℂ, ∃ V : D12Complex.Chordal.Euclidean3,
    HasDerivAt (fun t : ℝ =>
      D12Complex.Chordal.stereographic (D12Complex.sphereFinite (z + t • v))) V 0 ∧
    ‖V‖ / 2 = sphericalLineElement z v

def reciprocal_line_element_type : Prop :=
  ∀ z v : ℂ, ∃ V : D12Complex.Chordal.Euclidean3,
    HasDerivAt (fun t : ℝ =>
      D12Complex.Chordal.stereographic (D12Complex.infinityParametrization (z + t • v))) V 0 ∧
    ‖V‖ / 2 = sphericalLineElement z v

def sphericalArea_finite_type : Prop :=
  ∀ s : Set ℂ,
    sphericalArea (D12Complex.sphereFinite '' s) = ∫⁻ z in s, sphericalAreaDensity z ∂planeArea

def sphericalArea_infty_type : Prop :=
  sphericalArea {D12Complex.sphereInfty} = 0

end Specs.YeChenExp.Base

namespace YeChenExp

scoped notation "𝔻" => Specs.YeChenExp.Base.unitDisk
scoped notation "dA" => Specs.YeChenExp.Base.planeArea

end YeChenExp
