import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Lipschitz

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Specs.Geo05.MCheeger

universe u

def RealLipschitzType := ∀ (X : Type u) [MetricSpace X], Type u

/-- A real-valued function with a finite global Lipschitz constant. -/
abbrev RealLipschitzValue (X : Type u) [MetricSpace X] :=
  {f : X → ℝ // ∃ K : ℝ≥0, LipschitzWith K f}

def lipType := ∀ {X : Type u} [MetricSpace X], (X → ℝ) → X → ℝ≥0∞

/-- The pointwise slope. At an isolated point the filter is bottom, whose
limsup in the nonnegative extended reals is zero. -/
noncomputable def lipValue {X : Type u} [MetricSpace X] (f : X → ℝ) (x : X) :
    ℝ≥0∞ :=
  limsup (fun y => ENNReal.ofReal (|f y - f x| / dist x y)) (𝓝[≠] x)

def lipschitzToL2Type :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (m : Measure X) [IsFiniteMeasure m], RealLipschitzValue X → Lp ℝ 2 m

/-- The (L^2) class represented by a Lipschitz function on a compact space. -/
noncomputable def lipschitzToL2Value {X : Type u} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (m : Measure X) [IsFiniteMeasure m] (f : RealLipschitzValue X) :
    Lp ℝ 2 m :=
  (show MemLp f.1 2 m from by
    obtain ⟨K, hK⟩ := f.2
    exact hK.continuous.memLp_of_hasCompactSupport (isClosed_tsupport f.1).isCompact).toLp f.1

def lipschitzEnergyType :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X],
    Measure X → RealLipschitzValue X → ℝ≥0∞

/-- Half the integral of the squared slope of a Lipschitz representative. -/
noncomputable def lipschitzEnergyValue {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (m : Measure X) (f : RealLipschitzValue X) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * ∫⁻ x, lipValue f.1 x ^ 2 ∂m

def cheegerEnergyType :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (m : Measure X) [IsProbabilityMeasure m], Lp ℝ 2 m → ℝ≥0∞

/-- The infimum of the lower limits of energies over all Lipschitz
sequences converging to the given (L^2) class. -/
noncomputable def cheegerEnergyValue {X : Type u} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (m : Measure X) [IsProbabilityMeasure m]
    (v : Lp ℝ 2 m) : ℝ≥0∞ :=
  ⨅ (f : ℕ → RealLipschitzValue X)
    (_ : Tendsto (fun n => lipschitzToL2Value m (f n)) atTop (𝓝 v)),
    liminf (fun n => lipschitzEnergyValue m (f n)) atTop

def CheegerQuadraticType :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (m : Measure X) [IsProbabilityMeasure m], Prop

/-- The parallelogram identity on the finite-energy domain. -/
noncomputable def CheegerQuadraticValue {X : Type u} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (m : Measure X) [IsProbabilityMeasure m] : Prop :=
  ∀ f g : Lp ℝ 2 m, cheegerEnergyValue m f < ⊤ → cheegerEnergyValue m g < ⊤ →
    cheegerEnergyValue m (f + g) + cheegerEnergyValue m (f - g) =
      2 * cheegerEnergyValue m f + 2 * cheegerEnergyValue m g

end Specs.Geo05.MCheeger
