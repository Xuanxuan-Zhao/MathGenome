import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCheeger
import Mathlib.MeasureTheory.Function.L1Space.Integrable

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Specs.Geo05.MSlopeBorel

open Specs.Geo05.MCheeger

universe u

def lipMeasurableType : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : RealLipschitzValue X), Measurable (lipValue f.1)

def lipLeType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {f : X → ℝ} {K : ℝ≥0},
    LipschitzWith K f → ∀ x, lipValue f x ≤ (K : ℝ≥0∞)

def lipIsolatedType : Prop :=
  ∀ {X : Type u} [MetricSpace X] (f : X → ℝ) (x : X),
    IsOpen ({x} : Set X) → lipValue f x = 0

def integrableLipSqType : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (m : Measure X) [IsProbabilityMeasure m] (f : RealLipschitzValue X),
    Integrable (fun x => (lipValue f.1 x).toReal ^ 2) m

def lipschitzEnergyLtTopType : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (m : Measure X) [IsProbabilityMeasure m] (f : RealLipschitzValue X),
    lipschitzEnergyValue m f < ⊤

end Specs.Geo05.MSlopeBorel
