import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace A056
universe u v
variable {X : Type u} {Y : Type v}

/-- Only the values of the ambient map on U enter the fiber. -/
def fiber (U : Set X) (f : X → Y) (y : Y) : Set X :=
  {x ∈ U | f x = y}

/-- Finite subsums indexed by distinct points of the fiber, even for uncountable fibers. -/
def weightedMultiplicity (U : Set X) (f : X → Y) (g : X → ℝ≥0∞) (y : Y) : ℝ≥0∞ :=
  ⨆ s : Finset (fiber U f y), ∑ x ∈ s, g x

/-- The signed sum is extended by zero off the set of absolute summability. -/
def signedMultiplicity (U : Set X) (f : X → Y) (g : X → ℝ) (y : Y) : ℝ :=
  if weightedMultiplicity U f (fun x => ENNReal.ofReal |g x|) y < ∞ then
    (weightedMultiplicity U f (fun x => ENNReal.ofReal (g x)) y).toReal -
    (weightedMultiplicity U f (fun x => ENNReal.ofReal (-g x)) y).toReal
  else 0

variable [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

def sliceLIntegral (s : ℝ) (U : Set X) (f : X → Y) (g : X → ℝ≥0∞) (y : Y) : ℝ≥0∞ :=
  ∫⁻ x in fiber U f y, g x ∂H s

def sliceIntegral (s : ℝ) (U : Set X) (f : X → Y) (g : X → ℝ) (y : Y) : ℝ :=
  ∫ x in fiber U f y, g x ∂H s

namespace FiberDataSpec

def fiberType := ∀ {X : Type u} {Y : Type v}, Set X → (X → Y) → Y → Set X
def fiberValue : fiberType.{u,v} := fun {_ _} U f y => {x | x ∈ U ∧ f x = y}

def weightedMultiplicityType := ∀ {X : Type u} {Y : Type v},
  Set X → (X → Y) → (X → ℝ≥0∞) → Y → ℝ≥0∞
def weightedMultiplicityValue : weightedMultiplicityType.{u,v} :=
  fun {_ _} U f g y => ⨆ t : Finset (fiber U f y), ∑ x ∈ t, g x.val

def signedMultiplicityType := ∀ {X : Type u} {Y : Type v},
  Set X → (X → Y) → (X → ℝ) → Y → ℝ
def signedMultiplicityValue : signedMultiplicityType.{u,v} := fun {_ _} U f g y =>
  if weightedMultiplicity U f (fun x => ENNReal.ofReal |g x|) y < ∞ then
    (weightedMultiplicity U f (fun x => ENNReal.ofReal (g x)) y).toReal -
    (weightedMultiplicity U f (fun x => ENNReal.ofReal (-g x)) y).toReal
  else 0

def sliceLIntegralType := ∀ {X : Type u} {Y : Type v}
  [EMetricSpace X] [MeasurableSpace X] [BorelSpace X],
  ℝ → Set X → (X → Y) → (X → ℝ≥0∞) → Y → ℝ≥0∞
def sliceLIntegralValue : sliceLIntegralType.{u,v} :=
  fun {_ _} [_] [_] [_] s U f g y => ∫⁻ x, g x ∂(H s).restrict (fiber U f y)

def sliceIntegralType := ∀ {X : Type u} {Y : Type v}
  [EMetricSpace X] [MeasurableSpace X] [BorelSpace X],
  ℝ → Set X → (X → Y) → (X → ℝ) → Y → ℝ
def sliceIntegralValue : sliceIntegralType.{u,v} :=
  fun {_ _} [_] [_] [_] s U f g y => ∫ x, g x ∂(H s).restrict (fiber U f y)

end FiberDataSpec
end A056
