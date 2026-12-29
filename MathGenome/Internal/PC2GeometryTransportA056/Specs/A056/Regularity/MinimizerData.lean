import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PerimeterData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.RectifiableVarifoldData

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace A056

variable {N m : ℕ} {U : Set (E N)}

/-- Agreement off a compact subset of W, allowing changes of representative. -/
def CompactChange (W s t : Set (E N)) : Prop :=
  ∃ K : Set (E N), IsCompact K ∧ K ⊆ W ∧
    ∀ᵐ x ∂euclideanVolume N, x ∉ K → (x ∈ s ↔ x ∈ t)

/-- Ambient measurable representatives. Only local BV inside U is needed.
In particular no finiteness across the frontier of U is imposed. -/
def MinimizesPerimeter (U s : Set (E N)) : Prop :=
  IsOpen U ∧ NullMeasurableSet s (euclideanVolume N) ∧ IsBVLoc U (characteristic s) ∧
    ∀ W : Set (E N), IsOpen W → IsCompact (closure W) → closure W ⊆ U →
      ∀ t : Set (E N), NullMeasurableSet t (euclideanVolume N) →
        IsBVLoc U (characteristic t) → CompactChange W s t →
          perimeter s W ≤ perimeter t W

def GloballyMinimizesPerimeter (s : Set (E N)) : Prop :=
  MinimizesPerimeter Set.univ s

/-- The pushforward of relative perimeter along the tangent projection field.
The field is only specified almost everywhere, including for m = 0. -/
def Varifold.IsUnitBoundary (V : Varifold U m) (s : Set (E N)) : Prop :=
  N = m + 1 ∧ ∃ (ν : U → E N) (T : U → G N m),
    IsOutwardPolar s V.weight ν ∧ AEMeasurable T V.weight ∧
    (∀ᵐ x ∂V.weight, ∀ v : E N, (T x).val v = v - ⟪ν x, v⟫ • ν x) ∧
    V.val = V.weight.map (fun x => (x, T x))

/-- Near x the relative support is a smooth normal graph over an m-plane.
The ambient height function is evaluated only on the affine base plane. -/
def IsSmoothSupportPoint (m : ℕ) (μ : Measure U) (x : U) : Prop :=
  N = m + 1 ∧ x ∈ μ.support ∧
    ∃ (P : G N m) (f : E N → E N) (r : ℝ), 0 < r ∧ Metric.ball x.val r ⊆ U ∧
      ContDiffOn ℝ ∞ f (Metric.ball x.val r) ∧
      ∀ y : E N, y ∈ Metric.ball x.val r →
        (y ∈ Subtype.val '' μ.support ↔
          perpProj P (y - x.val) = perpProj P (f (x.val + P.val (y - x.val))))

/-- The exceptional null set can depend on the positive dilation. -/
def IsSetCone (s : Set (E N)) : Prop :=
  NullMeasurableSet s (euclideanVolume N) ∧
    ∀ a : ℝ, 0 < a → ∀ᵐ x ∂euclideanVolume N,
      characteristic s (a • x) = characteristic s x

namespace MinimizerDataSpec

def CompactChangeType := ∀ {N : ℕ}, Set (E N) → Set (E N) → Set (E N) → Prop
def CompactChangeValue : CompactChangeType := @A056.CompactChange

def MinimizesPerimeterType := ∀ {N : ℕ}, Set (E N) → Set (E N) → Prop
def MinimizesPerimeterValue : MinimizesPerimeterType := @A056.MinimizesPerimeter

def GloballyMinimizesPerimeterType := ∀ {N : ℕ}, Set (E N) → Prop
def GloballyMinimizesPerimeterValue : GloballyMinimizesPerimeterType := @A056.GloballyMinimizesPerimeter

def IsUnitBoundaryType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → Set (E N) → Prop
def IsUnitBoundaryValue : IsUnitBoundaryType := @A056.Varifold.IsUnitBoundary

def IsSmoothSupportPointType := ∀ {N : ℕ} {U : Set (E N)}, ℕ → Measure U → U → Prop
def IsSmoothSupportPointValue : IsSmoothSupportPointType := @A056.IsSmoothSupportPoint

def IsSetConeType := ∀ {N : ℕ}, Set (E N) → Prop
def IsSetConeValue : IsSetConeType := @A056.IsSetCone

end MinimizerDataSpec
end A056
