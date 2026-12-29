import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.VarifoldData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RectifiableData

noncomputable section
open MeasureTheory
namespace A056

variable {N m : ℕ} {U : Set (E N)}

/-- Restrict ambient normalized Hausdorff measure to M and view it on U. -/
def surfaceMeasure (U : Set (E N)) (m : ℕ) (M : Set (E N)) : Measure U :=
  ((H m).restrict M).comap (Subtype.val : U → E N)

def surfaceWeight (m : ℕ) (M : Set (E N)) (θ : U → ℝ) : Measure U :=
  (surfaceMeasure U m M).withDensity (fun x => ENNReal.ofReal (θ x))

/-- Underlying measure of v(M,θ) with an explicit choice of tangent field.
Measure.map uses a measurable representative for an a.e. measurable map. -/
def tangentGraphMeasure (M : Set (E N)) (θ : U → ℝ) (T : E N → G N m) :
    Measure (GrassmannBundle U m) :=
  (surfaceWeight m M θ).map (fun x : U => (x, T x.val))

/-- For use on open U with m ≤ N, including dimension zero for factors.
The two functions need Borel representatives only modulo surface-null sets.
Only the weighted measure is required to be locally finite. -/
def IsRectifiablePresentation (M : Set (E N)) (θ : U → ℝ) (T : E N → G N m) : Prop :=
  M ⊆ U ∧ NullMeasurableSet M (H m) ∧ CountablyRectifiable m M ∧
  HasChartTangents M T ∧
  AEMeasurable (fun x : U => T x.val) (surfaceMeasure U m M) ∧
  AEMeasurable θ (surfaceMeasure U m M) ∧
  (∀ᵐ x ∂surfaceMeasure U m M, 0 < θ x) ∧
  IsLocallyFiniteMeasure (surfaceWeight m M θ)

def Varifold.Represents (V : Varifold U m) (M : Set (E N)) (θ : U → ℝ)
    (T : E N → G N m) : Prop :=
  IsRectifiablePresentation M θ T ∧ V.val = tangentGraphMeasure M θ T

def Varifold.IsRectifiable (V : Varifold U m) : Prop :=
  ∃ M θ T, V.Represents M θ T

def Varifold.IsIntegral (V : Varifold U m) : Prop :=
  ∃ M θ T, V.Represents M θ T ∧
    ∀ᵐ x ∂surfaceMeasure U m M, ∃ k : ℕ, θ x = (k : ℝ)

namespace RectifiableVarifoldDataSpec

def surfaceMeasureType := ∀ {N : ℕ} (U : Set (E N)), ℕ → Set (E N) → Measure U
def surfaceMeasureValue : surfaceMeasureType := @A056.surfaceMeasure

def surfaceWeightType := ∀ {N : ℕ} {U : Set (E N)}, ℕ → Set (E N) → (U → ℝ) → Measure U
def surfaceWeightValue : surfaceWeightType := @A056.surfaceWeight

def tangentGraphMeasureType := ∀ {N m : ℕ} {U : Set (E N)}, Set (E N) → (U → ℝ) → (E N → G N m) → Measure (GrassmannBundle U m)
def tangentGraphMeasureValue : tangentGraphMeasureType := @A056.tangentGraphMeasure

def IsRectifiablePresentationType := ∀ {N m : ℕ} {U : Set (E N)}, Set (E N) → (U → ℝ) → (E N → G N m) → Prop
def IsRectifiablePresentationValue : IsRectifiablePresentationType := @A056.IsRectifiablePresentation

def RepresentsType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → Set (E N) → (U → ℝ) → (E N → G N m) → Prop
def RepresentsValue : RepresentsType := @A056.Varifold.Represents

def IsRectifiableType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → Prop
def IsRectifiableValue : IsRectifiableType := @A056.Varifold.IsRectifiable

def IsIntegralType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → Prop
def IsIntegralValue : IsIntegralType := @A056.Varifold.IsIntegral

end RectifiableVarifoldDataSpec
end A056
