import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.OrientedSuperposition
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BoundaryOfSet

noncomputable section
open MeasureTheory TopologicalSpace
open scoped ENNReal
namespace A056.RectifiableCurrentsSpec

def pointMass : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {b : Bool} {T : Current U 0} {w : E N → ℝ},
    Function.support w ⊆ U → (Function.support w).Countable →
    (if b then
      (∀ x, ∃ z : ℤ, w x = z) ∧
      ∀ K : Set (E N), IsCompact K → K ⊆ U → (K ∩ Function.support w).Finite
    else
      ∀ K : Set (E N), IsCompact K → K ⊆ U → Summable (fun x : K => |w x|)) →
    (∀ α : TestForm U 0, HasSum (fun x => w x * α x (fun _ => 0)) (T α)) →
    ∃ h : HasLocallyFiniteMass T, (currentMeasure T h).map Subtype.val =
      Measure.sum (fun x => ENNReal.ofReal |w x| • Measure.dirac x)

def finiteMass : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} {b : Bool} {T : Current U m},
    IsRectifiableCurrent b T → HasLocallyFiniteMass T

def integral : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} {T : Current U m},
    IsLocallyIntegral T ↔ IsIntegerRectifiable T ∧ IsIntegerRectifiable (currentBoundary T)

def representation : Prop :=
  (∀ {N : ℕ} {U : Opens (E N)} {m : ℤ}, IsIntegerRectifiable (0 : Current U m)) ∧
  CurrentDataSpec.current_outside ∧ CurrentDataSpec.currentBoundary_degreeZero ∧
  (∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} {T : Current U m},
    (IsIntegerRectifiable T ↔ IsRectifiableCurrent true T) ∧
    (IsRealRectifiable T ↔ IsRectifiableCurrent false T)) ∧
  OrientedDataSpec.orientedCurrent_apply ∧ OrientedSuperpositionSpec.mass ∧
  pointMass ∧ finiteMass ∧ integral

def signedSums : Prop :=
  OrientedSuperpositionSpec.orientation ∧ OrientedSuperpositionSpec.superposition ∧
  OrientedSuperpositionSpec.points

def perimeter : Prop :=
  BoundaryOfSetSpec.top ∧ BoundaryOfSetSpec.boundary ∧
  ∀ {N : ℕ} {s : Set (E N)}, HasLocallyFinitePerimeter Set.univ s →
    IsLocallyIntegral (orientedCurrent ⊤ (N : ℤ) s (fun _ => 1) (fun _ => standardOrientation N))

end A056.RectifiableCurrentsSpec
