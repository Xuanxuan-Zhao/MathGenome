import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CurrentData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RectifiableData

noncomputable section
open MeasureTheory TopologicalSpace
open scoped ENNReal
namespace A056

private abbrev normInst (F : Type) [NormedAddCommGroup F] : ContinuousENorm F := inferInstance
local instance {N : ℕ} {m : ℤ} : ContinuousENorm (ExteriorVector N m) :=
  normInst (ExteriorVector N m)

variable {N : ℕ} {U : Opens (E N)} {m : ℤ}

/-- Positive degrees only. A frame of the given plane represents the
orientation by evaluation on alternating forms. -/
def OrientsPlane (ξ : ExteriorVector N m) (P : G N (exteriorArity N m)) : Prop :=
  IsUnitSimple (m := m) ξ ∧ ∃ v : Fin (exteriorArity N m) → E N,
    Submodule.span ℝ (Set.range v) = planeSubspace P ∧
    ξ = ContinuousAlternatingMap.apply ℝ (E N) ℝ v

/-- The two multiplicity conventions share the same integration formula.
Local integrability of a real function includes absolute integrability on
compact subsets. All measurability here is for completed measures. -/
def OrientedCarrier (integer : Bool) (U : Opens (E N)) (m : ℤ)
    (M : Set (E N)) (θ : E N → ℝ) (ξ : E N → ExteriorVector N m) : Prop :=
  let k := exteriorArity N m
  let μ := (H k).restrict M
  1 ≤ m ∧ m ≤ N ∧ M ⊆ U ∧ NullMeasurableSet M (H k) ∧ CountablyRectifiable k M ∧
  LocallyIntegrableOn θ U μ ∧ AEStronglyMeasurable ξ μ ∧
  (integer = true → ∀ᵐ x ∂μ, ∃ n : ℕ, 0 < n ∧ θ x = n) ∧
  ∃ P : E N → G N k,
    (if integer then ∀ᵐ x ∂μ, HasApproxTangent M x (P x) else HasChartTangents M P) ∧
    ∀ᵐ x ∂μ, OrientsPlane (m := m) (ξ x) (P x)

/-- Integration of the signed density. The evaluation theorem below
specifies its action on the full domain of admissible carriers. -/
def orientedCurrent (U : Opens (E N)) (m : ℤ) (M : Set (E N))
    (θ : E N → ℝ) (ξ : E N → ExteriorVector N m) : Current U m :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.apply ℝ ℝ)
    ((H (exteriorArity N m)).restrict M) (fun x => θ x • ξ x)

def orientedMassMeasure (k : ℕ) (M : Set (E N)) (θ : E N → ℝ) : Measure (E N) :=
  ((H k).restrict M).withDensity fun x => ENNReal.ofReal |θ x|

/-- At degree zero the tuple of zero vectors is the unique empty tuple.
The sign of the coefficient encodes the orientation of a point. -/
def IsPointSum (integer : Bool) (T : Current U m) : Prop :=
  m = 0 ∧ ∃ w : E N → ℝ, Function.support w ⊆ U ∧ (Function.support w).Countable ∧
    (if integer then
      (∀ x, ∃ z : ℤ, w x = z) ∧
      ∀ K : Set (E N), IsCompact K → K ⊆ U → (K ∩ Function.support w).Finite
    else
      ∀ K : Set (E N), IsCompact K → K ⊆ U → Summable (fun x : K => |w x|)) ∧
    ∀ α : TestForm U m, HasSum (fun x => w x * α x (fun _ => 0)) (T α)

def IsRectifiableCurrent (integer : Bool) (T : Current U m) : Prop :=
  T = 0 ∨ IsPointSum integer T ∨
    ∃ M θ ξ, OrientedCarrier integer U m M θ ξ ∧ T = orientedCurrent U m M θ ξ

def IsIntegerRectifiable (T : Current U m) : Prop := IsRectifiableCurrent true T

def IsRealRectifiable (T : Current U m) : Prop := IsRectifiableCurrent false T

def IsLocallyIntegral (T : Current U m) : Prop :=
  IsLocallyNormal T ∧ IsIntegerRectifiable T ∧ IsIntegerRectifiable (currentBoundary T)

def IsIntegralCurrent (T : Current U m) : Prop :=
  IsLocallyIntegral T ∧ IsNormalCurrent T

namespace OrientedDataSpec

def orientedCurrent_apply : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} {M : Set (E N)} {θ : E N → ℝ}
    {ξ : E N → ExteriorVector N m} {integer : Bool},
    OrientedCarrier integer U m M θ ξ → ∀ α : TestForm U m,
    orientedCurrent U m M θ ξ α =
      ∫ x in M, θ x * ξ x (α x) ∂H (exteriorArity N m)

def OrientsPlaneType := {N : ℕ} → {m : ℤ} → ExteriorVector N m → G N (exteriorArity N m) → Prop
def OrientsPlaneValue : OrientsPlaneType := @A056.OrientsPlane

def OrientedCarrierType := {N : ℕ} → Bool → (U : Opens (E N)) → (m : ℤ) → Set (E N) → (E N → ℝ) → (E N → ExteriorVector N m) → Prop
def OrientedCarrierValue : OrientedCarrierType := @A056.OrientedCarrier

def orientedCurrentType := {N : ℕ} → (U : Opens (E N)) → (m : ℤ) → Set (E N) → (E N → ℝ) → (E N → ExteriorVector N m) → Current U m
def orientedCurrentValue : orientedCurrentType := @A056.orientedCurrent

def orientedMassMeasureType := {N : ℕ} → ℕ → Set (E N) → (E N → ℝ) → Measure (E N)
def orientedMassMeasureValue : orientedMassMeasureType := @A056.orientedMassMeasure

def IsPointSumType := {N : ℕ} → {U : Opens (E N)} → {m : ℤ} → Bool → Current U m → Prop
def IsPointSumValue : IsPointSumType := @A056.IsPointSum

def IsRectifiableCurrentType := {N : ℕ} → {U : Opens (E N)} → {m : ℤ} → Bool → Current U m → Prop
def IsRectifiableCurrentValue : IsRectifiableCurrentType := @A056.IsRectifiableCurrent

def IsIntegerRectifiableType := {N : ℕ} → {U : Opens (E N)} → {m : ℤ} → Current U m → Prop
def IsIntegerRectifiableValue : IsIntegerRectifiableType := @A056.IsIntegerRectifiable

def IsRealRectifiableType := {N : ℕ} → {U : Opens (E N)} → {m : ℤ} → Current U m → Prop
def IsRealRectifiableValue : IsRealRectifiableType := @A056.IsRealRectifiable

def IsLocallyIntegralType := {N : ℕ} → {U : Opens (E N)} → {m : ℤ} → Current U m → Prop
def IsLocallyIntegralValue : IsLocallyIntegralType := @A056.IsLocallyIntegral

def IsIntegralCurrentType := {N : ℕ} → {U : Opens (E N)} → {m : ℤ} → Current U m → Prop
def IsIntegralCurrentValue : IsIntegralCurrentType := @A056.IsIntegralCurrent

end OrientedDataSpec
end A056
