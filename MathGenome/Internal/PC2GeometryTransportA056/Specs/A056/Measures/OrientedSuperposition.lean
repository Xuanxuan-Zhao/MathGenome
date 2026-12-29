import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.OrientedData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CurrentMeasure
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C03_TANGENT_COMPATIBILITY

noncomputable section
open MeasureTheory TopologicalSpace
open scoped ENNReal
namespace A056.OrientedSuperpositionSpec

private abbrev normInst (F : Type) [NormedAddCommGroup F] : ContinuousENorm F := inferInstance
local instance {N : ℕ} {m : ℤ} : ContinuousENorm (ExteriorVector N m) :=
  normInst (ExteriorVector N m)

def orientation : Prop :=
  ∀ {N : ℕ} {m : ℤ}, 1 ≤ m → m ≤ N → ∀ {M : Set (E N)},
    NullMeasurableSet M (H (exteriorArity N m)) →
    CountablyRectifiable (exteriorArity N m) M →
    ∃ (P : E N → G N (exteriorArity N m)) (ξ : E N → ExteriorVector N m),
      HasChartTangents M P ∧ AEStronglyMeasurable ξ ((H (exteriorArity N m)).restrict M) ∧
      (∀ᵐ x ∂(H (exteriorArity N m)).restrict M, OrientsPlane (m := m) (ξ x) (P x)) ∧
      (IsLocallyFiniteMeasure ((H (exteriorArity N m)).restrict M) →
        ∀ᵐ x ∂(H (exteriorArity N m)).restrict M, HasApproxTangent M x (P x))

def mass : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} {M : Set (E N)} {θ : E N → ℝ}
    {ξ : E N → ExteriorVector N m} {b : Bool}, OrientedCarrier b U m M θ ξ →
    ∃ h : HasLocallyFiniteMass (orientedCurrent U m M θ ξ),
      (currentMeasure _ h).map Subtype.val = orientedMassMeasure (exteriorArity N m) M θ

open Classical in
def superposition : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} {b : Bool}
    (M : ℕ → Set (E N)) (θ : ℕ → E N → ℝ) (ξ : ℕ → E N → ExteriorVector N m),
    (∀ i, OrientedCarrier b U m (M i) (θ i) (ξ i)) →
    (∀ K : Set (E N), IsCompact K → K ⊆ U →
      (∑' i, orientedMassMeasure (exteriorArity N m) (M i) (θ i) K) < ⊤) →
    ∃ (A : Set (E N)) (w : E N → ℝ) (η : E N → ExteriorVector N m),
      OrientedCarrier b U m A w η ∧ A ⊆ ⋃ i, M i ∧ A = Function.support w ∧
      (∀ᵐ x ∂H (exteriorArity N m), x ∈ ⋃ i, M i →
        ∃ s : ℕ → ℝ, (∀ i, x ∈ M i → (s i = 1 ∨ s i = -1) ∧ ξ i x = s i • η x) ∧
          HasSum (fun i => if x ∈ M i then s i * θ i x else 0) (w x)) ∧
      ∀ α : TestForm U m, HasSum (fun i => orientedCurrent U m (M i) (θ i) (ξ i) α)
        (orientedCurrent U m A w η α)

def points : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {b : Bool} (w : ℕ → E N → ℝ),
    (∀ i, Function.support (w i) ⊆ U ∧ (Function.support (w i)).Countable) →
    (b = true → ∀ i x, ∃ z : ℤ, w i x = z) →
    (∀ K : Set (E N), IsCompact K → K ⊆ U →
      (∑' i, ∑' x : K, ENNReal.ofReal |w i x|) < ⊤) →
    ∃ (v : E N → ℝ) (T : Current U 0), (∀ x, HasSum (fun i => w i x) (v x)) ∧
      IsPointSum b T ∧ (∀ α : TestForm U 0,
        HasSum (fun x => v x * α x (fun _ => 0)) (T α) ∧
        HasSum (fun i => ∑' x, w i x * α x (fun _ => 0)) (T α)) ∧
      ∃ h : HasLocallyFiniteMass T, (currentMeasure _ h).map Subtype.val =
        Measure.sum (fun x => ENNReal.ofReal |v x| • Measure.dirac x)

end A056.OrientedSuperpositionSpec
