import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.NormalSlice
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.OrientedSuperposition
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C03_TANGENTIAL_AREA

noncomputable section
open MeasureTheory TopologicalSpace Set
open scoped NNReal
namespace A056.IntegerSliceSpec

variable {N : ℕ} {U : Opens (E N)} {m : ℤ}

/-- Identify the target line of the chart differential with ℝ. -/
def scalar (D : E N →L[ℝ] E 1) : E N →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 1)).comp D

def orientation (m : ℤ) (D : E N → E N →L[ℝ] E 1)
    (ξ : E N → ExteriorVector N m) (x : E N) : ExteriorVector N (m-1) :=
  contract (m := m) (‖scalar (D x)‖⁻¹ • scalar (D x)) (ξ x)

/-- The level is taken in the original carrier. In degree zero the
integral against H⁰ counts points with their contraction signs. -/
def level (Q : Current U (m-1)) (R : Set (E N)) (θ : E N → ℝ)
    (ξ : E N → ExteriorVector N m) (D : E N → E N →L[ℝ] E 1) : Prop :=
  let μ := (H (exteriorArity N (m-1))).restrict R
  let ζ := orientation m D ξ
  IsIntegerRectifiable Q ∧
  NullMeasurableSet R (H (exteriorArity N (m-1))) ∧
  CountablyRectifiable (exteriorArity N (m-1)) R ∧
  LocallyIntegrableOn θ U μ ∧
  (∀ᵐ x ∂μ, D x ≠ 0 ∧ (∃ n : ℕ, 0 < n ∧ θ x = n) ∧ IsUnitSimple (m := m-1) (ζ x)) ∧
  (1 < m → OrientedCarrier true U (m-1) R θ ζ) ∧
  ∀ β : TestForm U (m-1), Integrable (fun x => θ x * ζ x (β x)) μ ∧
    Q β = ∫ x, θ x * ζ x (β x) ∂μ

def formula : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} {K : ℝ≥0}
    (T : Current U m) (h : IsLocallyNormal T) (f : U → ℝ) (hf : LipschitzWith K f)
    (M : Set (E N)) (θ : E N → ℝ) (ξ : E N → ExteriorVector N m),
    OrientedCarrier true U m M θ ξ → T = orientedCurrent U m M θ ξ →
    ∃ (F : E N → E 1) (P : E N → G N (exteriorArity N m))
      (D : E N → E N →L[ℝ] E 1),
      LipschitzWith K F ∧ (∀ x : U, F x 0 = f x) ∧
      SurfaceAreaSpec.onCharts M F P D ∧
      (∀ᵐ x ∂(H (exteriorArity N m)).restrict M,
        HasApproxTangent M x (P x) ∧ (D x).comp (P x).val = D x) ∧
      ∀ᵐ t ∂(volume : Measure ℝ),
        level (m := m) (currentSlice T h f hf t) (M ∩ {x | F x 0 = t}) θ ξ D

def integer : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} {K : ℝ≥0}, 1 ≤ m →
    ∀ (T : Current U m) (h : IsLocallyNormal T) (f : U → ℝ) (hf : LipschitzWith K f),
    IsIntegerRectifiable T →
    ∀ᵐ t ∂(volume : Measure ℝ), IsIntegerRectifiable (currentSlice T h f hf t)

end A056.IntegerSliceSpec
