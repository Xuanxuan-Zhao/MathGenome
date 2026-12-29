import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MinimizerData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D01_VARIFOLD
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C04_DE_GIORGI
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace ContDiff
namespace A056.PerimeterTransportSpec
variable {n m : ℕ} {U W : Set (E n)}

/-- Absolute cofactor, equal to the cofactor for positive determinant.
The inverse derivative is evaluated at the image. -/
def normalMap (F : C1Diffeomorphism U W) (x : E n) : E n →L[ℝ] E n :=
  |(fderiv ℝ F.val.1 x).det| • (fderiv ℝ F.val.2 (F.val.1 x)).adjoint

def existence : Prop :=
  ∀ {m : ℕ} {U s : Set (E (m+1))}, IsOpen U →
    NullMeasurableSet s (euclideanVolume (m+1)) → IsBVLoc U (characteristic s) →
    ∃ V : Varifold U m, V.IsUnitBoundary s

def structureLaw : Prop :=
  ∀ {n m : ℕ} {U s : Set (E n)} {V : Varifold U m}, V.IsUnitBoundary s →
    V.IsIntegral ∧ IsPerimeterMeasure s V.weight ∧
    ∃ (ν : U → E n) (T : E n → G n m),
      IsOutwardPolar s V.weight ν ∧ V.Represents (reducedBoundary V.weight ν) (fun _ => 1) T ∧
      V.weight.map Subtype.val = (H m).restrict (reducedBoundary V.weight ν) ∧
      ∀ᵐ x ∂V.weight, x.val ∈ reducedBoundary V.weight ν ∧
        ν x = reducedNormal V.weight ν x.val ∧
        HasApproxTangent (reducedBoundary V.weight ν) x.val (T x.val) ∧
        ∀ v, (T x.val).val v = v - ⟪ν x, v⟫ • ν x

def piola : Prop :=
  ∀ {n : ℕ} {U W : Set (E n)} (F : C1Diffeomorphism U W),
    ContDiffOn ℝ ∞ F.val.1 U → ContDiffOn ℝ ∞ F.val.2 W →
    ∀ Y, IsBVTest W Y → ∀ x ∈ U,
      divergence (fun z => (normalMap F z).adjoint (Y (F.val.1 z))) x =
        |(fderiv ℝ F.val.1 x).det| * divergence Y (F.val.1 x)

def jacobian : Prop :=
  ∀ {n m : ℕ} {U W : Set (E n)} (F : C1Diffeomorphism U W)
    (x : U) (P : G n m) (v : E n), ‖v‖ = 1 →
    (∀ z, P.val z = z - ⟪v,z⟫ • v) →
    ‖normalMap F x v‖ = planeJacobian (fderiv ℝ F.val.1 x) P

/-- The two polar identities specify the entire pushed vector measure,
including its total variation. Only the part of s in U is transported. -/
def transport : Prop :=
  ∀ {n m : ℕ} {U W s : Set (E n)} (F : C1Diffeomorphism U W),
    ContDiffOn ℝ ∞ F.val.1 U → ContDiffOn ℝ ∞ F.val.2 W →
    NullMeasurableSet s (euclideanVolume n) →
    ∀ {V : Varifold U m}, V.IsUnitBoundary s → ∀ {ν}, IsOutwardPolar s V.weight ν →
    let f : U → W := fun x => ⟨F.val.1 x, F.property.2.2.1 x.property⟩
    let a := fun x : U => normalMap F x (ν x)
    let t := F.val.1 '' (s ∩ U)
    HasLocallyFinitePerimeter W t ∧
    ∃ (R : Varifold W m) (w : W → E n), R.IsUnitBoundary t ∧ R.val = V.push F ∧
      IsOutwardPolar t R.weight w ∧
      R.weight = (V.weight.withDensity (fun x => ENNReal.ofReal ‖a x‖)).map f ∧
      ∀ᵐ x ∂V.weight, ‖a x‖ • w (f x) = a x

def similarity : Prop :=
  ∀ {n : ℕ} {U : Set (E n)}, IsOpen U → ∀ (b : E n) (Q : E n ≃ₗᵢ[ℝ] E n)
    {r : ℝ}, 0 < r →
    let f := fun x => b + r • Q x
    ∃ F : C1Diffeomorphism U (f '' U), F.val.1 = f ∧
      ContDiffOn ℝ ∞ F.val.1 U ∧ ContDiffOn ℝ ∞ F.val.2 (f '' U) ∧
      ∀ x ∈ U, ∀ v, normalMap F x v = r^(n-1) • Q v

end A056.PerimeterTransportSpec
