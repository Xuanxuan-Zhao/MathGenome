import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSurfacePolar
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodyPolar
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C04_01
import Mathlib.Analysis.Calculus.Gradient.Basic

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace A056.Geometry

def polarVolume {n : ℕ} (K : Set (E n)) (z : E n) : ℝ :=
  (euclideanVolume n (diamondPolar ((fun x => x - z) '' K))).toReal

namespace GPolarFunctionalSpec

def polarVolumeType := ∀ {n : ℕ}, Set (E n) → E n → ℝ
def polarVolumeValue {n : ℕ} (K : Set (E n)) (z : E n) : ℝ :=
  (euclideanVolume n (diamondPolar ((fun x => x - z) '' K))).toReal

def polarVolume_integral : Prop := ∀ {n : ℕ} [NeZero n] (K : ConvexBody (E n))
    {z : E n}, z ∈ interior (K : Set (E n)) →
    polarVolume K z = (∫ u, ((bodySupport K u.val - ⟪u.val,z⟫)⁻¹)^n ∂σ n) / (n : ℝ)

def polarVolume_strictConvexOn : Prop := ∀ {n : ℕ} [NeZero n] (K : ConvexBody (E n)),
    StrictConvexOn ℝ (interior (K : Set (E n))) (polarVolume K)

def polarVolume_gradient : Prop := ∀ {n : ℕ} [NeZero n] (K : ConvexBody (E n))
    {z : E n}, z ∈ interior (K : Set (E n)) →
    HasGradientAt (polarVolume K)
      (((n : ℝ) + 1) • ∫ y in diamondPolar ((fun x => x - z) '' (K : Set (E n))),
        y ∂euclideanVolume n) z

def polarVolume_affine : Prop := ∀ {n : ℕ} [NeZero n] (K : Set (E n))
    (T : E n ≃ₗ[ℝ] E n) (b z : E n),
    diamondPolar ((fun y => y - (T z + b)) '' ((fun x => T x + b) '' K)) =
      LinearMap.adjoint T.symm.toLinearMap '' diamondPolar ((fun x => x - z) '' K) ∧
    polarVolume ((fun x => T x + b) '' K) (T z + b) =
      |T.det.val|⁻¹ * polarVolume K z

end GPolarFunctionalSpec
end A056.Geometry
