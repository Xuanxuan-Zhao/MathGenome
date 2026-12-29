import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.FiberPolar
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.PlaneSliceIdentity

noncomputable section
open MeasureTheory JointExpansions.AN19
open scoped ComplexConjugate
namespace JointExpansions.AN16.PlaneSlices
open FiberPolar

def backproject {d n : ℕ} (W : Plane d n)
    (g : (V : Plane d n) → planeOffset V → ℂ) (x : E n) : ℂ :=
  ∫ V, g V ((planeOffset V).orthogonalProjectionOnto x) ∂planeProbability W

namespace Expected
def adjoint : Prop :=
  ∀ {d n : ℕ}, 1 ≤ d → d < n → ∀ (W : Plane d n) (f : SchwartzMap (E n) ℂ)
    (g : (V : Plane d n) → planeOffset V → ℂ), uniformSchwartzPlane g →
    (∀ x, Integrable (fun V => g V ((planeOffset V).orthogonalProjectionOnto x))
      (planeProbability W)) ∧
    (∀ V, Integrable (fun y => Td f V y * conj (g V y)) (subspaceVolume (planeOffset V))) ∧
    Integrable (fun V => ∫ y, Td f V y * conj (g V y) ∂subspaceVolume (planeOffset V))
      (planeProbability W) ∧
    Integrable (fun x => f x * conj (backproject W g x)) (euclideanVolume n) ∧
    planeIntegral W (fun V y => Td f V y * conj (g V y)) =
      ∫ x, f x * conj (backproject W g x) ∂euclideanVolume n

def normal : Prop :=
  ∀ {d n : ℕ}, 1 ≤ d → d < n → ∀ (W : Plane d n) (f : SchwartzMap (E n) ℂ) (x : E n),
    Integrable (fun V => Td f V ((planeOffset V).orthogonalProjectionOnto x))
      (planeProbability W) ∧
    Integrable (fun z => weight d n z • f (x - z)) (euclideanVolume n) ∧
    backproject W (Td f) x =
      (area d / area n).toReal • ∫ z, weight d n z • f (x - z) ∂euclideanVolume n
end Expected
end JointExpansions.AN16.PlaneSlices
