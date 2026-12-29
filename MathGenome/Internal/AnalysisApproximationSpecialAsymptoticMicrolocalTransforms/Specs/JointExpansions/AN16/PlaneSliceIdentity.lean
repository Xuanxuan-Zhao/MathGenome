import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.PlaneFrames

open MeasureTheory JointExpansions.AN19
namespace JointExpansions.AN16.PlaneSliceIdentity.Expected

def uniform : Prop :=
  ∀ {d n : ℕ}, 1 ≤ d → d < n → ∀ f : SchwartzMap (E n) ℂ,
    uniformSchwartzPlane (d := d) (Td f)

def slice : Prop :=
  ∀ {d n : ℕ}, 1 ≤ d → d < n → ∀ (f : SchwartzMap (E n) ℂ)
    (V : Plane d n) (η : planeOffset V),
    (∫ y : planeOffset V, Complex.exp (-Complex.I * (dot y.val η.val : ℂ)) * Td f V y
      ∂subspaceVolume (planeOffset V)) = fourier f η.val

def frequency : Prop :=
  ∀ {d n : ℕ}, 1 ≤ d → d < n → ∀ ξ : E n, ∃ V : Plane d n, ξ ∈ planeOffset V

def injective : Prop :=
  ∀ {d n : ℕ}, 1 ≤ d → d < n →
    Function.Injective (fun f : SchwartzMap (E n) ℂ => Td (d := d) f)

end JointExpansions.AN16.PlaneSliceIdentity.Expected
