import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.HarmonicData
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section
open MeasureTheory Set JointExpansions.AN19
open scoped ContDiff ComplexConjugate
namespace JointExpansions.AN16.Expected.SphereCalculus

def area : Prop := surfaceMeasure 3 univ = ENNReal.ofReal (4 * Real.pi) ∧
  IsProbabilityMeasure sphereAreaProb

def circleLength : Prop := ∀ x : Direction 3,
  (subspaceVolume (perp x)).toSphere univ = ENNReal.ofReal (2 * Real.pi)

def invariant : Prop := ∀ A : E 3 ≃ₗᵢ[ℝ] E 3,
  MeasurePreserving (fun x : Direction 3 => (⟨A x.val, by simp⟩ : Direction 3))
    sphereAreaProb sphereAreaProb

def skew : Prop := ∀ (j : Fin 3) (f g : Direction 3 → ℂ),
  ContDiffOn ℝ ∞ (radialExtension f) {0}ᶜ →
  ContDiffOn ℝ ∞ (radialExtension g) {0}ᶜ →
  (∫ x, rotationDeriv j f x * conj (g x) ∂sphereAreaProb) =
    -(∫ x, f x * conj (rotationDeriv j g x) ∂sphereAreaProb)

def sumSquares : Prop := ∀ f : Direction 3 → ℂ,
  ContDiffOn ℝ ∞ (radialExtension f) {0}ᶜ →
  ∀ x, sphereLaplacian f x = ∑ j : Fin 3, rotationDeriv j (rotationDeriv j f) x

def eigenvalue : Prop := ∀ (l : ℕ) (f : Direction 3 → ℂ), f ∈ sphericalHarmonics l →
  ∀ x, sphereLaplacian f x = -((l : ℂ) * (l + 1)) * f x

def rotate : Prop := ∀ (l : ℕ) (f : Direction 3 → ℂ), f ∈ sphericalHarmonics l →
  ∀ A : E 3 ≃ₗᵢ[ℝ] E 3, (fun x : Direction 3 => f ⟨A x.val, by simp⟩) ∈ sphericalHarmonics l

def differentiate : Prop := ∀ (l : ℕ) (f : Direction 3 → ℂ), f ∈ sphericalHarmonics l →
  ∀ j, rotationDeriv j f ∈ sphericalHarmonics l

end JointExpansions.AN16.Expected.SphereCalculus
