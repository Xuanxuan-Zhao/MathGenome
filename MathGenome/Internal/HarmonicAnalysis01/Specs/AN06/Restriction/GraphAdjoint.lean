import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Restriction.GraphDispersion

open MeasureTheory
open scoped ENNReal

namespace Specs.AN06.Restriction.GraphAdjoint

open Specs.AN06.Fourier Specs.AN06.Oscillation Specs.AN06.Restriction.GraphDispersion

noncomputable section

/-- The adjoint formula on the patch, with the cutoff extended by zero. -/
def graphAdjointType : Type := ∀ {d : ℕ}, (Euclidean d → ℝ) →
  (Euclidean d → ℂ) → SchwartzMap (Spacetime d) ℂ → Euclidean d → ℂ

def graphAdjoint : graphAdjointType := fun φ χ F ξ =>
  star (χ ξ) * ∫ t : ℝ, Complex.exp ((-2 * Real.pi * (t * φ ξ) : ℝ) * Complex.I) *
    integralFourier (fun x => F (t, x)) ξ

/-- The spatial pairing, linear in the evolved input, using the convolution
representative of the multiplier. The time arguments are ordered as `(t,s)`. -/
def graphPairingType : Type := ∀ {d : ℕ}, Set (Euclidean d) → (Euclidean d → ℝ) →
  (Euclidean d → ℂ) → SchwartzMap (Spacetime d) ℂ → ℝ × ℝ → ℂ

def graphPairing : graphPairingType := fun U φ χ F p =>
  ∫ x, graphConvolution U φ χ (p.1 - p.2) (fun y => F (p.2, y)) x *
    star (F (p.1, x))

def adjointMemLpType : Prop :=
  ∀ {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ} {χ : Euclidean d → ℂ},
    CurvedPhase U φ → SmoothCompactAmplitude U χ →
    ∀ F : SchwartzMap (Spacetime d) ℂ,
      (∀ ξ : Euclidean d, Integrable (fun t : ℝ =>
        Complex.exp ((-2 * Real.pi * (t * φ ξ) : ℝ) * Complex.I) *
          integralFourier (fun x => F (t, x)) ξ)) ∧
      MemLp (graphAdjoint φ χ F) 2 (volume.restrict U)

def extensionPairingType : Prop :=
  ∀ {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ} {χ : Euclidean d → ℂ},
    CurvedPhase U φ → SmoothCompactAmplitude U χ →
    ∀ (F : SchwartzMap (Spacetime d) ℂ) (h : PatchL2 U),
      Integrable (fun p => graphExtension U φ χ h p * star (F p)) (spacetimeVolume d) ∧
      Integrable (fun ξ => h ξ * star (graphAdjoint φ χ F ξ)) (volume.restrict U) ∧
      (∫ p, graphExtension U φ χ h p * star (F p) ∂spacetimeVolume d) =
        ∫ ξ in U, h ξ * star (graphAdjoint φ χ F ξ)

def squaredNormType : Prop :=
  ∀ {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ} {χ : Euclidean d → ℂ},
    CurvedPhase U φ → SmoothCompactAmplitude U χ →
    ∀ F : SchwartzMap (Spacetime d) ℂ,
      Integrable (graphPairing U φ χ F) ((volume : Measure ℝ).prod volume) ∧
      (((eLpNorm (graphAdjoint φ χ F) 2 (volume.restrict U)).toReal ^ 2 : ℝ) : ℂ) =
        ∫ t : ℝ, ∫ s : ℝ, graphPairing U φ χ F (t, s)

def adjointBoundType : Prop :=
  ∀ {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ} {χ : Euclidean d → ℂ},
    CurvedPhase U φ → SmoothCompactAmplitude U χ →
    ∃ C : ℝ, 0 < C ∧ ∀ F : SchwartzMap (Spacetime d) ℂ,
      (eLpNorm (graphAdjoint φ χ F) 2 (volume.restrict U)).toReal ≤
        C * (eLpNorm F (graphInputExponent d) (spacetimeVolume d)).toReal

end

end Specs.AN06.Restriction.GraphAdjoint
