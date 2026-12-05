import Mathlib.Analysis.Fourier.LpSpace

/-!
The Euclidean convention of AN-06, Chapter 1. The coordinate and integral
identities are stated for all finite dimensions and in particular for (d \ge 1).
-/

open MeasureTheory
open scoped FourierTransform

namespace Specs.AN06.Fourier

noncomputable section

def euclideanType : Type 1 := ℕ → Type
abbrev Euclidean : euclideanType := fun d => EuclideanSpace ℝ (Fin d)

def schwartzType : Type 1 := ℕ → Type
abbrev Schwartz : schwartzType := fun d => SchwartzMap (Euclidean d) ℂ

def l2Type : Type 1 := ℕ → Type
abbrev L2 : l2Type := fun d => Lp ℂ 2 (volume : Measure (Euclidean d))

def coordinateBasisType : Type := (d : ℕ) → OrthonormalBasis (Fin d) ℝ (Euclidean d)
def coordinateBasis : coordinateBasisType := fun d => EuclideanSpace.basisFun (Fin d) ℝ

def dotType : Type := ∀ {d : ℕ}, Euclidean d → Euclidean d → ℝ
def dot : dotType := fun x y => inner ℝ x y

def integralFourierType : Type := ∀ {d : ℕ}, (Euclidean d → ℂ) → Euclidean d → ℂ
def integralFourier : integralFourierType := fun f => 𝓕 f

def integralFourierInvType : Type := ∀ {d : ℕ}, (Euclidean d → ℂ) → Euclidean d → ℂ
def integralFourierInv : integralFourierInvType := fun f => 𝓕⁻ f

def schwartzFourierType : Type := (d : ℕ) → Schwartz d ≃L[ℂ] Schwartz d
def schwartzFourier : schwartzFourierType :=
  fun d => FourierTransform.fourierCLE ℂ (Schwartz d)

def l2FourierType : Type := (d : ℕ) → L2 d ≃ₗᵢ[ℂ] L2 d
def l2Fourier : l2FourierType := fun d => Lp.fourierTransformₗᵢ (Euclidean d) ℂ

def coordinateBasisApplyType : Prop := ∀ {d : ℕ} (j : Fin d),
  coordinateBasis d j = EuclideanSpace.single j 1

def dotCoordinateBasisType : Prop := ∀ {d : ℕ} (x : Euclidean d) (j : Fin d),
  dot x (coordinateBasis d j) = x j

def dotEqSumType : Prop := ∀ {d : ℕ} (x y : Euclidean d),
  dot x y = ∑ j, x j * y j

def normEqSqrtSumType : Prop := ∀ {d : ℕ} (x : Euclidean d),
  ‖x‖ = Real.sqrt (∑ j, (x j) ^ 2)

def coordinatesMeasurePreservingType : Prop := ∀ (d : ℕ),
  MeasurePreserving (fun x : Euclidean d => (fun j : Fin d => x j))
    volume (Measure.pi (fun _ : Fin d => (volume : Measure ℝ)))

def integralFourierApplyType : Prop := ∀ {d : ℕ} (f : Euclidean d → ℂ) (ξ : Euclidean d),
  integralFourier f ξ =
    ∫ x, f x * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (dot x ξ : ℝ)) ∂volume

def integralFourierInvApplyType : Prop := ∀ {d : ℕ} (g : Euclidean d → ℂ) (x : Euclidean d),
  integralFourierInv g x =
    ∫ ξ, g ξ * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (dot x ξ : ℝ)) ∂volume

def schwartzFourierApplyType : Prop := ∀ {d : ℕ} (f : Schwartz d) (ξ : Euclidean d),
  schwartzFourier d f ξ = integralFourier (f : Euclidean d → ℂ) ξ

def schwartzFourierInvApplyType : Prop := ∀ {d : ℕ} (g : Schwartz d) (x : Euclidean d),
  (schwartzFourier d).symm g x = integralFourierInv (g : Euclidean d → ℂ) x

def l2FourierToLpType : Prop := ∀ {d : ℕ} (f : Schwartz d),
  l2Fourier d (f.toLp 2 volume) = (schwartzFourier d f).toLp 2 volume

def l2FourierInvToLpType : Prop := ∀ {d : ℕ} (g : Schwartz d),
  (l2Fourier d).symm (g.toLp 2 volume) = ((schwartzFourier d).symm g).toLp 2 volume

end

end Specs.AN06.Fourier
