import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.IntervalPoly
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

noncomputable section
namespace JointExpansions.AN13
open Specs.JointExpansions.AN13.Periodic
open Polynomial Polynomial.Chebyshev

abbrev AngleCircle := Specs.JointExpansions.AN13.Periodic.Circle
abbrev CosInterval := Set.Icc (-1 : ℝ) 1

def cosPoint : C(AngleCircle, CosInterval) :=
  ⟨fun x => ⟨cosMode 1 x, by
    apply abs_le.mp
    change |(fourier (T := 2 * Real.pi) 1 x).re| ≤ 1
    exact (Complex.abs_re_le_norm _).trans
      (((fourier (T := 2 * Real.pi) 1).norm_coe_le_norm x).trans (fourier_norm _).le)⟩,
    by fun_prop⟩

variable (𝕂 : Type*) [RCLike 𝕂]

def cosineLift : C(CosInterval, 𝕂) →ₗ[𝕂] C(AngleCircle, 𝕂) where
  toFun f := f.comp cosPoint
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def evenSpace : Submodule 𝕂 C(AngleCircle, 𝕂) where
  carrier := {f | ∀ x, f (-x) = f x}
  zero_mem' _ := rfl
  add_mem' hf hg x := congrArg₂ (· + ·) (hf x) (hg x)
  smul_mem' c _ hf x := congrArg (c • ·) (hf x)

def cosineWave (k : ℕ) : C(AngleCircle, 𝕂) :=
  ⟨fun x => (cosMode k x : 𝕂), RCLike.continuous_ofReal.comp (cosMode k).continuous⟩

namespace Expected

def cosineAngle : Prop :=
  ∀ t : ℝ, (cosPoint (t : AngleCircle)).val = Real.cos t

def cosineIsometry : Prop :=
  ∀ (𝕂 : Type*) [RCLike 𝕂], Isometry (cosineLift 𝕂)

def cosineRange : Prop :=
  ∀ (𝕂 : Type*) [RCLike 𝕂], LinearMap.range (cosineLift 𝕂) = evenSpace 𝕂

def cosineChebyshev : Prop :=
  ∀ (𝕂 : Type*) [RCLike 𝕂] (k : ℕ), (T 𝕂 k).degree = k ∧
    cosineLift 𝕂 (intervalRestrict 𝕂 (-1) 1 (T 𝕂 k)) = cosineWave 𝕂 k

def cosineSpan : Prop :=
  ∀ (𝕂 : Type*) [RCLike 𝕂] (n : ℕ),
    (intervalPoly 𝕂 (-1) 1 n).map (cosineLift 𝕂) =
      Submodule.span 𝕂 (cosineWave 𝕂 '' Set.Iic n)

def cosineReal : Prop :=
  ∀ n : ℕ, (intervalPoly ℝ (-1) 1 n).map (cosineLift ℝ) =
    realTrigDegree n ⊓ evenSpace ℝ

def cosineComplex : Prop :=
  ∀ n : ℕ, (intervalPoly ℂ (-1) 1 n).map (cosineLift ℂ) =
    complexTrigDegree n ⊓ evenSpace ℂ

end Expected
end JointExpansions.AN13
