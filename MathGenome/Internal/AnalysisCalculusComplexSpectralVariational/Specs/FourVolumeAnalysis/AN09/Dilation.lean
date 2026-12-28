import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Power dilations in AN-09 §5.1. The adjoint of the embedding gives
the compression in H-coordinates. The contraction bound on T is a
hypothesis of the existence results. -/

namespace FourVolumeAnalysis.AN09

universe u v

def IsometricPowerDilationType :=
  ∀ {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
    (H →L[ℂ] H) → (H →ₗᵢ[ℂ] K) → (K →ₗᵢ[ℂ] K) → Prop

def IsometricPowerDilationValue : IsometricPowerDilationType.{u,v} :=
  fun {H _K} [_] [_] [_] [_] [_] [_] T j V =>
    ∀ (n : ℕ) (h : H),
      ContinuousLinearMap.adjoint j.toContinuousLinearMap ((V ^ n) (j h)) = (T ^ n) h

def MinimalIsometricPowerDilationType :=
  ∀ {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
    (H →L[ℂ] H) → (H →ₗᵢ[ℂ] K) → (K →ₗᵢ[ℂ] K) → Prop

def MinimalIsometricPowerDilationValue : MinimalIsometricPowerDilationType.{u,v} :=
  fun {H K} [_] [_] [_] [_] [_] [_] T j V =>
    IsometricPowerDilationValue T j V ∧
      (Submodule.span ℂ {y : K | ∃ (n : ℕ) (h : H), (V ^ n) (j h) = y}).topologicalClosure = ⊤

def UnitaryPowerDilationType :=
  ∀ {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
    (H →L[ℂ] H) → (H →ₗᵢ[ℂ] K) → (K ≃ₗᵢ[ℂ] K) → Prop

def UnitaryPowerDilationValue : UnitaryPowerDilationType.{u,v} :=
  fun {H _K} [_] [_] [_] [_] [_] [_] T j U =>
    ∀ (n : ℕ) (h : H),
      ContinuousLinearMap.adjoint j.toContinuousLinearMap ((U ^ n) (j h)) = (T ^ n) h

def MinimalUnitaryPowerDilationType :=
  ∀ {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
    (H →L[ℂ] H) → (H →ₗᵢ[ℂ] K) → (K ≃ₗᵢ[ℂ] K) → Prop

def MinimalUnitaryPowerDilationValue : MinimalUnitaryPowerDilationType.{u,v} :=
  fun {H K} [_] [_] [_] [_] [_] [_] T j U =>
    UnitaryPowerDilationValue T j U ∧
      (Submodule.span ℂ {y : K | ∃ (n : ℤ) (h : H), (U ^ n) (j h) = y}).topologicalClosure = ⊤

end FourVolumeAnalysis.AN09
