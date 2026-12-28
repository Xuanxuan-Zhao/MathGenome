import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic

namespace Specs.FourVolumeAnalysis.AN09

def realSpectralRadiusType : Type _ :=
  ∀ {A : Type*} [NormedRing A] [NormedAlgebra ℂ A], A → ℝ

noncomputable def realSpectralRadius {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (T : A) : ℝ := sSup ((fun z : ℂ => ‖z‖) '' spectrum ℂ T)

def resolventLaws : Prop :=
  ∀ {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (T : A) (z : ℂ), z ∈ resolventSet ℂ T →
      (algebraMap ℂ A z - T) * resolvent T z = 1 ∧
      resolvent T z * (algebraMap ℂ A z - T) = 1

def memResolventSetIffBoundedInverse : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : X →L[ℂ] X) (z : ℂ), z ∈ resolventSet ℂ T ↔
      ∃ S : X →L[ℂ] X, (∀ x, z • S x - T (S x) = x) ∧ (∀ x, S (z • x - T x) = x)

def spectrumZeroSpace : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [Subsingleton X] (T : X →L[ℂ] X), spectrum ℂ T = ∅

def spectralRadiusToReal : Prop :=
  ∀ {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (T : A), (spectrum ℂ T).Nonempty →
      (spectralRadius ℂ T).toReal = sSup ((fun z : ℂ => ‖z‖) '' spectrum ℂ T)

end Specs.FourVolumeAnalysis.AN09
