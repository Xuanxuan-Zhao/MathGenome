import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Contours
import Mathlib.Algebra.Polynomial.AlgebraMap

namespace Specs.FourVolumeAnalysis.AN09

open ExpandedFA.BanachAlgebra.ContourCalculus (Cycle)

universe u
noncomputable section

def leftRegularType := ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A],
  A →ₐ[ℂ] (A →L[ℂ] A)

def leftRegular (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] :
    A →ₐ[ℂ] (A →L[ℂ] A) where
  toFun := ContinuousLinearMap.mul ℂ A
  map_zero' := map_zero (ContinuousLinearMap.mul ℂ A)
  map_add' := map_add (ContinuousLinearMap.mul ℂ A)
  map_one' := ContinuousLinearMap.ext fun x => one_mul x
  map_mul' a b := ContinuousLinearMap.ext fun x => mul_assoc a b x
  commutes' z := ContinuousLinearMap.ext fun x => Algebra.smul_def z x |>.symm

def leftRegularLaws : Prop :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [Nontrivial A],
  let L := leftRegular A
  Continuous L ∧ Function.Injective L ∧
  ∀ a : A, (‖L a‖ ≤ ‖a‖ ∧ ‖a‖ ≤ ‖L a‖ * ‖(1 : A)‖) ∧
    (IsUnit (L a) ↔ IsUnit a) ∧ spectrum ℂ (L a) = spectrum ℂ a ∧
    ∀ z ∈ resolventSet ℂ a, L (resolvent a z) = resolvent (L a) z

def leftRegularContour : Prop :=
  ∀ {A : Type u} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [Nontrivial A] (T : A) (U : Set ℂ), IsOpen U → spectrum ℂ T ⊆ U →
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U →
      leftRegular A (holomorphicValue T U f) = holomorphicValue (leftRegular A T) U f ∧
      ∀ Γ : Cycle, Γ.Admissible (spectrum ℂ T) U →
        leftRegular A (contourValue Γ T f) = holomorphicValue (leftRegular A T) U f

def leftRegularCalculus : Prop :=
  ∀ {A : Type u} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [Nontrivial A] (T : A) (U : Set ℂ),
    IsOpen U → spectrum ℂ T ⊆ U →
    holomorphicValue T U (fun _ => 1) = 1 ∧
    holomorphicValue T U id = T ∧
    (∀ p : Polynomial ℂ, holomorphicValue T U (fun z => p.eval z) = Polynomial.aeval T p) ∧
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U →
      (∀ Γ : Cycle, Γ.Admissible (spectrum ℂ T) U →
        holomorphicValue T U f = contourValue Γ T f) ∧
      (∀ (V W : Set ℂ) (g : ℂ → ℂ), IsOpen V → IsOpen W →
        spectrum ℂ T ⊆ W → W ⊆ U ∩ V → DifferentiableOn ℂ g V →
        Set.EqOn f g W → holomorphicValue T U f = holomorphicValue T V g) ∧
      (∀ g : ℂ → ℂ, DifferentiableOn ℂ g U →
        (∀ α β : ℂ, holomorphicValue T U (fun z => α * f z + β * g z) =
          α • holomorphicValue T U f + β • holomorphicValue T U g) ∧
        holomorphicValue T U (fun z => f z * g z) =
          holomorphicValue T U f * holomorphicValue T U g) ∧
      spectrum ℂ (holomorphicValue T U f) = f '' spectrum ℂ T ∧
      ∀ S : A, Commute S T → Commute S (holomorphicValue T U f)

end
end Specs.FourVolumeAnalysis.AN09
