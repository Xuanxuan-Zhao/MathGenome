import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C05.LagrangeMultipliers

open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C04.RegularLevel.Model
open Specs.D04.C05.ExtremaInterfaces.Model

namespace Specs.FourVolumeAnalysis.AN02

def regular_level_multiplier : Prop :=
  ∀ {n q : ℕ} (U : Set (E n)) (f : E n → ℝ) (G : E n → E q) (c : E q) (a : E n),
    IsOpen U → ContDiffOn ℝ 1 f U → ContDiffOn ℝ 1 G U →
    a ∈ level U G c →
    (LocalMinimumOn (level U G c) f a ∨ LocalMaximumOn (level U G c) f a) →
    Function.Surjective (fderiv ℝ G a) →
    ∃! ℓ : E q →L[ℝ] ℝ, fderiv ℝ f a = ℓ.comp (fderiv ℝ G a)

def multiplier_coordinates : Prop :=
  ∀ {q : ℕ} (ℓ : E q →L[ℝ] ℝ) (y : E q),
    ℓ y = ∑ i : Fin q, ℓ (standardBasis q i) * y i

def multiplier_gradient : Prop :=
  ∀ {n q : ℕ} (f : E n → ℝ) (G : E n → E q) (a : E n) (ℓ : E q →L[ℝ] ℝ),
    DifferentiableAt ℝ G a → fderiv ℝ f a = ℓ.comp (fderiv ℝ G a) →
    gradient f a = ∑ i : Fin q, ℓ (standardBasis q i) • gradient (fun x => G x i) a

def multiplier_iff_stationary : Prop :=
  ∀ {n q : ℕ} (f : E n → ℝ) (G : E n → E q) (a : E n) (ℓ : E q →L[ℝ] ℝ),
    DifferentiableAt ℝ f a → DifferentiableAt ℝ G a →
    (fderiv ℝ f a = ℓ.comp (fderiv ℝ G a) ↔
      HasFDerivAt (fun x => f x - ℓ (G x)) (0 : E n →L[ℝ] ℝ) a)

end Specs.FourVolumeAnalysis.AN02
