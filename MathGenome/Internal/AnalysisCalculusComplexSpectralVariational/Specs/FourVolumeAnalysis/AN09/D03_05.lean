import Mathlib.Analysis.Normed.Operator.Bilinear

open Filter

namespace Specs.FourVolumeAnalysis.AN09.MintyBrowder
universe u

def surjectivity : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    Function.Surjective (ContinuousLinearMap.apply ℝ ℝ :
      X →L[ℝ] ((X →L[ℝ] ℝ) →L[ℝ] ℝ)) →
    ∀ C : X → X →L[ℝ] ℝ,
      (∀ D : Set X, Bornology.IsBounded D → Bornology.IsBounded (C '' D)) →
      (∀ x y z : X, Continuous (fun s : ℝ => C (x + s • y) z)) →
      (∀ x y : X, 0 ≤ (C x - C y) (x - y)) →
      Tendsto (fun x => C x x / ‖x‖) (comap (fun x : X => ‖x‖) atTop) atTop →
      Function.Surjective C

def uniqueSolvability : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    Function.Surjective (ContinuousLinearMap.apply ℝ ℝ :
      X →L[ℝ] ((X →L[ℝ] ℝ) →L[ℝ] ℝ)) →
    ∀ C : X → X →L[ℝ] ℝ,
      (∀ D : Set X, Bornology.IsBounded D → Bornology.IsBounded (C '' D)) →
      (∀ x y z : X, Continuous (fun s : ℝ => C (x + s • y) z)) →
      (∀ x y : X, x ≠ y → 0 < (C x - C y) (x - y)) →
      Tendsto (fun x => C x x / ‖x‖) (comap (fun x : X => ‖x‖) atTop) atTop →
      ∀ f : X →L[ℝ] ℝ, ∃! x : X, C x = f

def continuousUniqueSolvability : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    Function.Surjective (ContinuousLinearMap.apply ℝ ℝ :
      X →L[ℝ] ((X →L[ℝ] ℝ) →L[ℝ] ℝ)) →
    ∀ C : X → X →L[ℝ] ℝ,
      Continuous C →
      (∀ x y : X, x ≠ y → 0 < (C x - C y) (x - y)) →
      Tendsto (fun x => C x x / ‖x‖) (comap (fun x : X => ‖x‖) atTop) atTop →
      ∀ f : X →L[ℝ] ℝ, ∃! x : X, C x = f

end Specs.FourVolumeAnalysis.AN09.MintyBrowder
