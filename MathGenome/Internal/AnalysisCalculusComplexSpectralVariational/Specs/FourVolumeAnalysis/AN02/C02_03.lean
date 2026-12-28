import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C03.FactorialBridge

open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C02.DerivativeInterfaces.Model
open Specs.D04.C03.HigherInterfaces.Model
open Specs.D04.C03.FactorialBridge.Model
open Specs.D04.C03.Symmetry.Model

namespace Specs.FourVolumeAnalysis.AN02

def ordered_partial_exists : Prop :=
  ∀ {n k : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set (E n)) (f : E n → Y) (x : E n), IsOpen U → x ∈ U → ContDiffOn ℝ k f U →
    ∀ (w : List (Fin n)) (i : Fin n), w.length + 1 ≤ k →
      HasDirectionalDerivative (orderedPartial w f) x (standardBasis n i)
        (orderedPartial (i :: w) f x)

def coordinate_coefficients : Prop :=
  ∀ {n k j : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set (E n)) (f : E n → Y) (x : E n), IsOpen U → x ∈ U → ContDiffOn ℝ k f U →
    j ≤ k → ∀ w : Fin j → Fin n,
      higherDifferential j f x (fun r => standardBasis n (w r)) =
        orderedPartial (List.ofFn w) f x

def coordinate_factorial : Prop :=
  ∀ {n k j : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set (E n)) (f : E n → Y) (x : E n), IsOpen U → x ∈ U → ContDiffOn ℝ k f U →
    j ≤ k → ∀ h : E n,
      (j.factorial : ℝ)⁻¹ • differentialDiagonal (higherDifferential j f x) h =
        ∑ α ∈ multiIndices n j,
          (multiIndexMonomial α h / (multiIndexFactorial α : ℝ)) • multiIndexPartial α f x

def second_differential_hessian : Prop :=
  ∀ {n k : ℕ} (U : Set (E n)) (f : E n → ℝ) (x : E n),
    IsOpen U → x ∈ U → ContDiffOn ℝ k f U → 2 ≤ k → ∀ u v : E n,
      higherDifferential 2 f x ![u,v] =
        dotProduct (coordinates n u) ((hessian f x).mulVec (coordinates n v))

end Specs.FourVolumeAnalysis.AN02
