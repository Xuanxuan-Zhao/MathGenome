import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C02_01
import MathGenome.Internal.MultivariableAnalysis.D04.C03.FactorialBridge

open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C02.DerivativeInterfaces.Model
open Specs.D04.C03.HigherInterfaces.Model
open Specs.D04.C03.FactorialBridge.Model
open Specs.D04.C03.Symmetry.Model

namespace FourVolumeAnalysis.AN02

theorem ordered_partial_exists :
  ∀ {n k : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set (E n)) (f : E n → Y) (x : E n), IsOpen U → x ∈ U → ContDiffOn ℝ k f U →
    ∀ (w : List (Fin n)) (i : Fin n), w.length + 1 ≤ k →
      HasDirectionalDerivative (orderedPartial w f) x (standardBasis n i)
        (orderedPartial (i :: w) f x) := by
  intro n k Y _ _ U f x hU hx hf w i hw
  exact D04.orderedPartial_hasDerivative w U f x (finite_pointwise (w.length + 1) U f hU
    (hf.of_le (by exact_mod_cast hw)) x hx) i

theorem coordinate_coefficients :
  ∀ {n k j : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set (E n)) (f : E n → Y) (x : E n), IsOpen U → x ∈ U → ContDiffOn ℝ k f U →
    j ≤ k → ∀ w : Fin j → Fin n,
      higherDifferential j f x (fun r => standardBasis n (w r)) =
        orderedPartial (List.ofFn w) f x := by
  intro n k j Y _ _ U f x hU hx hf hj w
  exact D04.higherDifferential_basis j U f x (finite_pointwise j U f hU
    (hf.of_le (by exact_mod_cast hj)) x hx) w

theorem coordinate_factorial :
  ∀ {n k j : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set (E n)) (f : E n → Y) (x : E n), IsOpen U → x ∈ U → ContDiffOn ℝ k f U →
    j ≤ k → ∀ h : E n,
      (j.factorial : ℝ)⁻¹ • differentialDiagonal (higherDifferential j f x) h =
        ∑ α ∈ multiIndices n j,
          (multiIndexMonomial α h / (multiIndexFactorial α : ℝ)) • multiIndexPartial α f x := by
  intro n k j Y _ _ U f x hU hx hf hj h
  exact D04.factorial_bridge j U f x (finite_pointwise j U f hU
    (hf.of_le (by exact_mod_cast hj)) x hx) h

theorem second_differential_hessian :
  ∀ {n k : ℕ} (U : Set (E n)) (f : E n → ℝ) (x : E n),
    IsOpen U → x ∈ U → ContDiffOn ℝ k f U → 2 ≤ k → ∀ u v : E n,
      higherDifferential 2 f x ![u,v] =
        dotProduct (coordinates n u) ((hessian f x).mulVec (coordinates n v)) := by
  intro n k U f x hU hx hf hk u v
  exact D04.higherDifferential_two_hessian U f x (finite_pointwise 2 U f hU
    (hf.of_le (by exact_mod_cast hk)) x hx) u v

end FourVolumeAnalysis.AN02
