import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Torus
import MathGenome.Internal.FourierSobolev.P102.Periodic.Foundation

/-! Fourier modes, coefficients and convolution for a torus of common period. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ComplexConjugate

namespace AN06.Fourier

abbrev Torus (T : ℝ) (d : ℕ) := TorusSpec.Torus T d

abbrev Frequency (d : ℕ) := TorusSpec.Frequency d

variable (T : ℝ) (d : ℕ)

/-- The product of the Haar probability measures on the coordinate circles. -/
abbrev haar [Fact (0 < T)] : Measure (Torus T d) := TorusSpec.haar T d

/-- The product of the positive-phase modes in the coordinate circles. -/
def mode (k : Frequency d) : C(Torus T d, ℂ) := TorusSpec.mode T d k

/-- The space of finite complex linear combinations of the modes. -/
def trigPolynomials : Submodule ℂ C(Torus T d, ℂ) := TorusSpec.trigPolynomials T d

/-- The negative-phase coefficient integral. -/
def coefficient [Fact (0 < T)] (f : Torus T d → ℂ) (k : Frequency d) : ℂ :=
  TorusSpec.coefficient T d f k

/-- The convolution integral with respect to normalized product Haar measure. -/
def convolution [Fact (0 < T)] (f g : Torus T d → ℂ) (x : Torus T d) : ℂ :=
  TorusSpec.convolution T d f g x

/-- Identify a one-coordinate tuple with its value at the unique coordinate. -/
def evalOne : Torus T 1 ≃ᵐ AddCircle T := TorusSpec.evalOne T

theorem haar_isProbability [Fact (0 < T)] : IsProbabilityMeasure (haar T d) :=
  inferInstance

theorem haar_isAddHaar [Fact (0 < T)] : IsAddHaarMeasure (haar T d) :=
  inferInstance

theorem mode_formula [Fact (0 < T)] (k : Frequency d) (x : Fin d → ℝ) :
    mode T d k (fun j => (x j : AddCircle T)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (↑(∑ j, (k j : ℝ) * x j) : ℂ) / T) := by
  change (∏ j, fourier (k j) (x j : AddCircle T)) = _
  simp_rw [fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem evalOne_measurePreserving [Fact (0 < T)] :
    MeasurePreserving (evalOne T) (haar T 1) (P102.Periodic.haar T) :=
  measurePreserving_funUnique (AddCircle.haarAddCircle (T := T)) (Fin 1)

theorem mode_one (k : Frequency 1) (x : Torus T 1) :
    mode T 1 k x = P102.Periodic.mode T (k 0) (evalOne T x) := by
  change (∏ j, fourier (k j) (x j)) = fourier (k 0) (x 0)
  exact Fintype.prod_subsingleton _ 0

theorem coefficient_one [Fact (0 < T)] (f : P102.Periodic.Circle T → ℂ) (k : Frequency 1) :
    coefficient T 1 (f ∘ evalOne T) k = P102.Periodic.coefficient T f (k 0) := by
  change (∫ x, f (evalOne T x) * mode T 1 (-k) x ∂haar T 1) =
    ∫ y, f y * conj (fourier (k 0) y) ∂P102.Periodic.haar T
  simp only [mode_one, Pi.neg_apply, P102.Periodic.mode, fourier_neg]
  exact (evalOne_measurePreserving T).integral_comp'
    (fun y => f y * conj (fourier (k 0) y))

theorem convolution_one [Fact (0 < T)] (f g : P102.Periodic.Circle T → ℂ) (x : Torus T 1) :
    convolution T 1 (f ∘ evalOne T) (g ∘ evalOne T) x =
      P102.Periodic.convolution T f g (evalOne T x) := by
  change (∫ y, f (evalOne T x - evalOne T y) * g (evalOne T y) ∂haar T 1) =
    ∫ y, f (evalOne T x - y) * g y ∂P102.Periodic.haar T
  exact (evalOne_measurePreserving T).integral_comp'
    (fun y => f (evalOne T x - y) * g y)

end AN06.Fourier
