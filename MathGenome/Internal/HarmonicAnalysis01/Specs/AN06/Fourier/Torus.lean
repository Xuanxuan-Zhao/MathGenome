import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Constructions.Pi
import MathGenome.Internal.FourierSobolev.Specs.P102.Periodic.Foundation

/-! The objects and transports used in the product Fourier series of AN-06, Chapter 1. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators

namespace AN06.Fourier.TorusSpec

def TorusType := ℝ → ℕ → Type

/-- The torus with period `T` in every coordinate. -/
abbrev Torus (T : ℝ) (d : ℕ) : Type := Fin d → AddCircle T

def FrequencyType := ℕ → Type

abbrev Frequency (d : ℕ) : Type := Fin d → ℤ

variable (T : ℝ) (d : ℕ)

def HaarType := ∀ (T : ℝ) (d : ℕ) [Fact (0 < T)], Measure (Torus T d)

/-- The product of the normalized Haar measures in the individual coordinates. -/
abbrev haar [Fact (0 < T)] : Measure (Torus T d) :=
  Measure.pi fun _ : Fin d => AddCircle.haarAddCircle (T := T)

def ModeType := ∀ (T : ℝ) (d : ℕ), Frequency d → C(Torus T d, ℂ)

/-- The positive-phase Fourier mode at a vector of integer frequencies. -/
def mode (k : Frequency d) : C(Torus T d, ℂ) :=
  ⟨fun x => ∏ j, fourier (k j) (x j),
    continuous_finsetProd _ fun j _ => (fourier (k j)).continuous.comp (continuous_apply j)⟩

def TrigPolynomialsType := ∀ (T : ℝ) (d : ℕ), Submodule ℂ C(Torus T d, ℂ)

/-- Finite complex linear combinations of the torus modes. -/
def trigPolynomials : Submodule ℂ C(Torus T d, ℂ) :=
  Submodule.span ℂ (Set.range (mode T d))

def CoefficientType :=
  ∀ (T : ℝ) (d : ℕ) [Fact (0 < T)], (Torus T d → ℂ) → Frequency d → ℂ

/-- Fourier coefficient of a representative, with the negative phase. -/
def coefficient [Fact (0 < T)] (f : Torus T d → ℂ) (k : Frequency d) : ℂ :=
  ∫ x, f x * mode T d (-k) x ∂haar T d

def ConvolutionType :=
  ∀ (T : ℝ) (d : ℕ) [Fact (0 < T)], (Torus T d → ℂ) → (Torus T d → ℂ) → Torus T d → ℂ

/-- Convolution on representatives, using the Bochner integral. -/
def convolution [Fact (0 < T)] (f g : Torus T d → ℂ) (x : Torus T d) : ℂ :=
  ∫ y, f (x - y) * g y ∂haar T d

def EvalOneType := ∀ T : ℝ, Torus T 1 ≃ᵐ AddCircle T

/-- Evaluate at the unique coordinate. The inverse gives the constant tuple. -/
def evalOne : Torus T 1 ≃ᵐ AddCircle T :=
  MeasurableEquiv.funUnique (Fin 1) (AddCircle T)

def HaarIsProbability : Prop :=
  ∀ (T : ℝ) (d : ℕ) [Fact (0 < T)], IsProbabilityMeasure (haar T d)

def HaarIsAddHaar : Prop :=
  ∀ (T : ℝ) (d : ℕ) [Fact (0 < T)], IsAddHaarMeasure (haar T d)

def ModeFormula : Prop :=
  ∀ (T : ℝ) (d : ℕ) [Fact (0 < T)] (k : Frequency d) (x : Fin d → ℝ),
    mode T d k (fun j => (x j : AddCircle T)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (↑(∑ j, (k j : ℝ) * x j) : ℂ) / T)

def EvalOneMeasurePreserving : Prop :=
  ∀ (T : ℝ) [Fact (0 < T)],
    MeasurePreserving (evalOne T) (haar T 1) (P102.Periodic.Expected.haar T)

def ModeOne : Prop :=
  ∀ (T : ℝ) (k : Frequency 1) (x : Torus T 1),
    mode T 1 k x = P102.Periodic.Expected.mode T (k 0) (evalOne T x)

def CoefficientOne : Prop :=
  ∀ (T : ℝ) [Fact (0 < T)] (f : P102.Periodic.Expected.Circle T → ℂ) (k : Frequency 1),
    coefficient T 1 (f ∘ evalOne T) k = P102.Periodic.Expected.coefficient T f (k 0)

def ConvolutionOne : Prop :=
  ∀ (T : ℝ) [Fact (0 < T)] (f g : P102.Periodic.Expected.Circle T → ℂ) (x : Torus T 1),
    convolution T 1 (f ∘ evalOne T) (g ∘ evalOne T) x =
      P102.Periodic.Expected.convolution T f g (evalOne T x)

end AN06.Fourier.TorusSpec
