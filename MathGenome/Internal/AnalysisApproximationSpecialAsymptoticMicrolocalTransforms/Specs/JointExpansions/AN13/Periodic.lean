import MathGenome.Internal.FourierSobolev.P102.Periodic.Foundation

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace Specs.JointExpansions.AN13.Periodic

abbrev Circle := AddCircle (2 * Real.pi)
abbrev haar : Measure Circle := AddCircle.haarAddCircle
abbrev mode (k : ℤ) : C(Circle, ℂ) := fourier k

def frequencies (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)

/-- Fourier coefficients of representatives, with negative phase. -/
def coefficient (f : Circle → ℂ) (k : ℤ) : ℂ :=
  ∫ x, f x * conj (mode k x) ∂haar

def cosMode (k : ℕ) : C(Circle, ℝ) :=
  ⟨fun x => (mode k x).re, Complex.continuous_re.comp (mode k).continuous⟩

def sinMode (k : ℕ) : C(Circle, ℝ) :=
  ⟨fun x => (mode k x).im, Complex.continuous_im.comp (mode k).continuous⟩

def realTrigDegree (n : ℕ) : Submodule ℝ C(Circle, ℝ) :=
  Submodule.span ℝ (insert 1 ((cosMode '' Set.Icc 1 n) ∪ (sinMode '' Set.Icc 1 n)))

def complexTrigDegree (n : ℕ) : Submodule ℂ C(Circle, ℂ) :=
  Submodule.span ℂ (mode '' Set.Icc (-(n : ℤ)) (n : ℤ))

def dirichletKernel (n : ℕ) (x : Circle) : ℂ :=
  ∑ k ∈ frequencies n, mode k x

def partialSum (n : ℕ) (f : Circle → ℂ) (x : Circle) : ℂ :=
  ∑ k ∈ frequencies n, coefficient f k * mode k x

def convolution (f g : Circle → ℂ) (x : Circle) : ℂ :=
  ∫ y, f (x - y) * g y ∂haar

def CircleType := Type
def haarType := Measure Circle
def modeType := ℤ → C(Circle, ℂ)
def frequenciesType := ℕ → Finset ℤ
def coefficientType := (Circle → ℂ) → ℤ → ℂ
def cosModeType := ℕ → C(Circle, ℝ)
def sinModeType := ℕ → C(Circle, ℝ)
def realTrigDegreeType := ℕ → Submodule ℝ C(Circle, ℝ)
def complexTrigDegreeType := ℕ → Submodule ℂ C(Circle, ℂ)
def dirichletKernelType := ℕ → Circle → ℂ
def partialSumType := ℕ → (Circle → ℂ) → Circle → ℂ
def convolutionType := (Circle → ℂ) → (Circle → ℂ) → Circle → ℂ

end Specs.JointExpansions.AN13.Periodic
