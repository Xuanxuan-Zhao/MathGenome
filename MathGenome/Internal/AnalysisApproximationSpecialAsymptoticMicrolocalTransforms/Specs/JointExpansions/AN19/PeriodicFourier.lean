import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.TorusBasis
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open MeasureTheory AN06.Fourier Complex
open scoped ENNReal
namespace JointExpansions.AN19.Periodic

variable (L : ℝ) (q : ℕ) [Fact (0 < L)]

abbrev Space := Lp ℂ 2 (haar L q)

def vol : Measure (Torus L q) := ENNReal.ofReal (L ^ q) • haar L q

def freq (k : Frequency q) (j : Fin q) : ℝ := 2 * Real.pi * k j / L

def weight (k : Frequency q) : ℝ := 1 + ∑ j, freq L q k j ^ 2

def shift (j : Fin q) (t : ℝ) : Space L q →ₗᵢ[ℂ] Space L q :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_left (haar L q)
    (fun i => ((if i = j then t else 0 : ℝ) : AddCircle L)))

/-- Integration by parts against every test vector differentiable under translation. -/
def Weak (j : Fin q) (f g : Space L q) : Prop :=
  ∀ φ ψ : Space L q, HasDerivAt (fun t => shift L q j t φ) ψ 0 →
    inner ℂ φ g = -inner ℂ ψ f

/-- Squared volume Sobolev norm. At each step include the previous order
and all first weak partials at that order (ordered derivatives with multiplicities). -/
def Energy : ℕ → Space L q → ℝ → Prop
  | 0, f, a => L ^ q * ‖f‖ ^ 2 = a
  | n+1, f, a => ∃ (g : Fin q → Space L q) (b : ℝ) (c : Fin q → ℝ),
      Energy n f b ∧ (∀ j, Weak L q j f (g j) ∧ Energy n (g j) (c j)) ∧
      b + ∑ j, c j = a

def Expected.basis : Prop :=
  ∀ (L : ℝ) (q : ℕ) [Fact (0 < L)],
    (∀ k x, mode L q k (fun j => ((x : Fin q → ℝ) j : AddCircle L)) =
      exp (I * ↑(∑ j, freq L q k j * x j))) ∧
    Orthonormal ℂ (modeL2 L q) ∧
    ∀ f : Space L q, HasSum (fun k => coefficient L q f k • modeL2 L q k) f ∧
      HasSum (fun k => L ^ q * ‖coefficient L q f k‖ ^ 2)
        (∫ x, ‖f x‖ ^ 2 ∂vol L q)

def Expected.weak : Prop :=
  ∀ (L : ℝ) (q : ℕ) [Fact (0 < L)] (j : Fin q) (f g : Space L q),
    Weak L q j f g ↔ ∀ k, coefficient L q g k =
      I * (freq L q k j : ℂ) * coefficient L q f k

def Expected.energy : Prop :=
  ∀ (L : ℝ) (q : ℕ) [Fact (0 < L)] (n : ℕ) (f : Space L q) (a : ℝ),
    Energy L q n f a ↔ HasSum
      (fun k => weight L q k ^ n * (L ^ q * ‖coefficient L q f k‖ ^ 2)) a

def Expected.angle : Prop :=
  ∀ (q : ℕ) [Fact (0 < 2 * Real.pi)] (k : Frequency q) (x : Fin q → ℝ),
    mode (2 * Real.pi) q k (fun j => (x j : AddCircle (2 * Real.pi))) =
      exp (I * ↑(∑ j, (k j : ℝ) * x j))

end JointExpansions.AN19.Periodic
