import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Euler

namespace LocalUniformity.MaxKernelSpec

/-- A point with real part `c` and imaginary part `t`. -/
def vertical (c t : ℝ) : ℂ := (c : ℂ) + (t : ℂ) * Complex.I

noncomputable def abscissa (L : ℝ) : ℝ := 1 + 1 / L

noncomputable def scale (L w : ℝ) : ℝ := (Real.log w + Real.log (3 * L)) / L

def Maximizes (f : ArithmeticSequence) (L β : ℝ) : Prop :=
  |β| ≤ L ∧ ∀ t : ℝ, |t| ≤ L →
    ‖EulerSpec.dirichletSeries f (vertical (abscissa L) t)‖ ≤
      ‖EulerSpec.dirichletSeries f (vertical (abscissa L) β)‖

noncomputable def difference (f : ArithmeticSequence) (L w β u t : ℝ) : ℂ :=
  EulerSpec.dirichletSeries f (vertical (abscissa L + u) t) *
    (1 - (w : ℂ) ^ vertical (-u) (β - t))

/-- Here `L = log X`, so the upper bound on `w` is `X^(1/3)`. -/
def Admissible (L w : ℝ) : Prop := 1 ≤ w ∧ w ≤ Real.exp (L / 3)

def zetaVerticalStatement : Prop :=
  ∃ C > (0 : ℝ), ∀ L v : ℝ, 2 ≤ L →
    ‖riemannZeta (vertical (abscissa L) v)‖ ≤
      C * (Real.log (3 + |v|) + L / (1 + L * |v|))

def zetaRealStatement : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ L : ℝ, 2 ≤ L →
    A * L ≤ (riemannZeta (abscissa L : ℂ)).re ∧
      ‖riemannZeta (abscissa L : ℂ)‖ ≤ B * L

def maximizerExistsStatement : Prop :=
  ∀ (f : ArithmeticSequence) (L : ℝ), OneBounded f → 2 ≤ L →
    ∃ β : ℝ, Maximizes f L β

def comparisonStatement : Prop :=
  ∀ (f : ArithmeticSequence) (L β t : ℝ), OneBounded f →
    CompletelyMultiplicative f → f 1 = 1 → 2 ≤ L → Maximizes f L β → |t| ≤ L →
    ‖EulerSpec.dirichletSeries f (vertical (abscissa L) t)‖ ≤
      ‖riemannZeta (abscissa L : ℂ)‖ ^ (3 / 4 : ℝ) *
        ‖riemannZeta (vertical (abscissa L) (t - β))‖ ^ (1 / 4 : ℝ)

def boundaryStatement : Prop :=
  ∃ C > (0 : ℝ), ∀ (f : ArithmeticSequence) (L w β t : ℝ),
    OneBounded f → CompletelyMultiplicative f → f 1 = 1 →
    2 ≤ L → Admissible L w → Maximizes f L β → |t| ≤ L →
    ‖difference f L w β 0 t‖ ≤ C * L * scale L w ^ (1 / 4 : ℝ)

def interiorStatement : Prop :=
  ∃ C > (0 : ℝ), ∀ (f : ArithmeticSequence) (L w β u t : ℝ),
    OneBounded f → CompletelyMultiplicative f → f 1 = 1 →
    2 ≤ L → Admissible L w → Maximizes f L β → 0 < u → |t| ≤ L / 2 →
    ‖difference f L w β u t‖ ≤ C * (L * scale L w ^ (1 / 4 : ℝ) + u)

def exteriorStatement : Prop :=
  ∃ C > (0 : ℝ), ∀ (f : ArithmeticSequence) (L w β u t : ℝ),
    OneBounded f → CompletelyMultiplicative f → f 1 = 1 →
    2 ≤ L → Admissible L w → Maximizes f L β → 0 < u → L / 2 < |t| →
    ‖difference f L w β u t / vertical (abscissa L + u) t‖ ≤ C

end LocalUniformity.MaxKernelSpec
