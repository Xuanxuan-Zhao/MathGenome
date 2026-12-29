import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.WeylIdentity

noncomputable section
namespace JointExpansions.AN19.D02_03
open WeylOscillation

def oddTerms {d : ℕ} (J : ℕ) (a b : Family d) : Family d := fun h z =>
  ∑ j ∈ Finset.range J, if Odd j then
    2 * ((j.factorial : ℂ)⁻¹ * ((h.val : ℂ) / (2 * Complex.I)) ^ j *
      weylLambdaPower j (a h) (b h) z) else 0

def comm {d : ℕ} (a b : Family d) (h : SemiParam) :=
  (boundedWeyl h (a h)).comp (boundedWeyl h (b h)) -
  (boundedWeyl h (b h)).comp (boundedWeyl h (a h))

namespace Expected

def calculus : Prop :=
  WeylIdentity.Expected.composition ∧ WeylOscillation.Expected.convergence ∧
  WeylOscillation.Expected.expansion ∧ WeylOscillation.Expected.estimate

def parity : Prop := ∀ {d : ℕ} (a b : Family d), IsSemiSymbol a → IsSemiSymbol b →
  ∀ j h z, weylLambdaPower j (b h) (a h) z =
    (-1 : ℂ)^j * weylLambdaPower j (a h) (b h) z

def bounds : Prop := ∀ {d : ℕ} (a b : Family d), IsSemiSymbol a → IsSemiSymbol b →
  ∀ J : ℕ, 1 ≤ J → ∃ C : ℝ, 0 ≤ C ∧ ∀ h : SemiParam,
    ‖((h.val : ℂ)^J) • boundedWeyl h (remainder J a b h)‖ ≤ C * h.val^J ∧
    ‖comm a b h - boundedWeyl h (oddTerms J a b h)‖ ≤ C * h.val^J

def poisson : Prop := ∀ {d : ℕ} (a b : Family d), IsSemiSymbol a → IsSemiSymbol b →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ h : SemiParam,
    ‖(Complex.I / (h.val : ℂ)) • comm a b h -
      boundedWeyl h (poissonBracket (a h) (b h))‖ ≤ C * h.val^2

end Expected
end JointExpansions.AN19.D02_03
