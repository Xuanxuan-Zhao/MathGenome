import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Fundamental
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.AngularFourier
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section
open Real MeasureTheory MvPolynomial
open scoped FourierTransform LineDeriv ComplexConjugate SchwartzMap
namespace FourVolumes.EQ01.ShiftSymbol.Spec
open FourVolumes.EQ01.Spatial.Spec

variable {n : ℕ}
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ
abbrev TD (n : ℕ) := TemperedDistribution (Space n) ℂ

def argument (a : ℂ) (η : Space n) (t : ℝ) (ξ : Space n) (j : Fin n) : ℂ :=
  a * Complex.I * ξ j + t * (η j : ℂ)

def symbol (P : Poly n) (η : Space n) (t : ℝ) (ξ : Space n) : ℂ :=
  eval (argument 1 η t ξ) P

/-- Complex division gives zero at a zero denominator. -/
def ratio (P : Poly n) (η : Space n) (t : ℝ) (ξ : Space n) : ℂ :=
  conj (symbol P η t ξ) / symbol P η t ξ

def word (a : ℂ) (η : Space n) (t : ℝ) (T : TD n) : List (Fin n) → TD n
  | [] => T
  | j :: l =>
    let S := word a η t T l
    a • ∂_{EuclideanSpace.single j (1 : ℝ)} S + ((t : ℂ) * η j) • S

def shifted (P : Poly n) (a : ℂ) (η : Space n) (t : ℝ) (T : TD n) : TD n :=
  ∑ d ∈ P.support, P.coeff d • word a η t T (d.toMultiset.sort (· ≤ ·))

/-- Angular symbols on Mathlib's frequency space are pulled back by ζ ↦ 2πζ. -/
def derivativeType : Prop := ∀ {n : ℕ} (T : TD n) (v : Space n),
  𝓕 (∂_{v} T) = TemperedDistribution.smulLeftCLM ℂ
    (fun ζ => Complex.I * (inner ℝ ((2 * π) • ζ) v : ℂ)) (𝓕 T)

def diracType : Prop := ∀ n : ℕ,
  𝓕 (TemperedDistribution.delta (0 : Space n)) = volume.toTemperedDistribution

def directionType : Prop := ∀ {n : ℕ} (P : Poly n), 0 < P.totalDegree →
  ∃ η : Space n, ‖η‖ = 1 ∧
    eval (fun j => (η j : ℂ)) (homogeneousComponent P.totalDegree P) ≠ 0

def solutionType : Prop := ∀ {n : ℕ} (P : Poly n) (η : Space n) (t : ℝ),
  Measurable (ratio P η t) ∧ (∀ ξ, ‖ratio P η t ξ‖ ≤ 1) ∧
  (∀ ξ, symbol P η t ξ * ratio P η t ξ =
    eval (argument (-1) η t ξ) (MvPolynomial.map (starRingEnd ℂ) P)) ∧
  ∃ B : TD n, (∀ φ : SchwartzMap (Space n) ℂ,
    B φ = ∫ ζ, φ ζ * ratio P η t ((2 * π) • ζ)) ∧
    shifted P 1 η t (𝓕⁻ B) =
      shifted (MvPolynomial.map (starRingEnd ℂ) P) (-1) η t
        (TemperedDistribution.delta 0)

end FourVolumes.EQ01.ShiftSymbol.Spec
