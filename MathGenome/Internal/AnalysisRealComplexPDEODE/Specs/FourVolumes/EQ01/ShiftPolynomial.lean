import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Fundamental
import MathGenome.Internal.FourierSobolev.P102.U4.DistributionOperations
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace FourVolumes.EQ01.ShiftPolynomial.Spec
open FourVolumes.EQ01.Fundamental.Spec P102.U4 MvPolynomial
open scoped RealInnerProductSpace ContDiff
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ
abbrev D (n : ℕ) := WholeDist n ℂ
variable {n : ℕ}

def weight (η : Space n) (t : ℝ) : SmoothCoefficient ℂ (⊤ : Spatial.Spec.Domain n) :=
  ⟨fun x => Complex.exp ((t : ℂ) * ↑⟪η, x⟫), by
    apply ContDiff.contDiffOn
    change ContDiff ℝ ∞ (fun x => Complex.exp ((t : ℂ) * Complex.ofRealCLM (innerSL ℝ η x)))
    fun_prop⟩

def shift (η : Space n) (s t : ℂ) : Poly n →ₐ[ℂ] Poly n :=
  aeval fun i => C s * X i + C (t * ↑(η i))

def equation (P Q : Poly n) (η : Space n) (t : ℝ) (U : D n) : Prop :=
  Operator (shift η 1 t P) U = Operator (shift η (-1) t Q) (deltaZero n ℂ)

def topPart (Q : Poly n) (η : Space n) (m : ℕ) : ℂ :=
  ∑ a ∈ Q.support, if a.sum (fun _ k => k) = m then
    eval (fun i => (η i : ℂ)) (monomial a (Q.coeff a)) else 0

def conjugationType : Prop :=
  ∀ {n : ℕ} (P Q : Poly n) (η : Space n) (t : ℝ) (U : D n), equation P Q η t U →
    Operator P (distributionMultiplier (weight η t) U) =
      Operator (shift η (-1) (2 * t) Q) (deltaZero n ℂ)

def polynomialType : Prop :=
  ∀ {n : ℕ} (Q : Poly n) (η : Space n) (m : ℕ), Q.totalDegree ≤ m →
    ∃ A : ℕ → D n, A m = (2 ^ m * topPart Q η m) • deltaZero n ℂ ∧
      ∀ t : ℝ, Operator (shift η (-1) (2 * t) Q) (deltaZero n ℂ) =
        ∑ k : Fin (m+1), (t : ℂ) ^ k.val • A k.val

def extractionType : Prop :=
  ∀ {n : ℕ} (P Q : Poly n) (η : Space n) (m : ℕ), Q.totalDegree ≤ m →
    topPart Q η m ≠ 0 → ∀ t : Fin (m+1) → ℝ, Function.Injective t →
    ∀ U : Fin (m+1) → D n, (∀ j, equation P Q η (t j) (U j)) →
    ∃ c : Fin (m+1) → ℂ, IsFundamentalSolution P
      (∑ j, c j • distributionMultiplier (weight η (t j)) (U j))
end FourVolumes.EQ01.ShiftPolynomial.Spec
