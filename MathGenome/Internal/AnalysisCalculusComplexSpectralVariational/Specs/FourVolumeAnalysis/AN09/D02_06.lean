import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_09
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.Semigroups.Stone
namespace FourVolumeAnalysis.AN09.DuhamelSpec
open SymmetricSpec
universe u v
variable {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def domainCondition (A₀ : Operator ℂ H₀ H₀) (A : Operator ℂ H H) (J C : H₀ →L[ℂ] H) :=
  ∀ x : A₀.domain, (J x, J (A₀ x) + C x) ∈ A.graph

def orbit (V : UnitaryGroup H₀) (U : UnitaryGroup H) (J : H₀ →L[ℂ] H)
    (x : H₀) (t : ℝ) := U.operators t (J (V.operators (-t) x))

def statement : Prop :=
  ∀ {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A₀ : Operator ℂ H₀ H₀) (A : Operator ℂ H H), selfAdjoint A₀ → selfAdjoint A →
    ∀ J C : H₀ →L[ℂ] H,
    (domainCondition A₀ A J C ↔ ∀ (x : A₀.domain) (y : A.domain),
      inner ℂ (A y) (J x) - inner ℂ (y : H) (J (A₀ x)) = inner ℂ (y : H) (C x)) ∧
    (domainCondition A₀ A J C → ∀ (V : UnitaryGroup H₀) (U : UnitaryGroup H),
      StoneSpec.formula A₀ V → StoneSpec.formula A U → ∀ x : H₀,
      (∀ s t : ℝ, orbit V U J x t - orbit V U J x s =
        Complex.I • ∫ r in s..t, orbit V U C x r) ∧
      (∀ s t : ℝ, ‖∫ r in s..t, orbit V U C x r‖ ≤ |t - s| * ‖C‖ * ‖x‖) ∧
      Continuous (fun t => Complex.I • orbit V U C x t) ∧
      ∀ t, HasDerivAt (orbit V U J x) (Complex.I • orbit V U C x t) t)

end FourVolumeAnalysis.AN09.DuhamelSpec
