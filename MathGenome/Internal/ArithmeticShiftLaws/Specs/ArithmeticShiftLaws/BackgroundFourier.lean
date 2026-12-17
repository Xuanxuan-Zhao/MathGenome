import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TaylorPaths
import Mathlib.Data.Finsupp.Basic
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CombinationPhase
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Polynomial

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace ArithmeticShiftLaws.BackgroundFourierSpec

noncomputable section

abbrev Test (I : Type*) := (I × ℤ) →₀ ℤ

def monomial {I : Type*} (a : Test I) (T : ℤ → I → Circle) : Circle :=
  ∏ p ∈ a.support, T p.2 p.1 ^ a p

def coefficients {I : Type*} (N : ℕ+) (t : I → ℝ) (a : Test I) (D : ℕ) :
    Fin (D + 1) → ℝ :=
  fun k => TaylorPathsSpec.frequencyCoefficient a.support a (N : ℕ) t k.val

def constantAngle {I : Type*} (N : ℕ+) (t : I → ℝ) (a : Test I) (D : ℕ) : Circle :=
  Circle.exp (coefficients N t a D 0 * Real.log (N : ℕ))

def residueInterval {I : Type*} (q : ℕ) [NeZero q] (r : ZMod q) (u v : ℝ) :
    Set (BackgroundSpec.Point I) :=
  {x | ResidueSpecs.residueValue q x.1 = r ∧ x.2.1 ∈ Ioc u v}

def restrictedMoment {I : Type*} (μ : BackgroundSpec.Law I) (a : Test I) (k : ℤ)
    (q : ℕ) [NeZero q] (r : ZMod q) (u v : ℝ) : ℂ :=
  ∫ x in residueInterval q r u v, ((monomial a x.2.2 ^ k : Circle) : ℂ)
    ∂(μ : Measure (BackgroundSpec.Point I))

def finiteValue (D : ℕ) (c : Circle) (b : Fin (D + 1) → ℝ) (u : ℝ) : Circle :=
  c * Circle.exp (ComplexShiftLimits.Specs.combinationPhaseValue D b u)

def FiniteFrequencyBound {I : Type*} (N : ℕ → ℕ+) (t : ℕ → I → ℝ)
    (a : Test I) (D : ℕ) : Prop :=
  ∃ C K : ℝ, 1 ≤ C ∧ C < D ∧ 0 ≤ K ∧
    ∀ᶠ j in atTop, ∀ p ∈ a.support, |t j p.1| ≤ K * (((N j : ℕ) : ℝ) ^ C)

def finiteRule {I : Type*} (μ : BackgroundSpec.Law I) (a : Test I)
    (D : ℕ) (c : Circle) (b : Fin (D + 1) → ℝ) : Prop :=
  (∀ᵐ x ∂(μ : Measure (BackgroundSpec.Point I)),
    monomial a x.2.2 = finiteValue D c b x.2.1) ∧
  ∀ (k : ℤ) (q : ℕ) [NeZero q] (r : ZMod q) (u v : ℝ),
    restrictedMoment μ a k q r u v =
      ((q : ℂ)⁻¹) *
        ∫ x in Ioc u v, ((finiteValue D c b x ^ k : Circle) : ℂ)
          ∂ResidueSpecs.positionMeasureValue

/-- Normalized angular Lebesgue measure gives the uniform circle law. -/
def uniformCircle : Measure Circle :=
  Measure.map Circle.exp ComplexShiftLimits.PolynomialSpec.uniformAngle

def divergentRule {I : Type*} (μ : BackgroundSpec.Law I) (a : Test I) : Prop :=
  (∀ (k : ℤ), k ≠ 0 → ∀ (q : ℕ) [NeZero q] (r : ZMod q) (u v : ℝ),
    restrictedMoment μ a k q r u v = 0) ∧
  Measure.map (fun x : BackgroundSpec.Point I => monomial a x.2.2)
    (μ : Measure (BackgroundSpec.Point I)) = uniformCircle

def jointlyExtractStatement : Prop :=
  ∀ {I : Type*} [Countable I] (N : ℕ → ℕ+) (t : ℕ → I → ℝ)
    (D : Test I → ℕ),
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ a : Test I,
      (∃ c, Tendsto (fun j => constantAngle (N (φ j)) (t (φ j)) a (D a)) atTop (𝓝 c)) ∧
      ((∃ b, Tendsto (fun j => coefficients (N (φ j)) (t (φ j)) a (D a)) atTop (𝓝 b)) ∨
        (Tendsto (fun j => ‖coefficients (N (φ j)) (t (φ j)) a (D a)‖) atTop atTop ∧
          ∃ d : Fin (D a + 1) → ℝ, ‖d‖ = 1 ∧ Tendsto
            (fun j => ‖coefficients (N (φ j)) (t (φ j)) a (D a)‖⁻¹ •
              coefficients (N (φ j)) (t (φ j)) a (D a)) atTop (𝓝 d)))

def finiteLimitStatement : Prop :=
  ∀ {I : Type*} [Countable I] (N : ℕ → ℕ+) (t : ℕ → I → ℝ)
    (μ : BackgroundSpec.Law I) (a : Test I) (D : ℕ) (c : Circle) (b : Fin (D + 1) → ℝ),
    ShiftLawSpec.IsPrefixLimitAlong N (fun j => BackgroundSpec.backgroundEmpiricalLaw (N j) (t j)) μ →
    FiniteFrequencyBound N t a D →
    Tendsto (fun j => constantAngle (N j) (t j) a D) atTop (𝓝 c) →
    Tendsto (fun j => coefficients (N j) (t j) a D) atTop (𝓝 b) →
    finiteRule μ a D c b

def divergentLimitStatement : Prop :=
  ∀ {I : Type*} [Countable I] (N : ℕ → ℕ+) (t : ℕ → I → ℝ)
    (μ : BackgroundSpec.Law I) (a : Test I) (D : ℕ),
    ShiftLawSpec.IsPrefixLimitAlong N (fun j => BackgroundSpec.backgroundEmpiricalLaw (N j) (t j)) μ →
    FiniteFrequencyBound N t a D →
    Tendsto (fun j => ‖coefficients (N j) (t j) a D‖) atTop atTop →
    divergentRule μ a

/-- The rules apply to every finite test on one further subsequence of the given background. -/
def extractRulesStatement : Prop :=
  ∀ {I : Type*} [Countable I] (N : ℕ → ℕ+) (t : ℕ → I → ℝ) (μ : BackgroundSpec.Law I),
    BackgroundSpec.IsBackgroundLimitAlong N t μ →
    ∃ (D : Test I → ℕ) (φ : ℕ → ℕ), StrictMono φ ∧
      BackgroundSpec.IsBackgroundLimitAlong (N ∘ φ) (t ∘ φ) μ ∧
      ∀ a : Test I,
        FiniteFrequencyBound (N ∘ φ) (t ∘ φ) a (D a) ∧
        ∃ c, Tendsto (fun j => constantAngle (N (φ j)) (t (φ j)) a (D a)) atTop (𝓝 c) ∧
          let bseq := fun j => coefficients (N (φ j)) (t (φ j)) a (D a)
          ((∃ b, Tendsto bseq atTop (𝓝 b) ∧ finiteRule μ a (D a) c b) ∨
            (Tendsto (fun j => ‖bseq j‖) atTop atTop ∧
              (∃ d, ‖d‖ = 1 ∧ Tendsto (fun j => ‖bseq j‖⁻¹ • bseq j) atTop (𝓝 d)) ∧
              divergentRule μ a))

def determinesLawStatement : Prop :=
  ∀ {I : Type*} [Countable I] (μ ν : BackgroundSpec.Law I),
    (∀ (a : Test I) (q : ℕ) [NeZero q] (r : ZMod q) (u v : ℝ),
      restrictedMoment μ a 1 q r u v = restrictedMoment ν a 1 q r u v) → μ = ν

def independentResiduesStatement : Prop :=
  ∀ {I : Type*} [Countable I] (μ : BackgroundSpec.Law I),
    BackgroundSpec.IsAllowedBackground μ →
    (μ : Measure (BackgroundSpec.Point I)) =
      ResidueSpecs.haarValue.prod (Measure.map Prod.snd (μ : Measure (BackgroundSpec.Point I))) ∧
    Measure.map (fun x : BackgroundSpec.Point I => x.2.1)
      (μ : Measure (BackgroundSpec.Point I)) = ResidueSpecs.positionMeasureValue

end
end ArithmeticShiftLaws.BackgroundFourierSpec
