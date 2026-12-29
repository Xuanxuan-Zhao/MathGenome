import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.SignedIntegral

open Set MeasureTheory

namespace Specs.FourVolumes.AN01

def atomFiniteSumType : Prop :=
  ∀ (μ : SignedMeasure ℝ) (E : Set ℝ) (A : Finset ℝ), (↑A : Set ℝ) ⊆ E →
    ∑ x ∈ A, |μ {x}| ≤ μ.totalVariation.real E

def atomRegularityType : Prop :=
  ∀ (μ ν : SignedMeasure ℝ) (a b : ℝ), μ.totalVariation (Ioc a b)ᶜ = 0 →
    (Function.support (fun x : ℝ => μ {x})).Countable ∧
    Measurable (fun x : ℝ => μ {x}) ∧
    (∀ x : ℝ, |μ {x}| ≤ μ.totalVariation.real (Ioc a b)) ∧
    Integrable (fun x : ℝ => μ {x}) ν.totalVariation

def atomDiagonalType : Prop :=
  ∀ (μ ν : SignedMeasure ℝ) (a b : ℝ),
    Summable (fun x : Ioc a b => |μ {x.val} * ν {x.val}|) ∧
    (∑' x : Ioc a b, |μ {x.val} * ν {x.val}|) ≤
      μ.totalVariation.real (Ioc a b) * ν.totalVariation.real (Ioc a b) ∧
    HasSum (fun x : Ioc a b => μ {x.val} * ν {x.val})
      (∫ᵛ t in Ioc a b, μ {t} ∂•ν)

def atomIntegralType : Prop :=
  ∀ (μ ν : SignedMeasure ℝ) (a b : ℝ), μ.totalVariation (Ioc a b)ᶜ = 0 →
    (∫ᵛ t, μ {t} ∂•ν) = ∑' x : Ioc a b, μ {x.val} * ν {x.val}

end Specs.FourVolumes.AN01
