import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingVersions

open MeasureTheory

namespace OrdinaryV89.CodingMarkChangeSpec

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec

noncomputable section

/-- The uniform probability law on the upper half of the mark interval. -/
def upperMarkLaw : Measure ℝ :=
  (2 : ENNReal) • volume.restrict (Set.Icc (1 / 2) 1)

/-- Replace just the selected marginal in the independent product. -/
def upperMarksLaw (H : ℕ) (C₀ D₀ : ℝ) (p : pool H C₀) : Measure (Marks H C₀) :=
  Measure.pi (fun q => if q = p then upperMarkLaw else singleMarkLaw H D₀)

variable {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}

/-- Pointwise properties of the simultaneous versions of the finite risks. -/
def GoodPoint (O : Observable P) (H : ℕ) (y : Ω) : Prop :=
  (∀ A, finiteRisk O H 0 A y ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ A, 0 ∈ A → finiteRisk O H 0 A y = 0) ∧
  Antitone (fun A => finiteRisk O H 0 A y)

def GoodPoints : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) (H : ℕ),
    ∀ᵐ y ∂P.toPrefixData.reference, GoodPoint O H y

def ContinuousMarkChange : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) (H : ℕ) (C₀ : ℝ) (p : pool H C₀)
    (y : Ω) (_ : GoodPoint O H y) (ξ t : ℝ) (w : Marks H C₀),
    Continuous (fun x : ℝ => integratedRisk O H C₀ (Function.update w p x) y ξ t)

def MarkChange : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) (H : ℕ) (C₀ D₀ : ℝ) (p : pool H C₀)
    (y : Ω) (_ : GoodPoint O H y) (ξ t : ℝ),
    0 < H → 0 < P.u y → ξ ∈ Set.Ico 0 1 →
    markProbability H D₀ ∈ Set.Ioc 0 1 →
    let h := fun w => integratedRisk O H C₀ w y ξ t
    let D := fun w => markCost O H C₀ w p y ξ
    let μ := marksLaw H C₀ D₀
    let μ' := upperMarksLaw H C₀ D₀ p
    Integrable h μ ∧ Integrable h μ' ∧ Integrable D μ ∧
    0 ≤ (∫ w, h w ∂μ) - (∫ w, h w ∂μ') ∧
    (∫ w, h w ∂μ) - (∫ w, h w ∂μ') ≤
      (markProbability H D₀)⁻¹ * ∫ w, D w ∂μ

end
end OrdinaryV89.CodingMarkChangeSpec
