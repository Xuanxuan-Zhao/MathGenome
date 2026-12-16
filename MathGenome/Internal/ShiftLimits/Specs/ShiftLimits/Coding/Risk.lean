import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingDilate
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingMarkChange

open Filter MeasureTheory
open scoped BigOperators

namespace ShiftLimits.Coding.RiskSpec

universe u

open OrdinaryV89
open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec
open CodingVersionsSpec CodingMarkChangeSpec

/-- The risk computed directly from the selected finite table is jointly
measurable and agrees with the conditional risk simultaneously for all selections. -/
def SelectedTableRisk : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) (H : ℕ) (C₀ : ℝ), PoolReadable H C₀ →
    (∀ j : ℤ,
      Measurable[(initial P H).prod (inferInstance : MeasurableSpace (Marks H C₀ × ℝ × ℝ))]
        (fun x : Ω × Marks H C₀ × ℝ × ℝ => tableRisk O H j
          (revealedIndices P H C₀ x.2.1 x.1 x.2.2.1 x.2.2.2) x.1)) ∧
    ∀ᵐ y ∂P.toPrefixData.reference, ∀ (j : ℤ) (w : Marks H C₀) (ξ s : ℝ),
      let A := revealedIndices P H C₀ w y ξ s
      tableRisk O H j A y = finiteRisk O H j A y

/-- Joint measurability includes the cutoff of the integrated risk as a variable. -/
def IntegratedMeasurability : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) (H : ℕ) (C₀ : ℝ), PoolReadable H C₀ →
    Measurable[(initial P H).prod (inferInstance : MeasurableSpace (Marks H C₀ × ℝ × ℝ))]
      (fun x : Ω × Marks H C₀ × ℝ × ℝ =>
        integratedRisk O H C₀ x.2.1 x.1 x.2.2.1 x.2.2.2)

/-- The independent product experiment has total mass one at every prefix,
and the prefix law is dominated by the common reference law. -/
def WindowSampling : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : PrefixModel Ω) (k : Cutoff)
    (H : ℕ) (C₀ D₀ : ℝ), markProbability H D₀ ∈ Set.Icc 0 1 →
    IsProbabilityMeasure (windowSampleLaw P k H C₀ D₀) ∧ P.M k ≪ P.toPrefixData.reference

/-- The mark probability in §11 lies in the range required for the
one-coordinate replacement whenever the height satisfies `1 ≤ log H`. -/
def MarkProbabilityRange : Prop :=
  ∀ (H : ℕ) (D₀ : ℝ), 1 ≤ logHeight H → 1 < D₀ →
    markProbability H D₀ ∈ Set.Ioc 0 1

/-- Versions of the predictors and their risks use the same tables at every prefix.
The window convention and the independent uniform offset are those of (window). -/
def WindowVersions : Prop :=
  windowMemStatement.{u} ∧ IsProbabilityMeasure offsetLaw ∧
  (∀ᵐ ξ ∂offsetLaw, ξ ∈ Set.Ico (0 : ℝ) 1) ∧
  WindowSampling.{u} ∧ TableVersions.{u} ∧ JointMeasurability.{u} ∧ SelectedVersions.{u} ∧
  SelectedTableRisk.{u} ∧ IntegratedMeasurability.{u}

/-- All pointwise comparisons and group identities hold simultaneously, using
the reference law that dominates every prefix law. -/
def WindowProperties : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) (H : ℕ), 0 < H →
    ∀ᵐ y ∂P.toPrefixData.reference,
      0 < P.u y ∧ GoodPoint O H y ∧
      ∀ (C₀ : ℝ) (ξ : ℝ) (_ : ξ ∈ Set.Ico (0 : ℝ) 1) (w : Marks H C₀)
        (_ : ∀ p, w p ∈ Set.Icc 0 1),
        (∀ s, risk O H C₀ w y ξ s ∈ Set.Icc 0 1) ∧
        Monotone (risk O H C₀ w y ξ) ∧
        (∀ s ≤ 0, risk O H C₀ w y ξ s = 0) ∧
        (∀ w' : Marks H C₀, w ≤ w' →
          (∀ s, risk O H C₀ w' y ξ s ≤ risk O H C₀ w y ξ s) ∧
          (∀ t, integratedRisk O H C₀ w' y ξ t ≤ integratedRisk O H C₀ w y ξ t)) ∧
        (∀ s, 0 ≤ riskDrop O H C₀ w 0 y ξ s ∧
          riskDrop O H C₀ w 0 y ξ s = incrementEnergy O H 0
            ((window P H y ξ).filter fun i => s < positionScore P H C₀ w y i)
            (revealedIndices P H C₀ w y ξ s) y) ∧
        (∑ s ∈ scoreLevels P H C₀ w y ξ, riskDrop O H C₀ w 0 y ξ s) ≤ 1 ∧
        (∀ t, integratedRisk O H C₀ w y ξ t =
          ∑ s ∈ scoreLevels P H C₀ w y ξ, riskDrop O H C₀ w 0 y ξ s * max (t - s) 0) ∧
        (PoolReadable H C₀ → ∀ p : pool H C₀,
          let a : ℕ+ := ⟨p.val.val, p.val.property.pos⟩
          (∀ s, risk O H C₀ w (P.D a y) ξ s ≤ risk O H C₀ w y ξ (s - w p)) ∧
          ∀ t, integratedRisk O H C₀ w (P.D a y) ξ t ≤
            integratedRisk O H C₀ w y ξ (t - w p))

/-- Continuity through crossings and the cost of prescribing one positive mark.
The conull set in the sample is independent of marks, offsets, levels and primes. -/
def PrescribedMark : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) (H : ℕ), 0 < H →
    ∀ᵐ y ∂P.toPrefixData.reference,
      ∀ (C₀ D₀ : ℝ) (p : pool H C₀) (ξ : ℝ) (_ : ξ ∈ Set.Ico (0 : ℝ) 1) (t : ℝ),
        (∀ w : Marks H C₀,
          Continuous (fun x : ℝ => integratedRisk O H C₀ (Function.update w p x) y ξ t)) ∧
        (markProbability H D₀ ∈ Set.Ioc 0 1 →
          let h := fun w => integratedRisk O H C₀ w y ξ t
          let d := fun w => markCost O H C₀ w p y ξ
          let μ := marksLaw H C₀ D₀
          let μ' := upperMarksLaw H C₀ D₀ p
          Integrable h μ ∧ Integrable h μ' ∧ Integrable d μ ∧
          0 ≤ (∫ w, h w ∂μ) - (∫ w, h w ∂μ') ∧
          (∫ w, h w ∂μ) - (∫ w, h w ∂μ') ≤
            (markProbability H D₀)⁻¹ * ∫ w, d w ∂μ)

def CodingRisk : Prop :=
  WindowVersions.{u} ∧ WindowProperties.{u} ∧ MarkProbabilityRange ∧
    TiedGroups.{u} ∧ PrescribedMark.{u}

end ShiftLimits.Coding.RiskSpec
