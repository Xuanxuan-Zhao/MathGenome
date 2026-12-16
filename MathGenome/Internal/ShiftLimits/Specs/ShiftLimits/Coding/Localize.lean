import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingDecode
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingDensity

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace ShiftLimits.Coding.LocalizeSpec

open OrdinaryV89
open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingCellSpec CodingSeedSpec
open CodingScaleSpec CodingScoresSpec CodingRiskSpec
open CodingWeightSpec (DivisorLaw weight)

noncomputable section

universe v

def cellCutoff (H k : ℕ) : CodingModelSpec.Cutoff :=
  ⟨cellLeft H k, Real.exp_pos _⟩

def reportEntropy {Ω : Type v} [m : MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) (H k : ℕ) (C : ℝ) (w : Marks H C) (s : ℝ)
    (hac : P.M (cellCutoff H k) ≪ P.toPrefixData.reference) : ℝ :=
  let N := ⌈(H : ℝ) * cellLeft H k⌉₊
  @ApEntropyDefsSpec.conditionalEntropyReal _ Ω P.toPrefixData.completedSpace
    (CodingInvariantSpec.completedPrefix P.toPrefixData (cellCutoff H k) hac)
    (P.toPrefixData.lowPrimeInformation N) (CodingReportSpec.message O H N C w s)

/-- Section 17 in the temporary units of Section 10. -/
def LocalizeStatement : Prop :=
  ∃ c K : ℝ, 0 < c ∧ c < 1 ∧ 0 < K ∧
    let τ := c / 100
    ∀ D C : ℝ, 8 / τ < D → D + 20 < C →
    ∃ κ : ℝ, 0 < κ ∧
    ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
      {η : ℕ → ℝ} (seed : ∀ n, Seed O (η n)),
      Antitone η → Tendsto η atTop (𝓝 0) →
      (∀ b : ℕ, ∀ᶠ n in atTop, CodingWeightSpec.primesAbove (seed n).primes b) →
      ∃ (Q : ℕ → PrefixModel Ω) (O' : ∀ n, Observable (Q n))
        (H k : ℕ → ℕ) (π : ℕ → DivisorLaw)
        (w₁ : ∀ n, CodingWeightSpec.Cutoff (pool (H n) C ∪ auxiliaryPrimes (H n)))
        (w : ∀ n, Marks (H n) C) (ξ : ℕ → ℝ),
        let L := fun n => logHeight (H n)
        let ℓ := fun n => logLogHeight (H n)
        let m := fun n => walkLength (H n) C
        let s := fun n => τ * m n
        let t := fun n => cellCutoff (H n) (k n)
        let N := fun n => ⌈(H n : ℝ) * (t n).val⌉₊
        let μ := fun n => productLaw (H n) C
        let E := fun n => logCell (H n) (k n)
        let A := fun n => L n ^ 2 * Real.exp (L n ^ (7 / 12 : ℝ)) *
          ((m n).factorial : ℝ) * K ^ m n
        let M := fun n => (seed n).M₀ * Real.exp (2 * (m n : ℝ) * ℓ n)
        let U := fun n z => (seed n).rho z * weight (π n) (w₁ n) z
        let R := fun n => CodingDecodeSpec.dilatedMean (O' n) (H n) C (w n) (ξ n)
          (s n) (π n) (seed n).rho
        let err := fun n => CodingDecodeSpec.weightedError (O' n) (H n) (N n) C
          (w n) (ξ n) (s n) (t n) (U n)
        (∀ n, Rescales P (Q n) (seed n).T₀.val (seed n).T₀.property ∧ (O' n).V = O.V ∧
          (O' n).χ = O.χ ∧ ∀ i, letter (O' n) i = letter O i) ∧
        Tendsto H atTop atTop ∧ Tendsto N atTop atTop ∧
        Tendsto (fun n => Real.log (2 + (seed n).T₀.val * (seed n).M₀ *
          max 1 (seed n).F₀) / L n) atTop (𝓝 0) ∧
        Tendsto (fun n => CodingIterateSpec.meanPointRisk (O' n) (seed n).π₀ (seed n).wIn
          (H n) C D (m n) (s n)) atTop (𝓝 0) ∧
        Tendsto (fun n => cellRisk (O' n) (seed n).π₀ (seed n).wIn (H n) C D τ (k n)) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ z, (w₁ n).toFun z ∂ProfiniteInt.haar) atTop (𝓝 1) ∧
        Tendsto R atTop (𝓝 0) ∧ Tendsto err atTop (𝓝 0) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, A n ≤ Real.exp ((1 + ε) * (m n : ℝ) * ℓ n)) ∧
        (∀ n, (∀ p, w n p ∈ Set.Icc 0 1) ∧ ξ n ∈ Set.Ico 0 1) ∧
        ∀ᶠ n in atTop,
          0 < ℓ n ∧ 1 ≤ (t n).val ∧ L n ≤ Real.log (N n) ∧ Real.log (N n) ≤ 1.002 * L n ∧
          IsProbabilityMeasure (μ n) ∧ ENNReal.ofReal ((L n ^ 2)⁻¹) ≤ μ n (E n) ∧
          (∀ a : ℕ+, (π n).mass a = (cond (μ n) (E n) {a.val}).toReal) ∧
          (π n).usesPrimes (pool (H n) C ∪ auxiliaryPrimes (H n)) ∧
          (∀ p ∈ pool (H n) C ∪ auxiliaryPrimes (H n), max 1 (seed n).F₀ < (p.val : ℝ)) ∧
          (∀ p ∈ (seed n).primes ∪ (pool (H n) C ∪ auxiliaryPrimes (H n)),
            (p.val : ℝ) ≤ H n) ∧
          (∀ a ∈ (π n).mass.support,
            (t n).val ≤ (a.val : ℝ) ∧ (a.val : ℝ) ≤ (t n).val * Real.exp (1 / (2 * ℓ n)) ∧
            (a.val : ℝ) ≤ (N n : ℝ) ^ (1 / 4 : ℝ)) ∧
          (∀ a : ℕ+, (a.val : ℝ) * (π n).mass a ≤ A n) ∧
          ((w₁ n).toFun = CodingDensitySpec.cutoffFun (H n) C) ∧
          (∀ z, 0 ≤ weight (π n) (w₁ n) z ∧ weight (π n) (w₁ n) z ≤
            Real.exp (2 * (m n : ℝ) * ℓ n)) ∧
          1 ≤ M n ∧ M n ≤ (N n : ℝ) ^ (1 / 8 : ℝ) ∧
          (∀ z, 0 ≤ U n z ∧ U n z ≤ M n) ∧
          scoreTail (H n) C (w n) (s n) ≤ ENNReal.ofReal (Real.exp (-6 * (m n : ℝ) * ℓ n)) ∧
          (let msg := CodingReportSpec.message (O' n) (H n) (N n) C (w n) (s n)
           let B := CodingDecodeSpec.decoded (O' n) (H n) (N n) C (w n) (ξ n) (s n)
           Measurable[(Q n).toPrefixData.lowPrimeInformation (N n)]
             (CodingReportSpec.addresses (Q n) (H n) (N n) C (w n) (s n)) ∧
           Measurable[(Q n).toPrefixData.completedSpace] msg ∧
           (∀ hac : (Q n).M (t n) ≪ (Q n).toPrefixData.reference,
             let h := reportEntropy (O' n) (H n) (k n) C (w n) (s n) hac
             h ≤ (3 * (N n : ℝ) + 1) * Real.log (2 + ((Set.range O.V).ncard : ℝ)) *
               Real.exp (-6 * (m n : ℝ) * ℓ n) ∧
             M n * (1 + h) / (N n : ℝ) ≤ (N n : ℝ) ^ (-κ)) ∧
           (∀ y i, |B y i| ≤ 1) ∧
           Measurable[CodingDecodeSpec.decoderInformation (O' n) (H n) (N n) C (w n) (s n)] B ∧
           (∀ᵐ y ∂(Q n).M (t n), ∀ i : Fin (N n),
             B y i = CodingDecodeSpec.prediction (O' n) (H n) C (w n) (ξ n) (s n)
               (shift (Q n) (i.val : ℤ) y) ∧
             ∀ j ∈ revealedIndices (Q n) (H n) C (w n) (shift (Q n) (i.val : ℤ) y) (ξ n) (s n),
               ∃ slot ∈ CodingReportSpec.addresses (Q n) (H n) (N n) C (w n) (s n) y,
                 CodingReportSpec.address slot = (i.val : ℤ) + j ∧
                 ∃ r : CodingReportSpec.Slot (N n), (msg y r).map Subtype.val =
                   some (letter (O' n) j (shift (Q n) (i.val : ℤ) y))) ∧
           Measurable[(Q n).toPrefixData.lowPrimeInformation (H n)] (U n ∘ (Q n).z) ∧
           (err n = ∫ y, U n ((Q n).z y) * risk (O' n) (H n) C (w n) y (ξ n) (s n)
             ∂(Q n).M (t n)) ∧
           (err n = ∑ a ∈ (π n).mass.support, (π n).mass a *
             (∫ x, (w₁ n).toFun ((Q n).z x) * (seed n).rho ((Q n).z x) *
               risk (O' n) (H n) C (w n) ((Q n).D a x) (ξ n) (s n)
                 ∂(Q n).M (CodingDecodeSpec.divCutoff (t n) a))) ∧
           0 ≤ err n ∧ err n ≤ Real.exp (1 / (2 * ℓ n)) * R n)

end

end ShiftLimits.Coding.LocalizeSpec
