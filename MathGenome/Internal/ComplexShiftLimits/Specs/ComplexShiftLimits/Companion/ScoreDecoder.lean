import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.LocalizedCode
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.WeightedCodeData

open Filter MeasureTheory OrdinaryV89 ProbabilityTheory
open scoped Topology

namespace ComplexShiftLimits.Companion.ScoreDecoderSpec

open CodingModelSpec CodingObservableSpec CodingScaleSpec CodingSeedSpec
  CodingDrawsSpec CodingCellSpec CodingReportSpec CodingDecodeSpec

noncomputable section

universe v

def cellCutoff (H k : ℕ) : CodingModelSpec.Cutoff :=
  ⟨cellLeft H k, Real.exp_pos _⟩

/-- All data selected for the report in temporary units, at one cell. -/
structure Cell {Ω : Type v} [MeasurableSpace Ω] where
  Q : PrefixModel Ω
  O : Observable Q
  H : ℕ
  k : ℕ
  C : ℝ
  s : ℝ
  w : Marks H C
  ξ : ℝ
  law : CodingWeightSpec.DivisorLaw
  cutoff : CodingWeightSpec.Cutoff (pool H C ∪ auxiliaryPrimes H)

variable {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω}
  {O : Observable P} {η : ℝ}

namespace Cell

def t (A : Cell (Ω := Ω)) : CodingModelSpec.Cutoff := cellCutoff A.H A.k

def N (A : Cell (Ω := Ω)) : ℕ := ⌈(A.H : ℝ) * A.t.val⌉₊

def report (A : Cell (Ω := Ω)) := message A.O A.H A.N A.C A.w A.s

def word (A : Cell (Ω := Ω)) := decoded A.O A.H A.N A.C A.w A.ξ A.s

def entropy (A : Cell (Ω := Ω)) (h : A.Q.M A.t ≪ A.Q.toPrefixData.reference) : ℝ :=
  @ApEntropyDefsSpec.conditionalEntropyReal _ Ω A.Q.toPrefixData.completedSpace
    (CodingInvariantSpec.completedPrefix A.Q.toPrefixData A.t h)
    (A.Q.toPrefixData.lowPrimeInformation A.N) A.report

def weight (A : Cell (Ω := Ω)) (seed : Seed O η) (z : ProfiniteInt) : ℝ :=
  seed.rho z * CodingWeightSpec.weight A.law A.cutoff z

def error (A : Cell (Ω := Ω)) (seed : Seed O η) : ℝ :=
  weightedError A.O A.H A.N A.C A.w A.ξ A.s A.t (A.weight seed)

def mass (A : Cell (Ω := Ω)) (seed : Seed O η) : ℝ :=
  ∫ z, (CodingBoundsSpec.productCutoff seed.wIn A.cutoff).toFun z ∂ProfiniteInt.haar

def primes (A : Cell (Ω := Ω)) (seed : Seed O η) : Finset Nat.Primes :=
  seed.primes ∪ (pool A.H A.C ∪ auxiliaryPrimes A.H)

/-- The entropy, readability, and exact reconstruction error of the specified
padded report, with the same report and decoder in the restored block. -/
def Decodes (A : Cell (Ω := Ω)) (seed : Seed O η) (κ τ : ℝ) : Prop :=
  ∃ (hN : 0 < A.N) (h : A.Q.M A.t ≪ A.Q.toPrefixData.reference),
    (∀ a : ℕ+, A.law.mass a = (cond (productLaw A.H A.C) (logCell A.H A.k) {a.val}).toReal) ∧
    A.ξ ∈ Set.Ico 0 1 ∧
    Measurable[A.Q.toPrefixData.lowPrimeInformation A.N]
      (addresses A.Q A.H A.N A.C A.w A.s) ∧
    Measurable[A.Q.toPrefixData.completedSpace] A.report ∧
    A.entropy h ≤ (3 * (A.N : ℝ) + 1) * Real.log (2 + ((Set.range O.V).ncard : ℝ)) *
      Real.exp (-6 * ((walkLength A.H A.C : ℝ) * logLogHeight A.H)) ∧
    Measurable[decoderInformation A.O A.H A.N A.C A.w A.s] A.word ∧
    (∀ᵐ y ∂A.Q.M A.t, ∀ i : Fin A.N,
      A.word y i = prediction A.O A.H A.C A.w A.ξ A.s (shift A.Q (i.val : ℤ) y) ∧
      ∀ j ∈ CodingRiskSpec.revealedIndices A.Q A.H A.C A.w (shift A.Q (i.val : ℤ) y) A.ξ A.s,
        ∃ k ∈ addresses A.Q A.H A.N A.C A.w A.s y, address k = (i.val : ℤ) + j ∧
          ∃ r : Slot A.N, (A.report y r).map Subtype.val =
            some (letter A.O j (shift A.Q (i.val : ℤ) y))) ∧
    (let ν := CodingInvariantSpec.completedPrefix A.Q.toPrefixData A.t h
     ∀ᵐ y ∂A.Q.M A.t, ∀ i : Fin A.N,
       A.word y i = ν[letter A.O 0 | CodingRiskSpec.revelationInformation A.O A.H A.C A.w A.ξ A.s]
         (shift A.Q (i.val : ℤ) y)) ∧
    Measurable[A.Q.toPrefixData.lowPrimeInformation A.H] (A.weight seed ∘ A.Q.z) ∧
    A.error seed = (∫ y, A.weight seed (A.Q.z y) *
      CodingRiskSpec.risk A.O A.H A.C A.w y A.ξ A.s ∂A.Q.M A.t) ∧
    A.error seed = (∑ a ∈ A.law.mass.support, A.law.mass a *
      (∫ x, A.cutoff.toFun (A.Q.z x) * seed.rho (A.Q.z x) *
        CodingRiskSpec.risk A.O A.H A.C A.w (A.Q.D a x) A.ξ A.s ∂A.Q.M (divCutoff A.t a))) ∧
    0 ≤ A.error seed ∧
    A.error seed ≤ Real.exp (1 / (2 * logLogHeight A.H)) *
      CodingJointSpec.fixedCellRisk A.O seed.π₀ seed.wIn A.H A.C τ A.k A.w A.ξ ∧
    ∃ B : CodingCodeSpec.Block P ⟨A.N, hN⟩,
      B.T = scaledCutoff seed.T₀.val seed.T₀.property A.t ∧
      A.Q.M A.t = P.M B.T ∧
      (∀ a, B.law.mass a = CodingBoundsSpec.productMass seed.π₀ A.law a) ∧
      B.primes = A.primes seed ∧
      B.M = seed.M₀ * Real.exp (2 * ((walkLength A.H A.C : ℝ) * logLogHeight A.H)) ∧
      (∀ z, B.w₀.toFun z = seed.wIn.toFun z * A.cutoff.toFun z) ∧
      (∀ z, CodingCodeSpec.blockWeight B z = A.weight seed z) ∧
      B.B = A.word ∧
      (∃ e : (Slot A.N → Option ↥(CodingVersionsSpec.alphabet A.O)) ≃ Fin B.alphabetSize,
        B.C = e ∘ A.report) ∧
      CodingCodeSpec.messageEntropy B = A.entropy h ∧
      CodingCodeSpec.cutoffMass B = A.mass seed ∧
      CodingCodeSpec.error B O 2 = A.error seed ∧
      CodingCodeSpec.entropySaving B κ

end Cell

/-- Along the localized diagonal, one padded report and its original-unit
block work simultaneously for the entire law of divisors. -/
def decoderStatement : Prop :=
  ∃ (c D C κ : ℝ), 0 < c ∧ c < 1 ∧ 8 / (c / 100) < D ∧ D + 20 < C ∧ 0 < κ ∧
    ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
      {η : ℕ → ℝ} (seed : ∀ n, Seed O (η n)),
      Antitone η → Tendsto η atTop (𝓝 0) →
      (∀ b : ℕ, ∀ᶠ n in atTop, CodingWeightSpec.primesAbove (seed n).primes b) →
      ∃ A : ℕ → Cell (Ω := Ω),
        (∀ n, Rescales P (A n).Q (seed n).T₀.val (seed n).T₀.property ∧
          (A n).O.V = O.V ∧ (A n).O.χ = O.χ ∧ (∀ j, letter (A n).O j = letter O j) ∧
          (A n).C = C ∧ (A n).s = (c / 100) * walkLength (A n).H C ∧
          (A n).cutoff.toFun = CodingDensitySpec.cutoffFun (A n).H C) ∧
        Tendsto (fun n => (A n).H) atTop atTop ∧
        Tendsto (fun n => (A n).N) atTop atTop ∧
        (∀ b : ℕ, ∀ᶠ n in atTop, CodingWeightSpec.primesAbove ((A n).primes (seed n)) b) ∧
        Tendsto (fun n => (A n).mass (seed n)) atTop (𝓝 1) ∧
        Tendsto (fun n => (A n).error (seed n)) atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, (A n).Decodes (seed n) κ (c / 100)

end

end ComplexShiftLimits.Companion.ScoreDecoderSpec
