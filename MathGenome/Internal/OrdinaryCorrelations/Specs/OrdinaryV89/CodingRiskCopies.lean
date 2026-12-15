import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSeed
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRecenter
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApKernels
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApEntropy
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingBounds

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators ProbabilityTheory

namespace OrdinaryV89.CodingRiskCopiesSpec

open CodingModelSpec CodingObservableSpec CodingSeedSpec CodingDrawsSpec CodingRiskSpec
  CodingRecenterSpec ApDisintegration.Specs

noncomputable section

universe v
variable {Ω : Type v} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω}
  {O : Observable P} {η : ℝ}

/-- Seed data after rescaling time by the original seed cutoff. The divisor
law is inherited unchanged, so its support may contain integers greater than one. -/
structure WindowSeed (O : Observable P) (η : ℝ) where
  eta_pos : 0 < η
  π₀ : CodingWeightSpec.DivisorLaw
  primes : Finset Nat.Primes
  divisor_primes : π₀.usesPrimes primes
  F₀ : ℝ
  primes_le : ∀ p ∈ primes, (p.val : ℝ) ≤ F₀
  wIn : CodingWeightSpec.Cutoff primes
  M₀ : ℝ
  M₀_ge_one : 1 ≤ M₀
  weight_bounds : ∀ z, CodingWeightSpec.weight π₀ wIn z ∈ Set.Icc (0 : ℝ) M₀
  n : ℕ
  n_pos : 0 < n
  alphabetSize : ℕ
  message : Ω → Fin alphabetSize
  message_readable : P.toPrefixData.Readable P.toPrefixData.completedSpace message
  Y : Ω → Fin n → ℝ
  decoder_readable : P.toPrefixData.Readable
    (decoderInformation P.toPrefixData F₀ message) Y
  word_bound : ∀ x i, |Y x i| ≤ 1
  error_le : weightedError O unitCutoff (CodingWeightSpec.weight π₀ wIn) Y ≤ η

abbrev WindowSeed.rho (seed : WindowSeed O η) : ProfiniteInt → ℝ :=
  CodingWeightSpec.weight seed.π₀ seed.wIn

def WindowSeed.K₀ (seed : WindowSeed O η) : ℝ :=
  messageEntropy P.toPrefixData unitCutoff seed.F₀ seed.message

/-- A test of the pool valuations, including the infinite valuation at zero. -/
def residueTest (H : ℕ) (C : ℝ) (q : (pool H C → WithTop ℤ) → Set.Icc (0 : ℝ) 1)
    (z : ProfiniteInt) : ℝ :=
  q (fun p => CodingWeightSpec.valuation p.val z)

/-- The signed coefficient of the squared error at translate `i`. -/
def coefficient (seed : WindowSeed O η) (Q : ProfiniteInt → ℝ) (i : ℕ) (x : Ω) : ℝ :=
  let z := P.z x + (i : ProfiniteInt)
  seed.rho z * (Q z - ∫ z', Q z' ∂ProfiniteInt.haar)

/-- The revealed letter (or an unrevealed symbol) at one index in the
dilated window, retaining the offset as a random coordinate downstairs. -/
def reported (O : Observable P) (H : ℕ) (C : ℝ) (a : ℕ+) (w : Marks H C)
    (s : ℝ) (j : ℤ) (x : Ω × ℝ) : Unit ⊕ ℝ :=
  if j ∈ revealedIndices P H C w (P.D a x.1) x.2 s
  then Sum.inr (letter O j (P.D a x.1))
  else Sum.inl ()

@[instance_reducible] def copyInitial (P : PrefixModel Ω) (R : ℝ) : MeasurableSpace (Ω × ℝ) :=
  (P.toPrefixData.lowPrimeInformation R).prod inferInstance

@[instance_reducible] def copyRevelation (O : Observable P) (H : ℕ) (C : ℝ)
    (a : ℕ+) (w : Marks H C) (s : ℝ) : MeasurableSpace (Ω × ℝ) :=
  copyInitial P H ⊔ ⨆ j : ℤ, MeasurableSpace.comap (reported O H C a w s j) inferInstance

def gap (r s : ℝ) : ℝ := (r - s)^2 / 2

def integralRisk (seed : WindowSeed O η) (H : ℕ) (C : ℝ) (a : ℕ+) (w : Marks H C)
    (s : ℝ) (Q : ProfiniteInt → ℝ) : ℝ :=
  ∫ x : Ω × ℝ, coefficient seed Q 0 x.1 * risk O H C w (P.D a x.1) x.2 s
    ∂((P.M unitCutoff).prod offsetLaw)

/-- A concrete uniform error for the translation step, in the temporarily
normalized units of §2.3. -/
def RecenteringStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω} {O : Observable P}
    {η : ℝ} (seed : WindowSeed O η) (H : ℕ) (C : ℝ) (a : ℕ+) (w : Marks H C)
    (s : ℝ) (Q : ProfiniteInt → ℝ),
    0 < H → CodingVersionsSpec.PoolReadable H C →
    Measurable Q → (∀ z, Q z ∈ Set.Icc (0 : ℝ) 1) →
    |integralRisk seed H C a w s Q -
      (∑ i : Fin seed.n, ∫ x : Ω × ℝ, coefficient seed Q i.val x.1 *
        finiteRisk O H ((i.val : ℤ) * (a.val : ℤ))
          (revealedIndices P H C w (P.D a x.1) x.2 s) (P.D a x.1)
        ∂((P.M unitCutoff).prod offsetLaw)) / (seed.n : ℝ)| ≤
      seed.M₀ * (wrapBound H seed.n).toReal

/-- The two samples share the conditioning coordinates, and each, jointly with
the fixed offset, has the original prefix law. Conditional independence is
expressed as the conditional product kernel over the revealed information.
-/
def SamplingStatement : Prop :=
  ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω} {O : Observable P}
    (H : ℕ) (C : ℝ) (a : ℕ+) (w : Marks H C) (s : ℝ),
    CodingVersionsSpec.PoolReadable H C →
    let X := Ω × ℝ
    let mX := P.toPrefixData.completedSpace.prod (inferInstance : MeasurableSpace ℝ)
    let μ := @Measure.prod Ω ℝ P.toPrefixData.completedSpace _
      (completedPrefix P.toPrefixData unitCutoff) offsetLaw
    let F := copyRevelation O H C a w s
    ∃ (m : MeasurableSpace (X × Ω × Ω)) (ν : @Measure (X × Ω × Ω) m),
      IsProbabilityMeasure ν ∧
      let b : X × Ω × Ω → X := Prod.fst
      let x₁ : X × Ω × Ω → Ω := fun p => p.2.1
      let x₂ : X × Ω × Ω → Ω := fun p => p.2.2
      @MeasurePreserving _ _ m mX b ν μ ∧
      (∀ x' ∈ ({x₁, x₂} : Set (X × Ω × Ω → Ω)),
        @MeasurePreserving _ _ m mX (fun p => (x' p, (b p).2)) ν μ ∧
        ∀ A, MeasurableSet[P.toPrefixData.lowPrimeInformation (H : ℝ)] A →
          (x' ⁻¹' A) =ᵐ[ν] (Prod.fst ∘ b) ⁻¹' A) ∧
      (∃ κ : @Kernel X Ω F mΩ, ∃ _ : IsMarkovKernel κ,
        @Disintegrates X X Ω mX F mΩ μ id Prod.fst κ ∧
        @Disintegrates _ X (Ω × Ω) m F (mΩ.prod mΩ) ν b Prod.snd (κ ×ₖ κ))

/-- The two samples share the conditioning coordinates, and each, jointly with
the fixed offset, has the original prefix law. Conditional independence is
expressed as the conditional product kernel over the revealed information.
The seed has been written in the normalized model, where its prefix is one. -/
def CopiesStatement : Prop :=
  ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω} {O : Observable P}
    {η : ℝ} (seed : WindowSeed O η)
    (H : ℕ) (C : ℝ) (a : ℕ+) (w : Marks H C) (s : ℝ)
    (q : (pool H C → WithTop ℤ) → Set.Icc (0 : ℝ) 1),
    0 < H → seed.F₀ ≤ H → CodingVersionsSpec.PoolReadable H C →
    (∀ p : Nat.Primes, p.val ∣ a.val → (p.val : ℝ) ≤ H) →
    let X := Ω × ℝ
    let mX := P.toPrefixData.completedSpace.prod (inferInstance : MeasurableSpace ℝ)
    let μ := @Measure.prod Ω ℝ P.toPrefixData.completedSpace _
      (completedPrefix P.toPrefixData unitCutoff) offsetLaw
    let F := copyRevelation O H C a w s
    let Q := residueTest H C q
    ∃ (m : MeasurableSpace (X × Ω × Ω)) (ν : @Measure (X × Ω × Ω) m),
      IsProbabilityMeasure ν ∧
      let b : X × Ω × Ω → X := Prod.fst
      let x₁ : X × Ω × Ω → Ω := fun p => p.2.1
      let x₂ : X × Ω × Ω → Ω := fun p => p.2.2
      let G := (P.toPrefixData.lowPrimeInformation seed.F₀).comap (Prod.fst ∘ b)
      let B := fun p => (seed.message (x₁ p), seed.message (x₂ p))
      @MeasurePreserving _ _ m mX b ν μ ∧
      (∀ x' ∈ ({x₁, x₂} : Set (X × Ω × Ω → Ω)),
        @MeasurePreserving _ _ m mX (fun p => (x' p, (b p).2)) ν μ ∧
        ∀ A, MeasurableSet[P.toPrefixData.lowPrimeInformation (H : ℝ)] A →
          (x' ⁻¹' A) =ᵐ[ν] (Prod.fst ∘ b) ⁻¹' A) ∧
      (∃ κ : @Kernel X Ω F mΩ, ∃ _ : IsMarkovKernel κ,
        @Disintegrates X X Ω mX F mΩ μ id Prod.fst κ ∧
        @Disintegrates _ X (Ω × Ω) m F (mΩ.prod mΩ) ν b Prod.snd (κ ×ₖ κ)) ∧
      (∀ i : Fin seed.n,
        (∫ p, coefficient seed Q i.val (b p).1 *
          gap (word O seed.n (x₁ p) i) (word O seed.n (x₂ p) i) ∂ν) =
        ∫ x : Ω × ℝ, coefficient seed Q i.val x.1 *
          finiteRisk O H ((i.val : ℤ) * (a.val : ℤ))
            (revealedIndices P H C w (P.D a x.1) x.2 s) (P.D a x.1)
          ∂((P.M unitCutoff).prod offsetLaw)) ∧
      |(∑ i : Fin seed.n, ∫ p, coefficient seed Q i.val (b p).1 *
          gap (word O seed.n (x₁ p) i) (word O seed.n (x₂ p) i) ∂ν) / (seed.n : ℝ) -
       (∑ i : Fin seed.n, ∫ p, coefficient seed Q i.val (b p).1 *
          gap (seed.Y (x₁ p) i) (seed.Y (x₂ p) i) ∂ν) / (seed.n : ℝ)| ≤ 4 * Real.sqrt η ∧
      @ApEntropyDefsSpec.conditionalEntropyReal _ _ m ν G B ≤ 2 * seed.K₀ ∧
      (∀ i : Fin seed.n,
        ∃ f : X × Ω × Ω → ℝ, Measurable[G ⊔ MeasurableSpace.comap B inferInstance] f ∧
          (fun p => gap (seed.Y (x₁ p) i) (seed.Y (x₂ p) i)) =ᵐ[ν] f)

/-- The sampling, reconstruction-cost and entropy estimates for the decoded pair. -/
def DecodedCopiesStatement : Prop :=
  ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω} {O : Observable P}
    {η : ℝ} (seed : WindowSeed O η)
    (H : ℕ) (C : ℝ) (a : ℕ+) (w : Marks H C) (s : ℝ)
    (q : (pool H C → WithTop ℤ) → Set.Icc (0 : ℝ) 1),
    0 < H → seed.F₀ ≤ H → CodingVersionsSpec.PoolReadable H C →
    (∀ p : Nat.Primes, p.val ∣ a.val → (p.val : ℝ) ≤ H) →
    let X := Ω × ℝ
    let mX := P.toPrefixData.completedSpace.prod (inferInstance : MeasurableSpace ℝ)
    let μ := @Measure.prod Ω ℝ P.toPrefixData.completedSpace _
      (completedPrefix P.toPrefixData unitCutoff) offsetLaw
    let F := copyRevelation O H C a w s
    let Q := residueTest H C q
    ∃ (m : MeasurableSpace (X × Ω × Ω)) (ν : @Measure (X × Ω × Ω) m),
      IsProbabilityMeasure ν ∧
      let b : X × Ω × Ω → X := Prod.fst
      let x₁ : X × Ω × Ω → Ω := fun p => p.2.1
      let x₂ : X × Ω × Ω → Ω := fun p => p.2.2
      let G := (P.toPrefixData.lowPrimeInformation seed.F₀).comap (Prod.fst ∘ b)
      let B := fun p => (seed.message (x₁ p), seed.message (x₂ p))
      @MeasurePreserving _ _ m mX b ν μ ∧
      (∀ x' ∈ ({x₁, x₂} : Set (X × Ω × Ω → Ω)),
        @MeasurePreserving _ _ m mX (fun p => (x' p, (b p).2)) ν μ ∧
        ∀ A, MeasurableSet[P.toPrefixData.lowPrimeInformation (H : ℝ)] A →
          (x' ⁻¹' A) =ᵐ[ν] (Prod.fst ∘ b) ⁻¹' A) ∧
      (∃ κ : @Kernel X Ω F mΩ, ∃ _ : IsMarkovKernel κ,
        @Disintegrates X X Ω mX F mΩ μ id Prod.fst κ ∧
        @Disintegrates _ X (Ω × Ω) m F (mΩ.prod mΩ) ν b Prod.snd (κ ×ₖ κ)) ∧
      |(∑ i : Fin seed.n, ∫ p, coefficient seed Q i.val (b p).1 *
          gap (word O seed.n (x₁ p) i) (word O seed.n (x₂ p) i) ∂ν) / (seed.n : ℝ) -
       (∑ i : Fin seed.n, ∫ p, coefficient seed Q i.val (b p).1 *
          gap (seed.Y (x₁ p) i) (seed.Y (x₂ p) i) ∂ν) / (seed.n : ℝ)| ≤ 4 * Real.sqrt η ∧
      @ApEntropyDefsSpec.conditionalEntropyReal _ _ m ν G B ≤ 2 * seed.K₀ ∧
      (∀ i : Fin seed.n,
        ∃ f : X × Ω × Ω → ℝ, Measurable[G ⊔ MeasurableSpace.comap B inferInstance] f ∧
          (fun p => gap (seed.Y (x₁ p) i) (seed.Y (x₂ p) i)) =ᵐ[ν] f)

end
end OrdinaryV89.CodingRiskCopiesSpec
