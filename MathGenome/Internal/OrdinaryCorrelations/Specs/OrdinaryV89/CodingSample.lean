import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRowError
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingInvariant
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCoupling
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingTruncation

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators MeasureTheory ProbabilityTheory

namespace OrdinaryV89.CodingSampleSpec

open CodingModelSpec CodingCodeSpec CodingObservableSpec CodingDescentSpec
open CodingRowsSpec CodingInvariantSpec
open CodingCoupling.Specs (valuationLaw isHit)

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}

/-- The primes used for sampling lie above the row length threshold and are
coprime to the step. -/
def Eligible (N s : ℕ+) (F : Finset Nat.Primes) : Prop :=
  ∀ q ∈ F, (2 * N.val) ^ 3 < q.val ∧ q.val.Coprime s.val

def sampleMeasure (D : Block P N) (p : ℕ+) := (P.M (scaleCutoff p D.T)).completion

def offset (P : PrefixModel Ω) (s : ℕ+) {N : ℕ+} (i : Fin N.val) (x : Ω) : ℕ :=
  letI : NeZero s.val := ⟨s.property.ne'⟩
  (phase s.val (P.z x)).val + s.val * i.val

/-- Enumerate the row by its first (N) possible positions, assigning zero
weight to positions beyond the interval. -/
def envelope (D : Block P N) (p s : ℕ+) (i : Fin N.val) (x : Ω) : ℝ :=
  if offset P s i x < N.val * p.val then
    blockWeight D (P.z x + (offset P s i x : ProfiniteInt)) else 0

def hits (P : PrefixModel Ω) (s : ℕ+) (F : Finset Nat.Primes) (i : Fin N.val) (x : Ω) :
    F → Bool := fun q =>
  letI : NeZero q.val.val := ⟨q.val.property.ne_zero⟩
  @decide _ (Classical.propDecidable (ProfiniteInt.Divides q.val.val (P.z x + (offset P s i x : ProfiniteInt))))

/-- The law of the indicators at a single position conditional on the background. -/
def hitLaw (F : Finset Nat.Primes) : Measure (F → Bool) :=
  Measure.pi fun q : F => (valuationLaw q.val).map isHit

/-- A row weight is evaluated on the indicators at its own position. On the
unused positions a given weight can be extended by the constant one. -/
def WeightHypotheses (D : Block P N) (p s : ℕ+) (F : Finset Nat.Primes)
    (d : ℝ) (w : Fin N.val → Ω → (F → Bool) → ℝ) : Prop :=
  (∀ i b, Measurable[background P N s] (fun x => w i x b)) ∧
  ∀ᵐ x ∂sampleMeasure D p, ∀ i, (∀ b, 0 ≤ w i x b) ∧
    (∫ b, w i x b ∂hitLaw F) = 1 ∧ (∫ b, (w i x b)^2 ∂hitLaw F) ≤ d

def phaseStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}
    (D : Block P N) (p s : ℕ+) (F : Finset Nat.Primes), Eligible N s F →
    ConstantConditionalLaw (P.M (scaleCutoff p D.T)) (background P N s)
      (fun x (q : F) =>
        letI : NeZero q.val.val := ⟨q.val.property.ne_zero⟩
        stepPhase P.toPrefixData q.val.val x)
      (Measure.pi fun q : F => uniformOn (univ : Set (ZMod q.val.val)))

/-- The code may live on a coupling or a randomized extension of the sample.
The conditioning field is the pullback of the row background alone. -/
def samplingStatement : Prop :=
  ∀ {Ω X : Type*} [mΩ : MeasurableSpace Ω] [mX : MeasurableSpace X]
    {P : PrefixModel Ω} {N : ℕ+} (D : Block P N) (p s : ℕ+) (c : ℝ)
    (F : Finset Nat.Primes), Eligible N s F →
    p.val ≤ s.val → (s.val : ℝ) ≤ c * p.val →
    (∀ q ∈ D.primes, ¬q.val ∣ s.val) →
    ∀ (ν : Measure X) [IsProbabilityMeasure ν] (y : X → Ω),
    @MeasurePreserving X Ω mX (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (P.M (scaleCutoff p D.T)))))
      y ν (sampleMeasure D p) →
    ∀ (d : ℝ) (w : Fin N.val → Ω → (F → Bool) → ℝ), WeightHypotheses D p s F d w →
    ∀ {k : ℕ} (C : X → Fin k), Measurable C →
    ∀ (f : Fin N.val → Fin k → Ω → ℝ),
    (∀ i v, Measurable[background P N s] (f i v)) → (∀ i v x, |f i v x| ≤ 2) →
    ∀ (K' : ℝ),
    ApEntropyDefsSpec.conditionalEntropyReal ν ((background P N s).comap y) C ≤ K' →
    (∫ x, |((s.val : ℝ) / (N.val * p.val : ℝ)) *
      ∑ i : Fin N.val, envelope D p s i (y x) *
        (w i (y x) (hits P s F i (y x)) - 1) * f i (C x) (y x)| ∂ν) ≤
      32 * c * Real.sqrt (D.M * d * (K' + 1) / N.val)

/-- Two samples share the background when every event of that field agrees
under their two pullbacks, modulo null sets of their joint law. -/
def pairStatement : Prop :=
  ∀ {Ω X : Type*} [mΩ : MeasurableSpace Ω] [mX : MeasurableSpace X]
    {P : PrefixModel Ω} {N : ℕ+} (D : Block P N) (O : Observable P)
    (p s : ℕ+) (c : ℝ) (F : Finset Nat.Primes), Eligible N s F →
    p.val ≤ s.val → (s.val : ℝ) ≤ c * p.val →
    (∀ q ∈ D.primes, ¬q.val ∣ s.val) →
    ∀ (ν : Measure X) [IsProbabilityMeasure ν] (y₁ y₂ : X → Ω),
    @MeasurePreserving X Ω mX (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (P.M (scaleCutoff p D.T)))))
      y₁ ν (sampleMeasure D p) →
    @MeasurePreserving X Ω mX (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (P.M (scaleCutoff p D.T)))))
      y₂ ν (sampleMeasure D p) →
    (∀ A : Set Ω, MeasurableSet[background P N s] A →
      (y₁ ⁻¹' A) =ᵐ[ν] (y₂ ⁻¹' A)) →
    ∀ (d : ℝ) (w : Fin N.val → Ω → (F → Bool) → ℝ), WeightHypotheses D p s F d w →
    (∫ x, |((s.val : ℝ) / (N.val * p.val : ℝ)) *
      ∑ i : Fin N.val, if hi : offset P s i (y₁ x) < N.val * p.val then
        let j : Fin (N.val * p.val) := ⟨offset P s i (y₁ x), hi⟩
        envelope D p s i (y₁ x) * (w i (y₁ x) (hits P s F i (y₁ x)) - 1) *
          |rowWord D O p s (y₁ x) j - rowWord D O p s (y₂ x) j|
        else 0| ∂ν) ≤ 32 * c * Real.sqrt (D.M * d * (2 * c * messageEntropy D + 1) / N.val)

end
end OrdinaryV89.CodingSampleSpec
