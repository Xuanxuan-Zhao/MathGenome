import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingModel
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApResidueLaws
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

open Filter MeasureTheory Set ProbabilityTheory

namespace OrdinaryV89.CodingInvariantSpec

open CodingModelSpec ApResidueLawsSpec

noncomputable section

universe v w
variable {Ω : Type v} [mΩ : MeasurableSpace Ω]

/-- The phase of a step, as a residue; its canonical representative is its ZMod value. -/
def stepPhase (P : PrefixData Ω) (s : ℕ) [NeZero s] (x : Ω) : ZMod s :=
  -ProfiniteInt.residue s (P.z x)

def stepPhaseType := ∀ {Ω : Type v} [MeasurableSpace Ω],
  PrefixData Ω → ∀ s : ℕ, [NeZero s] → Ω → ZMod s

/-- Constant conditional law, expressed by the joint tests against every conditioning event.
This uses the ambient restriction, which also works for null-measurable events. -/
def ConstantConditionalLaw {K : Type w} [MeasurableSpace K]
    (μ : Measure Ω) (m : MeasurableSpace Ω) (W : Ω → K) (ν : Measure K) : Prop :=
  ∀ A : Set Ω, MeasurableSet[m] A → @Measure.map Ω K mΩ _ W (@Measure.restrict Ω mΩ μ A) = μ A • ν

def invariantTimeStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω), Measurable[P.invariant] P.u

def lowPrimeMonotoneStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω), Monotone P.lowPrimeInformation

/-- A prefix law on the common reference completion. -/
def completedPrefix (P : PrefixData Ω) (t : Cutoff) (h : P.M t ≪ P.reference) :
    @Measure Ω P.completedSpace :=
  (P.M t).completion.trim (fun _ ⟨B, hB, heq⟩ => ⟨B, hB, h.ae_le heq⟩)

def commonVersionsStatement : Prop :=
  ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] (P : PrefixData Ω)
    (m : MeasurableSpace Ω), (@PrefixData.invariant Ω mΩ P) ≤ m →
    m ≤ @PrefixData.completedSpace Ω mΩ P →
    ∀ {ι : Type w} [Countable ι] (f : ι → Ω → ℝ),
      (∀ i, @NullMeasurable Ω ℝ mΩ _ (f i) (@PrefixData.reference Ω mΩ P)) →
      (∀ i, ∃ C : ℝ, ∀ x, ‖f i x‖ ≤ C) →
      ∃ h : ∀ t, @PrefixData.M Ω mΩ P t ≪ @PrefixData.reference Ω mΩ P,
      ∃ g : ι → Ω → ℝ, (∀ i, Measurable[m] (g i)) ∧
        ∀ t : Cutoff, ∀ᵐ x ∂(@PrefixData.M Ω mΩ P t), ∀ i,
          g i x = (@condExp Ω ℝ m (@PrefixData.completedSpace Ω mΩ P) _ _
            (@completedPrefix Ω mΩ P t (h t)) (f i)) x

def invariantHaarStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω) (t : Cutoff),
    ConstantConditionalLaw (P.M t) P.invariant P.z ProfiniteInt.haar

def remainingCoordinatesStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω) (t : Cutoff) (R : ℝ),
    ConstantConditionalLaw (P.M t) (P.lowPrimeInformation R)
      (fun x (p : {p : Nat.Primes | R < (p.val : ℝ)}) => P.z x p.val)
      (retainedHaar {p : Nat.Primes | R < (p.val : ℝ)})

def coprimeCoordinatesStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω) (t : Cutoff)
    (R : ℝ) (s : ℕ) [NeZero s] (F : Finset Nat.Primes),
    (∀ p ∈ F, R < (p.val : ℝ) ∧ p.val.Coprime s) →
    ConstantConditionalLaw (P.M t)
      (P.lowPrimeInformation R ⊔ MeasurableSpace.comap (stepPhase P s) inferInstance)
      (fun x (p : (↑F : Set Nat.Primes)) => P.z x p.val)
      (retainedHaar (↑F : Set Nat.Primes))

def coprimePhasesStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω) (t : Cutoff)
    (R : ℝ) (s : ℕ) [NeZero s] (F : Finset Nat.Primes),
    (∀ p ∈ F, R < (p.val : ℝ) ∧ p.val.Coprime s) →
    ConstantConditionalLaw (P.M t)
      (P.lowPrimeInformation R ⊔ MeasurableSpace.comap (stepPhase P s) inferInstance)
      (fun x (p : (↑F : Set Nat.Primes)) =>
        haveI : NeZero p.val.val := ⟨p.val.property.ne_zero⟩
        stepPhase P p.val.val x)
      (Measure.pi fun p : (↑F : Set Nat.Primes) => uniformOn (univ : Set (ZMod p.val.val)))

end
end OrdinaryV89.CodingInvariantSpec
