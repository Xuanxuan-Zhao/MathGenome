import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRaw
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingInvariant
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDisintegration

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OrdinaryV89.CodingTransportSpec

open CodingModelSpec CodingRawSpec CodingInvariantSpec

noncomputable section

universe v w
variable {Ω : Type v} [mΩ : MeasurableSpace Ω]

/-- The trace of information modulo the null sets of the indicated measure. -/
@[instance_reducible] def aeClosure (μ : Measure Ω) (m : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' A := ∃ B, MeasurableSet[m] B ∧ A =ᵐ[μ] B
  measurableSet_empty := ⟨∅, @MeasurableSet.empty _ m, Filter.EventuallyEq.rfl⟩
  measurableSet_compl := fun A ⟨B, hB, h⟩ => ⟨Bᶜ, hB.compl, h.compl⟩
  measurableSet_iUnion := fun A hA => by
    choose B hB h using hA
    exact ⟨⋃ n, B n, @MeasurableSet.iUnion _ _ m _ _ hB,
      Filter.EventuallyEqSet.countable_iUnion h⟩

/-- Relative shift invariance on the zero phase. Events are represented in the ambient space. -/
def phaseInvariant (P : PrefixData Ω) (a : ℕ+) (A : Set Ω) : Prop :=
  NullMeasurableSet A (P.reference.restrict (P.phase a)) ∧
    (((P.S : Ω → Ω)^[a.val]) ⁻¹' A) =ᵐ[P.reference.restrict (P.phase a)] A

def shiftInformationStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω) (i : ℤ) (R : ℝ),
    P.invariant.comap ((P.S.toEquiv ^ i : Equiv.Perm Ω) : Ω → Ω) = P.invariant ∧
    (P.lowPrimeInformation R).comap ((P.S.toEquiv ^ i : Equiv.Perm Ω) : Ω → Ω) = P.lowPrimeInformation R

def phaseInvariantStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω) (a : ℕ+) (A : Set Ω),
    phaseInvariant P a A ↔ MeasurableSet[aeClosure (P.reference.restrict (P.phase a)) P.invariant] A

/-- The inverse direction is measured on the zero phase, even when the phase is
outside the retained prime information. -/
def dilationInformationStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixModel Ω) (a : ℕ+) (R : ℝ),
    let Q := P.toPrefixData
    let Ea := Q.reference.restrict (Q.phase a)
    let inv := inverse Q a (P.dilationInverse a)
    aeClosure Q.reference (Q.invariant.comap (P.D a)) = Q.invariant ∧
    aeClosure Q.reference ((Q.lowPrimeInformation R).comap (P.D a)) = Q.lowPrimeInformation R ∧
    aeClosure Ea (Q.invariant.comap inv) = aeClosure Ea Q.invariant ∧
    aeClosure Ea ((Q.lowPrimeInformation R).comap inv) = aeClosure Ea (Q.lowPrimeInformation R)

def smoothPhaseStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω) (a : ℕ+) (R : ℝ),
    (∀ p : Nat.Primes, p.val ∣ a.val → (p.val : ℝ) ≤ R) →
    MeasurableSet[P.lowPrimeInformation R] (P.phase a)

/-- The recentered and divided law in any phase, for each fixed prefix and step. -/
def phaseDescentStatement : Prop :=
  ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] (P : PrefixModel Ω) (a : ℕ+) (t : Cutoff)
    (j : ℕ) (_hj : j < a.val),
    let Q := P.toPrefixData
    letI : NeZero a.val := ⟨a.property.ne'⟩
    let recenter := (Q.S : Ω → Ω)^[j]
    let E := {x | stepPhase Q a.val x = (j : ZMod a.val)}
    MeasurePreserving recenter (cond (Q.M (scaleCutoff a t)) E)
        (cond (Q.M (scaleCutoff a t)) (Q.phase a)) ∧
    MeasurePreserving (inverse Q a (P.dilationInverse a) ∘ recenter)
        (cond (Q.M (scaleCutoff a t)) E) (Q.M t)

/-- After recentering within a specified phase and dividing, the retained
information is precisely the original information with that phase adjoined. -/
def phaseInformationStatement : Prop :=
  ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] (P : PrefixModel Ω) (a : ℕ+) (t : Cutoff)
    (j : ℕ) (_hj : j < a.val) (R : ℝ),
    let Q := P.toPrefixData
    letI : NeZero a.val := ⟨a.property.ne'⟩
    let phaseValue := stepPhase Q a.val
    let μ := cond (Q.M (scaleCutoff a t)) {x | phaseValue x = (j : ZMod a.val)}
    let descend := inverse Q a (P.dilationInverse a) ∘ (Q.S : Ω → Ω)^[j]
    let L := Q.lowPrimeInformation R
    @aeClosure Ω mΩ μ (L ⊔ MeasurableSpace.comap phaseValue inferInstance) =
      @aeClosure Ω mΩ μ (L.comap descend)

/-- The conditional law is a kernel on the original sample set, measurable in
the conditioning field. The tests use ambient restrictions to completed events. -/
def IsConditionalLaw {K : Type w} [MeasurableSpace K] (μ : Measure Ω)
    (m : MeasurableSpace Ω) (W : Ω → K) (κ : Ω → Measure K) : Prop :=
  (∀ x, IsProbabilityMeasure (κ x)) ∧
  ∀ B : Set K, MeasurableSet B →
    Measurable[m] (fun x => κ x B) ∧
      ∀ A : Set Ω, MeasurableSet[m] A →
        (∫⁻ x in A, κ x B ∂μ) = μ (A ∩ W ⁻¹' B)

/-- Finite observations are adjoined by taking the join with their joint map. -/
@[instance_reducible] def withObservation {J : Type w} [MeasurableSpace J] (m : MeasurableSpace Ω) (V : Ω → J) :
    MeasurableSpace Ω := m ⊔ MeasurableSpace.comap V inferInstance

/-- Transport through equivalent information, also after adjoining a joint
finite observation. The result is expressed in the completed source field. -/
def transportLawStatement : Prop :=
  ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] {K J : Type w}
    [mK : MeasurableSpace K] [mJ : MeasurableSpace J]
    (μ ν : Measure Ω) (m n : MeasurableSpace Ω) (f : Ω → Ω)
    (V : Ω → J) (W : Ω → K) (κ : Ω → Measure K),
    @MeasurePreserving Ω Ω mΩ mΩ f μ ν →
    n ≤ @aeClosure Ω mΩ ν mΩ →
    @aeClosure Ω mΩ μ m = @aeClosure Ω mΩ μ (n.comap f) →
    @IsConditionalLaw Ω mΩ K mK ν (withObservation n V) W κ →
    @NullMeasurable Ω J mΩ mJ V ν → @NullMeasurable Ω K mΩ mK W ν →
    @IsConditionalLaw Ω mΩ K mK μ (@aeClosure Ω mΩ μ (withObservation m (V ∘ f)))
      (W ∘ f) (κ ∘ f)

/-- A restriction to a prefix already readable from the background preserves
the same conditional law. -/
def cutoffLawStatement : Prop :=
  ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] {K : Type w} [mK : MeasurableSpace K]
    (P : PrefixData Ω) (s t : Cutoff) (m : MeasurableSpace Ω) (W : Ω → K)
    (κ : Ω → Measure K),
    s.val ≤ t.val → @PrefixData.invariant Ω mΩ P ≤ m →
    @IsConditionalLaw Ω mΩ K mK (@PrefixData.M Ω mΩ P t) m W κ →
    @IsConditionalLaw Ω mΩ K mK (@PrefixData.M Ω mΩ P s) m W κ

/-- Conditional squared prediction error read from the joint law of a real test
and the finite observation. The predictor takes the conditional mean in each atom. -/
def squaredRisk {K : Type w} [MeasurableSpace K] {J : Type w} [Fintype J]
    (V : K → J) (g : K → ℝ) (ν : Measure K) : ℝ :=
  ∑ j : J,
    let νj := ν.restrict (V ⁻¹' {j})
    let mean := (∫ x, g x ∂νj) / (νj univ).toReal
    ∫ x, (g x - mean) ^ 2 ∂νj

/-- On one conull set the transport respects all prescribed tests and all
finite-observation squared risks. The common kernel equality is stronger than
the individual test equalities. -/
def simultaneousTestsStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {ι K : Type w} [Countable ι] [MeasurableSpace K]
    {J : ι → Type w} [∀ i, Fintype (J i)] (μ : Measure Ω) (f : Ω → Ω)
    (κ κ' : Ω → Measure K) (g : ι → K → ℝ) (V : ∀ i, K → J i)
    (sign : ι → ℝ),
    κ' =ᵐ[μ] κ ∘ f → (∀ i, sign i = 1 ∨ sign i = -1) →
    ∀ᵐ x ∂μ, ∀ i,
      (∫ k, g i k ∂κ' x) = (∫ k, g i k ∂κ (f x)) ∧
      squaredRisk (V i) (fun k => sign i * g i k) (κ' x) =
        squaredRisk (V i) (g i) (κ (f x))

end
end OrdinaryV89.CodingTransportSpec
