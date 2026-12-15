import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingMessage
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingHoeffding
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRowLaws

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace OrdinaryV89.CodingPhaseSingleSpec

open CodingModelSpec CodingObservableSpec CodingTableSpec CodingTestsSpec
open CodingBackgroundSpec CodingInvariantSpec

noncomputable section

/-- The summand for a fixed base phase and test-prime phase. The two congruences
specify the (dv)-row when (d) and (v) are coprime. -/
def phaseDifference {L d v : ℕ} (β : Fin d) (α : Fin v) (f : Fin L → ℝ) : ℝ :=
  (1 / (L : ℝ)) * ∑ i : Fin L,
    (if i.val % d = β.val then (d : ℝ) else 0) *
      ((if i.val % v = α.val then (v : ℝ) else 0) - 1) * f i

def phaseDifferenceType := type_of% @phaseDifference

def uniformMeanStatement : Prop :=
  ∀ (L d v : ℕ) (β : Fin d) (f : Fin L → ℝ),
    (∫ α : Fin v, phaseDifference β α f ∂uniformOn Set.univ) = 0

abbrev Values (F : Finset Nat.Primes) := (v : ↥F) → Fin v.val.val

def phases {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω) (F : Finset Nat.Primes)
    (y : Ω) : Values F :=
  fun v => samplePhase P ⟨v.val.val, v.val.property.pos⟩ y

def phaseLaw (F : Finset Nat.Primes) : Measure (Values F) :=
  Measure.pi fun v => uniformOn (Set.univ : Set (Fin v.val.val))

/-- Any subset of the other test primes may be revealed. -/
@[instance_reducible]
def background {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω)
    {κ : ℝ} {N : ℕ} (a : Table κ N) (G : Finset Nat.Primes) : MeasurableSpace Ω :=
  initialInformation P a ⊔ MeasurableSpace.comap (phases P G) inferInstance

def revealedLawStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ B : ℕ, validBase B →
    ∀ᶠ N : ℕ in atTop, ∀ (a : Table κ N) (A : TestFamily)
      (G : Finset Nat.Primes), G ⊆ CodingMessageSpec.testPrimesAt B a →
      Disjoint G (testPrimes B (scale a) A) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω) (T : Cutoff),
        ConstantConditionalLaw (P.M (longCutoff a T)) (background P a G)
          (phases P (testPrimes B (scale a) A)) (phaseLaw (testPrimes B (scale a) A))

/-- The bound under the product law of the test phases, at any fixed
background and hypothetical message. -/
def fixedTailStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E → ∀ H : ℝ, 0 < H →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
        ∀ (a : Table κ N) (A : TestFamily) (d : ℕ), d ∈ insert 1 E →
        ∀ (β : Fin d)
          (f : ↥(testPrimes B (scale a) A) → Fin (N * scale a) → ℝ),
          (∀ v i, |f v i| ≤ H * (N : ℝ) ^ (3 / 8 : ℝ)) →
          let F := testPrimes B (scale a) A
          (phaseLaw F).real {α |
            (N : ℝ) ^ (-1 / 8 : ℝ) <
              |(∑ v : ↥F, phaseDifference β (α v) (f v)) / (F.card : ℝ)|} ≤
            2 * Real.exp (-c * (scale a : ℝ) / ((N : ℝ) * Real.log (scale a : ℝ)))

/-- The actual discrepancy with the source's row and interval normalizations. -/
def discrepancy {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω)
    (F : Finset Nat.Primes) (L d : ℕ) [NeZero L] [NeZero d]
    (f : ↥F → Ω → Fin L → ℝ) (y : Ω) : ℝ :=
  (∑ v : ↥F,
    haveI : NeZero (d * v.val.val) := ⟨Nat.mul_ne_zero (NeZero.ne d) v.val.property.ne_zero⟩
    CodingRowsSpec.rowAverage ℝ L (d * v.val.val) (P.z y) (f v y) -
      CodingRowsSpec.intervalAverage ℝ L
        (fun i => CodingRowsSpec.divisibilityWeight ℝ d (P.z y) i.val * f v y i)) / (F.card : ℝ)

def discrepancyType := type_of% @discrepancy

/-- Uniformity includes the test family, the allowed fixed dilate, the table,
the extra revealed phases, and every bounded array of the indicated information. -/
def singlePhaseStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E → ∀ H : ℝ, 0 < H →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        ∀ (hN : 0 < N) (a : Table κ N) (T : Cutoff) (A : TestFamily)
          (G : Finset Nat.Primes), G ⊆ CodingMessageSpec.testPrimesAt B a →
          Disjoint G (testPrimes B (scale a) A) →
          ∀ (d : ℕ) (hd : 0 < d), d ∈ insert 1 E →
          let F := testPrimes B (scale a) A
          letI : NeZero (N * scale a) := ⟨Nat.mul_ne_zero hN.ne' (by unfold scale; positivity)⟩
          letI : NeZero d := ⟨hd.ne'⟩
          ∀ f : ↥F → Ω → Fin (N * scale a) → ℝ,
            (∀ v i, Measurable[background M.toPrefixData a G ⊔
              MeasurableSpace.comap (message V a hκ) inferInstance] (fun y => f v y i)) →
            (∀ v y i, |f v y i| ≤ H * (N : ℝ) ^ (3 / 8 : ℝ)) →
            (∫ y, |discrepancy M.toPrefixData F (N * scale a) d f y|
              ∂M.M (longCutoff a T)) ≤ ε

end

end OrdinaryV89.CodingPhaseSingleSpec
