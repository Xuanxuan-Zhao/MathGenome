import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingLastWeight

open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Topology BigOperators

namespace OrdinaryV89.CodingThirdSpec

open CodingBackgroundSpec CodingCodeSpec CodingFamilySamplingSpec CodingModelSpec
open CodingObservableSpec CodingPropagationSpec CodingTableSpec CodingTestsSpec

noncomputable section

universe u
variable {Ω : Type u} [mΩ : MeasurableSpace Ω]

/-- The information after revealing the phase of the chosen test prime. -/
@[instance_reducible]
def revealedInformation {P : PrefixModel Ω} {κ : ℝ} {N : ℕ}
    (O : Observable P) (a : Table κ N) (hκ : 0 < κ) (v : Nat.Primes) :
    MeasurableSpace Ω :=
  information O a hκ ⊔ MeasurableSpace.comap
    (samplePhase P.toPrefixData ⟨v.val, v.property.pos⟩) inferInstance

/-- The joint law of samples (1,2,3), represented by (((1,2),3)).
The outer variable represents the information after revealing the prime
phase. Given that information the first and third coordinates are drawn
from the refined law, and the second coordinate from the original law. -/
def ThirdCoupling (μ : Measure Ω) (info : MeasurableSpace Ω)
    {k : ℕ} (α : Ω → Fin k) (ν : @Measure (Ω × Ω) (mΩ.prod mΩ))
    (ξ : @Measure ((Ω × Ω) × Ω) ((mΩ.prod mΩ).prod mΩ)) : Prop :=
  ∃ (m : MeasurableSpace Ω) (hm : m ≤ mΩ),
    (∀ S : Set Ω, MeasurableSet[info] S →
      ∃ T : Set Ω, MeasurableSet[m] T ∧ S =ᵐ[μ] T) ∧
    (∀ T : Set Ω, MeasurableSet[m] T →
      ∃ S : Set Ω, MeasurableSet[info] S ∧ T =ᵐ[μ] S) ∧
    ∃ b : @Kernel Ω Ω m mΩ, ∃ _ : IsMarkovKernel b,
      (μ.trim hm) ⊗ₘ b =
        @Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag μ ∧
      @Measure.snd Ω (Ω × Ω) m (mΩ.prod mΩ) ((μ.trim hm) ⊗ₘ (b ×ₖ b)) = ν ∧
      let m' := m ⊔ MeasurableSpace.comap α inferInstance
      ∃ hm' : m' ≤ mΩ,
        ∃ c : @Kernel Ω Ω m' mΩ, ∃ _ : IsMarkovKernel c,
          (μ.trim hm') ⊗ₘ c =
            @Measure.map Ω (Ω × Ω) mΩ (m'.prod mΩ) Function.diag μ ∧
          let b' := b.comap id (measurable_id'' (le_sup_left : m ≤ m'))
          @Measure.snd Ω ((Ω × Ω) × Ω) m' ((mΩ.prod mΩ).prod mΩ)
            ((μ.trim hm') ⊗ₘ ((c ×ₖ b') ×ₖ c)) = ξ

def thirdCouplingStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {κ : ℝ} (hκ : 0 < κ) {N : ℕ} (O : Observable P) (a : Table κ N)
    (T : Cutoff) (ν : Measure (Ω × Ω)), TableCoupling O a hκ T ν →
    ∀ v : Nat.Primes, ∃ ξ : Measure ((Ω × Ω) × Ω),
      ThirdCoupling (longMeasure (P := P) a T) (information O a hκ)
        (samplePhase P.toPrefixData ⟨v.val, v.property.pos⟩) ν ξ

/-- The uniform average of test-row gaps. All weights and rows use the
first coordinate of the supplied pair. -/
def testGap {P : PrefixModel Ω} {N : ℕ+} (L : Block P N) (O : Observable P)
    {κ : ℝ} (a : Table κ N.val) (B : ℕ) (A : TestFamily) (d : ℕ+)
    (ν : ↥(testPrimes B (scale a) A) → Measure (Ω × Ω))
    (W : ProfiniteInt → ℝ) : ℝ :=
  ∑ v : ↥(testPrimes B (scale a) A), ((testPrimes B (scale a) A).card : ℝ)⁻¹ *
    (∫ x, rowGap L O (rowScale a) (d * ⟨v.val.val, v.val.property.pos⟩) W x ∂ν v)

/-- Transfer the weighted final-row bound to test rows at the first
sample's phase. -/
def firstSecondStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E →
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {length : ℕ → ℕ+} (O : Observable P) (L : ∀ n, Block P (length n)),
    absoluteCode O L κ →
    ∀ ν : ∀ n, Table κ (length n).val → Measure (Ω × Ω),
    (∀ n a, TableCoupling O a hκ (L n).T (ν n a)) →
    ∀ (A : TestFamily) (d : ℕ+), d.val ∈ testDilates E A →
      Tendsto (fun n => tableAverage fun a : Table κ (length n).val =>
        testGap (L n) O a B A d (fun _ => ν n a)
          (CodingAveragedWeightsSpec.weight (D a (lastLevel hκ)))) atTop (𝓝 0)

/-- On the test row, the first and third draws have vanishing discrepancy,
both with and without the shared final-level weight. -/
def firstThirdStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E →
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {length : ℕ → ℕ+} (O : Observable P) (L : ∀ n, Block P (length n)),
    absoluteCode O L κ →
    ∀ ν : ∀ n, Table κ (length n).val → Measure (Ω × Ω),
    (∀ n a, TableCoupling O a hκ (L n).T (ν n a)) →
    ∀ (A : TestFamily) (d : ℕ+), d.val ∈ testDilates E A →
    ∀ ξ : ∀ n (a : Table κ (length n).val), ↥(testPrimes B (scale a) A) →
        Measure ((Ω × Ω) × Ω),
    (∀ n a v, ThirdCoupling (longMeasure (P := P) a (L n).T) (information O a hκ)
      (samplePhase P.toPrefixData ⟨v.val.val, v.val.property.pos⟩) (ν n a) (ξ n a v)) →
      let μ₁₃ := fun n a v => (ξ n a v).map
        (fun x : (Ω × Ω) × Ω => (x.1.1, x.2))
      (Tendsto (fun n => tableAverage fun a : Table κ (length n).val =>
        testGap (L n) O a B A d (μ₁₃ n a)
          (CodingAveragedWeightsSpec.weight (D a (lastLevel hκ)))) atTop (𝓝 0)) ∧
      (Tendsto (fun n => tableAverage fun a : Table κ (length n).val =>
        testGap (L n) O a B A d (μ₁₃ n a) (fun _ => 1)) atTop (𝓝 0))

end

end OrdinaryV89.CodingThirdSpec
