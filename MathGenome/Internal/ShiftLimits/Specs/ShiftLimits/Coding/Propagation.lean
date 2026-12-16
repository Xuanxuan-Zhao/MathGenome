import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingPropagation

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ShiftLimits.Coding.PropagationSpec

open OrdinaryV89
open CodingBackgroundSpec CodingCodeSpec CodingModelSpec CodingObservableSpec
open CodingPropagationSpec CodingTableSpec CodingTestsSpec
open CodingFamilySamplingSpec (rowScale)
open CodingAveragedWeightsSpec (weight)

noncomputable section

universe u

/-- At each fixed table, take the conditional product law over the prior,
the internal phases and the padded report of first-level letters. -/
def couplingStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) {κ : ℝ} (hκ : 0 < κ) {N : ℕ}
    (a : Table κ N) (T : Cutoff),
    ∃ ν : Measure (Ω × Ω), TableCoupling O a hκ T ν

/-- Both draws have law (M_{PT}) and agree on the information used for
conditioning, including the message and the values of the coding weight. -/
def sharingStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (L : Block P N) (O : Observable P) {κ : ℝ} (hκ : 0 < κ)
    (a : Table κ N.val) (ν : Measure (Ω × Ω)), TableCoupling O a hκ L.T ν →
    MeasurePreserving Prod.fst ν (longMeasure (P := P) a L.T) ∧
    MeasurePreserving Prod.snd ν (longMeasure (P := P) a L.T) ∧
    (∀ S : Set Ω, MeasurableSet[information O a hκ] S →
      (Prod.fst ⁻¹' S) =ᵐ[ν] (Prod.snd ⁻¹' S)) ∧
    ∀ᵐ x ∂ν,
      (∀ q ∈ internalPrimes a,
        samplePhase P.toPrefixData ⟨q.val, q.property.pos⟩ x.1 =
        samplePhase P.toPrefixData ⟨q.val, q.property.pos⟩ x.2) ∧
      (∀ i : Fin (N.val * scale a),
        blockWeight L (P.z x.1 + (i.val : ProfiniteInt)) =
        blockWeight L (P.z x.2 + (i.val : ProfiniteInt))) ∧
      message O a hκ x.1 = message O a hκ x.2

/-- For all sufficiently large lengths the draws share the phase of every
step at every level. -/
def levelPhasesStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B → ∀ᶠ n : ℕ in atTop,
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    (N : ℕ+) (_ : N.val = n) (L : Block P N) (O : Observable P)
    (a : Table κ N.val) (ν : Measure (Ω × Ω)), TableCoupling O a hκ L.T ν →
    ∀ᵐ x ∂ν, ∀ (j : Fin (height κ)) (s : LevelDraw a j),
      samplePhase P.toPrefixData (stepPNat s) x.1 =
        samplePhase P.toPrefixData (stepPNat s) x.2

/-- The first-level mean discrepancy is zero. -/
def firstStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B → ∀ᶠ n : ℕ in atTop,
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    (N : ℕ+) (_ : N.val = n) (L : Block P N) (O : Observable P)
    (a : Table κ N.val) (ν : Measure (Ω × Ω)), TableCoupling O a hκ L.T ν →
    levelGap L O a ν (firstLevel hκ) (fun _ => 1) = 0

/-- The two averages of intersections of consecutive levels coincide at
each sufficiently large table length. -/
def intersectionStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B → ∀ᶠ n : ℕ in atTop,
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    (N : ℕ+) (_ : N.val = n) (L : Block P N) (O : Observable P)
    (a : Table κ N.val) (ν : Measure (Ω × Ω)), TableCoupling O a hκ L.T ν →
    ∀ (i j : Fin (height κ)), i.val + 1 = j.val →
    levelGap L O a ν i (weight (D a j)) =
      levelGap L O a ν j (fun z => weight (D a i) z * weight (A a j) z)

/-- The mean over tables of the absolute difference of consecutive
unweighted level gaps tends to zero. -/
def consecutiveStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E →
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {length : ℕ → ℕ+} (O : Observable P) (L : ∀ n, Block P (length n)),
    absoluteCode O L κ →
    ∀ ν : ∀ n, Table κ (length n).val → Measure (Ω × Ω),
    (∀ n a, TableCoupling O a hκ (L n).T (ν n a)) →
    ∀ (i j : Fin (height κ)), i.val + 1 = j.val →
      Tendsto (fun n => tableAverage fun a : Table κ (length n).val =>
        |levelGap (L n) O a (ν n a) j (fun _ => 1) -
          levelGap (L n) O a (ν n a) i (fun _ => 1)|) atTop (𝓝 0)

/-- The table mean of the last-level gap, with the coding weight alone,
tends to zero. -/
def finalStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E →
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {length : ℕ → ℕ+} (O : Observable P) (L : ∀ n, Block P (length n)),
    absoluteCode O L κ →
    ∀ ν : ∀ n, Table κ (length n).val → Measure (Ω × Ω),
    (∀ n a, TableCoupling O a hκ (L n).T (ν n a)) →
      Tendsto (fun n => tableAverage fun a : Table κ (length n).val =>
        let j := lastLevel hκ
        ∑ p : D a j, ((D a j).card : ℝ)⁻¹ *
          (∫ x, rowGap (L n) O (rowScale a)
            ⟨p.val.val, p.val.property.pos⟩ (fun _ => 1) x ∂ν n a)) atTop (𝓝 0)

/-- The last-level gap still tends to zero after inserting the weight of
any of the three test families at the profinite coordinate of the first draw. -/
def weightedFinalStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E →
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {length : ℕ → ℕ+} (O : Observable P) (L : ∀ n, Block P (length n)),
    absoluteCode O L κ →
    ∀ ν : ∀ n, Table κ (length n).val → Measure (Ω × Ω),
    (∀ n a, TableCoupling O a hκ (L n).T (ν n a)) →
    ∀ F : TestFamily,
      Tendsto (fun n => tableAverage fun a : Table κ (length n).val =>
        let j := lastLevel hκ
        ∑ p : D a j, ((D a j).card : ℝ)⁻¹ *
          (∫ x, rowGap (L n) O (rowScale a)
            ⟨p.val.val, p.val.property.pos⟩
            (weight (testPrimes B (scale a) F)) x ∂ν n a)) atTop (𝓝 0)

end

end ShiftLimits.Coding.PropagationSpec
