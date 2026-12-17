import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PrimeTable

open Filter MeasureTheory OrdinaryV89 ProbabilityTheory
open scoped ENNReal

namespace ComplexShiftLimits.Companion.CommonBlockSpec

open CodingModelSpec CodingObservableSpec CodingCodeSpec CodingTestsSpec CodingTableSpec
open CodingLiftSpec CodingRemoveWeightSpec CodingInvariantSpec
open CodingBackgroundSpec (initialInformation information longCutoff samplePhase)
open CodingMessageSpec (testPhases testPrimesAt)

universe u

/-- Removal of the weight at the common cutoff in the companion, §17.
The same divisor, offset, segment and lifted word serve every test row. -/
def changeOfScaleStatement : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (M : PrefixModel Ω)
    (κ : ℝ) (hκ : 0 < κ), κ < 1 →
    ∀ B, validBase B → ∀ E, validDilates E →
    ∀ {length : ℕ → ℕ+} (blocks : ∀ l, Block M (length l)), asymptoticData blocks →
    ∀ᶠ l in atTop, ∀ (b : Table κ (length l).val),
      let D := blocks l
      let L := starredLength (scale b) (length l).val
      let law := CodingCommonSpec.shortLaw D b
      let referenceLaw := (auxiliaryLaw b D.law).prod M.toPrefixData.reference
      let background := CodingCommonSpec.background D b
      let y := sample M b D.law
      (∀ a ∈ D.law.mass.support,
        0 < segmentCount b a ∧
          (length l).val * scale b ≤ 2 * (a.val * segmentCount b a * L)) ∧
      IsProbabilityMeasure (auxiliaryLaw b D.law) ∧
      (∀ a ∈ D.law.mass.support,
        (∀ j : Fin (segmentCount b a),
          fixedIndexLaw M b a j.val = M.M (scaleCutoff a (shortCutoff b))) ∧
        CodingLiftSpec.jointLaw M b a =
          (uniformOn (Set.univ : Set (Fin (segmentCount b a)))).prod
            (M.M (scaleCutoff a (shortCutoff b))) ∧
        M.M (scaleCutoff a (shortCutoff b)) ≤ (2 : ℝ≥0∞) • M.M (longCutoff b D.T)) ∧
      (∀ (x : Auxiliary b D.law × Ω) (n : Fin L),
        let i := position b D.law x.1 n
        samplePhase M.toPrefixData x.1.1.val (y x) = x.1.2.1 ∧
        shift M (i.val : ℤ) (y x) = M.D x.1.1.val (shift M (n.val : ℤ) x.2) ∧
        M.z (y x) + (i.val : ProfiniteInt) =
          (x.1.1.val.val : ProfiniteInt) * (M.z x.2 + (n.val : ProfiniteInt)) ∧
        CodingWeightSpec.quotient x.1.1.val (M.z (y x) + (i.val : ProfiniteInt)) =
          M.z x.2 + (n.val : ProfiniteInt)) ∧
      @Measurable _ _ background (initialInformation M.toPrefixData b) y ∧
      @ConstantConditionalLaw _ (MeasurableSpace.prod (auxiliaryMeasurableSpace b D.law) mΩ)
        _ _ law background (testPhases M.toPrefixData B b ∘ Prod.snd)
        (Measure.pi fun p : ↥(testPrimesAt B b) => uniformOn (Set.univ : Set (Fin p.val.val))) ∧
      (∀ (F : TestFamily) (d : ℕ), d ∈ testDilates E F →
        ∀ v ∈ testPrimes B (scale b) F, ∀ s : ℕ+, s.val = d * v.val →
          (∀ a ∈ D.law.mass.support, a.val.Coprime s.val) ∧
          ∀ (x : Auxiliary b D.law × Ω) (n : Fin L),
            letI : NeZero s.val := ⟨s.property.ne'⟩
            ProfiniteInt.Divides s.val (M.z (y x) + ((position b D.law x.1 n).val : ProfiniteInt)) ↔
              ProfiniteInt.Divides s.val (M.z x.2 + (n.val : ProfiniteInt))) ∧
      ∀ (V : Observable M) (g : Ω → LongWord b),
        M.toPrefixData.Readable (information V b hκ) g → (∀ x i, |g x i| ≤ 1) →
        (∀ᵐ x ∂law, ∀ n : Fin L,
          word V ((length l).val * scale b) (y x) (position b D.law x.1 n) =
            V.χ x.1.1.val * word V L x.2 n) ∧
        (∀ x n, |prediction D V b g x n| ≤ 1) ∧
        EventuallyMeasurable (background ⊔
          MeasurableSpace.comap (CodingCommonSpec.shortMessage D V b hκ) inferInstance)
          (ae referenceLaw) (prediction D V b g) ∧
        ∀ (F : TestFamily) (d : ℕ), d ∈ testDilates E F →
          ∀ v ∈ testPrimes B (scale b) F, ∀ s : ℕ+, s.val = d * v.val →
            shortRowError D V b g s ≤ 1 - cutoffMass D + 4 * longRowError D V b g s

end ComplexShiftLimits.Companion.CommonBlockSpec
