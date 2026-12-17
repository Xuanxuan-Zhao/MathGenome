import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CTables
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CRowData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCommon

open Filter MeasureTheory OrdinaryV89 ProbabilityTheory
open scoped ENNReal

namespace ArithmeticShiftLaws.CUnweightSpecs

open CodingModelSpec CodingObservableSpec CodingCodeSpec CodingTestsSpec CodingTableSpec
open CodingLiftSpec CodingRemoveWeightSpec CodingInvariantSpec
open CodingBackgroundSpec (firstSteps initialInformation samplePhase)
open CodingCommonSpec (background shortLaw)
open CodingMessageSpec (testPhases testPrimesAt)

noncomputable section

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω} {κ : ℝ} {N : ℕ+}

/-- Send the same first-level message as in the long sample, evaluated at the lift. -/
def liftedMessageValue (D : Block M N) (V : Observable M) (b : Table κ N.val) (hκ : 0 < κ)
    (x : Auxiliary b D.law × Ω) : ↥(firstSteps b hκ) → Fin N.val → Unit ⊕ ℝ :=
  CTablesSpecs.paddedMessageValue V b hκ (sample M b D.law x)

abbrev liftedMessageType := type_of% @liftedMessageValue

/-- The common cutoff construction in Appendix C. The background includes all auxiliary
draws, the low-prime information and the internal prime phases of the short sample.
The test phases have product uniform law conditional on this background. -/
def changeOfScaleStatement : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (M : PrefixModel Ω)
    (κ : ℝ) (hκ : 0 < κ), κ < 1 →
    ∀ B, CTablesSpecs.validBaseValue B → ∀ E, CTablesSpecs.validDilatesValue E →
    ∀ {length : ℕ → ℕ+} (blocks : ∀ l, BCodingDataSpecs.blockValue M (length l)),
      BCodingDataSpecs.asymptoticDataValue blocks →
    ∀ᶠ l in atTop, ∀ (b : CTablesSpecs.TableValue κ (length l).val),
      let D := blocks l
      let L := CRowDataSpecs.starredLengthValue (scale b) (length l).val
      let law := shortLaw D b
      let referenceLaw := @Measure.prod _ _ (auxiliaryMeasurableSpace b D.law) mΩ
        (auxiliaryLaw b D.law) M.toPrefixData.reference
      let bg := background D b
      let y := sample M b D.law
      (∀ a ∈ D.law.mass.support,
        0 < segmentCount b a ∧
          (length l).val * scale b ≤ 2 * (a.val * segmentCount b a * L)) ∧
      @IsProbabilityMeasure _ (auxiliaryMeasurableSpace b D.law) (auxiliaryLaw b D.law) ∧
      (∀ a ∈ D.law.mass.support,
        (∀ j : Fin (segmentCount b a),
          fixedIndexLaw M b a j.val = M.M (scaleCutoff a (shortCutoff b))) ∧
        CodingLiftSpec.jointLaw M b a =
          (uniformOn (Set.univ : Set (Fin (segmentCount b a)))).prod
            (M.M (scaleCutoff a (shortCutoff b))) ∧
        M.M (scaleCutoff a (shortCutoff b)) ≤
          (2 : ℝ≥0∞) • CRowDataSpecs.longLawValue D ⟨scale b, by unfold scale; positivity⟩) ∧
      (∀ (x : Auxiliary b D.law × Ω) (n : Fin L),
        let i := position b D.law x.1 n
        samplePhase M.toPrefixData x.1.1.val (y x) = x.1.2.1 ∧
        shift M (i.val : ℤ) (y x) = M.D x.1.1.val (shift M (n.val : ℤ) x.2) ∧
        M.z (y x) + (i.val : ProfiniteInt) =
          (x.1.1.val.val : ProfiniteInt) * (M.z x.2 + (n.val : ProfiniteInt)) ∧
        BCodingDataSpecs.quotientValue x.1.1.val (M.z (y x) + (i.val : ProfiniteInt)) =
          M.z x.2 + (n.val : ProfiniteInt)) ∧
      MeasurableSpace.prod (⊥ : MeasurableSpace (Auxiliary b D.law))
        (M.toPrefixData.lowPrimeInformation (length l).val) ≤ bg ∧
      @Measurable _ _ bg (initialInformation M.toPrefixData b) y ∧
      @ConstantConditionalLaw _ (MeasurableSpace.prod (auxiliaryMeasurableSpace b D.law) mΩ)
        _ _ law bg (testPhases M.toPrefixData B b ∘ Prod.snd)
        (Measure.pi fun p : ↥(testPrimesAt B b) => uniformOn (Set.univ : Set (Fin p.val.val))) ∧
      (∀ (F : TestFamily) (d : ℕ), d ∈ testDilates E F →
        ∀ v ∈ testPrimes B (scale b) F, ∀ s : ℕ+, s.val = d * v.val →
          (∀ a ∈ D.law.mass.support, a.val.Coprime s.val) ∧
          ∀ (x : Auxiliary b D.law × Ω) (n : Fin L),
            letI : NeZero s.val := ⟨s.property.ne'⟩
            ResidueSpecs.dividesValue s.val (M.z (y x) + ((position b D.law x.1 n).val : ProfiniteInt)) ↔
              ResidueSpecs.dividesValue s.val (M.z x.2 + (n.val : ProfiniteInt))) ∧
      ∀ (V : Observable M) (g : Ω → LongWord b),
        M.toPrefixData.Readable (CTablesSpecs.paddedInformationValue V b hκ) g →
        (∀ x i, |g x i| ≤ 1) →
        (∀ᵐ x ∂law, ∀ n : Fin L,
          word V ((length l).val * scale b) (y x) (position b D.law x.1 n) =
            V.χ x.1.1.val * word V L x.2 n) ∧
        (∀ x n, |prediction D V b g x n| ≤ 1) ∧
        (∀ x, liftedMessageValue D V b hκ x ∈ CTablesSpecs.paddedAlphabetValue V b hκ) ∧
        EventuallyMeasurable (bg ⊔
          MeasurableSpace.comap (liftedMessageValue D V b hκ) inferInstance)
          (ae referenceLaw) (prediction D V b g) ∧
        ∀ (F : TestFamily) (d : ℕ), d ∈ testDilates E F →
          ∀ v ∈ testPrimes B (scale b) F, ∀ s : ℕ+, s.val = d * v.val →
            shortRowError D V b g s ≤ 1 - BCodingDataSpecs.cutoffMassValue D +
              4 * longRowError D V b g s

end

end ArithmeticShiftLaws.CUnweightSpecs
