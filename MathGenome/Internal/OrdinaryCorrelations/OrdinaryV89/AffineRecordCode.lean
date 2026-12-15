import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRecordCode
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineFields
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineGroups
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingObservable
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSeed

open Filter MeasureTheory

namespace OrdinaryV89.AffineRecordCode

open AffineRecords AffineModelSpec CodingModelSpec AffineRecordCodeSpec

noncomputable section

abbrev ReadingFamily : readingFamilyType := @AffineRecordCodeSpec.readingFamilyValue
abbrev Observable : observableType := @AffineRecordCodeSpec.observableValue
abbrev scaledCutoff : scaledCutoffType := @AffineRecordCodeSpec.scaledCutoff
abbrev scaledTime : scaledTimeType := @AffineRecordCodeSpec.scaledTime
abbrev readAt : readAtType := @AffineRecordCodeSpec.readAt
abbrev approximationInput : approximationInputType := @AffineRecordCodeSpec.approximationInput
abbrev IsApproximant : isApproximantType := @AffineRecordCodeSpec.IsApproximant
abbrev Covers : coversType := @AffineRecordCodeSpec.Covers
abbrev rowPositions : rowPositionsType := @AffineRecordCodeSpec.rowPositions
abbrev Address : addressType := @AffineRecordCodeSpec.Address
abbrev RecordsAt : recordsAtType := @AffineRecordCodeSpec.RecordsAt
abbrev reports : reportsType := @AffineRecordCodeSpec.reports
abbrev reportEquiv : reportEquivType := @AffineRecordCodeSpec.reportEquiv
abbrev message : messageType := @AffineRecordCodeSpec.message
abbrev information : informationType := @AffineRecordCodeSpec.information
abbrev conditionalMean : conditionalMeanType := @AffineRecordCodeSpec.conditionalMean
abbrev reconstruction : reconstructionType := @AffineRecordCodeSpec.reconstruction
abbrev K₀ : entropyType := @AffineRecordCodeSpec.K₀

theorem mem_rowPositions : memRowPositionsStatement := by
  intro T₀ n form j
  simp only [AffineRecordCodeSpec.rowPositions, Finset.mem_Icc,
    Int.ceil_le, Int.le_floor]

variable {k : ℕ} {v : Factors k} {A : Model v} {r : ℕ}

private theorem prefixReference_ac (A : Model v) :
    A.prefixModel.toPrefixData.reference ≪ AffineFieldsSpec.reference A := by
  refine (CodingRaw.nullEquivalence A.prefixModel.toPrefixData).2.trans ?_
  unfold AffineFieldsSpec.reference
  apply withDensity_absolutelyContinuous'
  · exact (A.prefixModel.measurable_u.neg.exp.ennreal_ofReal).aemeasurable
  · exact ae_of_all _ fun y => ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)

private theorem measurableSet_count {Ω : Type*} [MeasurableSpace Ω]
    (P : Finset Nat.Primes) (z : Ω → ProfiniteInt) (threshold : ℕ)
    (hz : ∀ p ∈ P, Measurable (fun y => z y p)) :
    MeasurableSet {y | threshold ≤ AffineCentreSpec.divisibilityCount P (z y)} := by
  have hdiv : Measurable (fun y => AffineCentreSpec.dividingPrimes P (z y)) := by
    apply measurable_finset_iff.mpr
    intro p
    by_cases hp : p ∈ P
    · have hres : Measurable (fun y => LocalUniformity.Compatible.residue p.val 1 (z y p)) :=
        (LocalUniformity.Compatible.Results.residue_continuous p.val 1).measurable.comp (hz p hp)
      have heq : {y | p ∈ AffineCentreSpec.dividingPrimes P (z y)} =
          (fun y => LocalUniformity.Compatible.residue p.val 1 (z y p)) ⁻¹' {0} := by
        ext y
        simp [AffineCentreSpec.dividingPrimes, hp, AffineCentreSpec.valuation_ge_one_iff_local]
      exact measurableSet_setOfPred.mp (heq.symm ▸ hres (measurableSet_singleton 0))
    · have heq : {y | p ∈ AffineCentreSpec.dividingPrimes P (z y)} = ∅ := by
        ext y
        simp [AffineCentreSpec.dividingPrimes, hp]
      exact measurableSet_setOfPred.mp (heq.symm ▸ MeasurableSet.empty)
  have hcard : Measurable (fun y => (AffineCentreSpec.dividingPrimes P (z y)).card) :=
    (measurable_of_countable Finset.card).comp hdiv
  exact hcard (measurableSet_Ici (a := threshold))

theorem recordsAt_prior : recordsAtPriorStatement := by
  intro k v A r R lambda₀ Y F₀ l j hF
  let P := A.prefixModel.toPrefixData
  refine @measurableSet_count _ (P.lowPrimeInformation F₀) _
    (fun y => (R.forms l).slope.val * P.z y + (j : ProfiniteInt)) _ ?_
  intro p hp
  have hcoord : Measurable[P.lowPrimeInformation F₀] (fun y => P.z y p) := by
    apply (comap_measurable (fun y => P.z y p)).mono _ le_rfl
    apply le_sup_of_le_right
    exact le_iSup (fun p : {p : Nat.Primes // (p.val : ℝ) ≤ F₀} =>
      MeasurableSpace.comap (fun y => P.z y p.val) inferInstance) ⟨p, hF p hp⟩
  exact (measurable_const.mul hcoord).add measurable_const

theorem measurable_message : messageMeasurableStatement := by
  intro k v A r R lambda₀ Y T₀ n
  let P := A.prefixModel.toPrefixData
  have hcoord (d : Address R T₀ n) :
      Measurable[P.completedSpace] (fun y => reports R lambda₀ Y T₀ n y d) := by
    let l := d.1
    let j := d.2.val
    have htest : MeasurableSet[P.completedSpace] {y | RecordsAt R lambda₀ Y l j y} :=
      (measurableSet_count (AffineCentreSpec.primeWindow lambda₀ Y)
        (fun y => (R.forms l).slope.val * P.z y + (j : ProfiniteInt))
        (AffineCentreSpec.productLength Y + AffineCentreSpec.extraCount lambda₀)
        (fun p _ => (measurable_const.mul ((measurable_pi_apply p).comp P.measurable_z)).add
          measurable_const)).nullMeasurableSet
    have hW : NullMeasurable (R.W l) P.reference := by
      intro s hs
      exact ((R.measurable_W l hs).1).mono_ac (prefixReference_ac A)
    have hshift := (CodingObservable.shift_preserves A.prefixModel j).2.quasiMeasurePreserving
    have hd := CodingObservable.dilation_nonsingular A.prefixModel (R.forms l).slope
    have hread : Measurable[P.completedSpace] (readAt R l j) :=
      (hW.comp_quasiMeasurePreserving (hshift.comp hd)).measurable'
    have hsucc : Measurable (Fin.succ : Fin (R.alphabet l) → Fin (R.alphabet l + 1)) :=
      measurable_of_finite _
    classical
    exact Measurable.ite htest (hsucc.comp hread) measurable_const
  have hreports : Measurable[P.completedSpace] (reports R lambda₀ Y T₀ n) := by
    let : MeasurableSpace (PositiveRecord k) := P.completedSpace
    exact measurable_pi_iff.mpr hcoord
  have hencode : Measurable (reportEquiv R T₀ n) := measurable_of_finite _
  exact hencode.comp hreports

theorem readable_reports : reportsReadableStatement := by
  intro k v A r R lambda₀ Y T₀ n F₀
  have hm : Measurable[information R lambda₀ Y T₀ n F₀] (message R lambda₀ Y T₀ n) :=
    (comap_measurable _).mono le_sup_right le_rfl
  have hd : Measurable (reportEquiv R T₀ n).symm := measurable_of_finite _
  simpa only [message, AffineRecordCodeSpec.message, Equiv.symm_apply_apply,
    Function.comp_def] using hd.comp hm

theorem reconstruction_properties : reconstructionStatement := by
  intro k v A r O R lambda₀ Y B T₀ n F₀
  let P := A.prefixModel.toPrefixData
  let μ : Measure[P.completedSpace] (PositiveRecord k) :=
    CodingSeedSpec.completedPrefix P (scaledCutoff B T₀)
  have hm : information R lambda₀ Y T₀ n F₀ ≤ P.completedSpace := by
    exact sup_le (CodingModel.information_le_completed P F₀)
      (measurable_message R lambda₀ Y T₀ n).comap_le
  let : IsProbabilityMeasure μ := CodingSeed.completedPrefix_probability P _
  have hmean (i : Fin n) :
      Measurable[information R lambda₀ Y T₀ n F₀] (conditionalMean O R lambda₀ Y B T₀ n F₀ i) :=
    stronglyMeasurable_condExp.measurable
  have hcoord (i : Fin n) : Measurable[information R lambda₀ Y T₀ n F₀]
      (fun y => reconstruction O R lambda₀ Y B T₀ n F₀ y i) :=
    measurable_const.max (measurable_const.min (hmean i))
  refine ⟨?_, ?_, ?_⟩
  · let : MeasurableSpace (PositiveRecord k) := information R lambda₀ Y T₀ n F₀
    exact measurable_pi_iff.mpr hcoord
  · intro y i
    apply abs_le.mpr
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · rw [ae_all_iff]
    intro i
    let X := O.V ∘ AffineFieldsSpec.shiftAt A (i.val : ℤ)
    have hV : NullMeasurable O.V P.reference := by
      intro s hs
      exact NullMeasurableSet.mono_ac
        (AffineFields.testField_le_completedSpace A _ (O.measurable_V hs)) (prefixReference_ac A)
    have hX : Measurable[P.completedSpace] X :=
      (hV.comp_quasiMeasurePreserving
        (CodingObservable.shift_preserves A.prefixModel (i.val : ℤ)).2.quasiMeasurePreserving).measurable'
    have hbound (y : PositiveRecord k) : |X y| ≤ 1 := O.abs_le_one _
    have hInt : Integrable X μ :=
      (integrable_const (1 : ℝ)).mono' hX.aestronglyMeasurable
        (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hbound y)
    have hl : ∀ᵐ y ∂μ, (-1 : ℝ) ≤ μ[X | information R lambda₀ Y T₀ n F₀] y := by
      have h := condExp_mono (integrable_const (-1 : ℝ)) hInt
        (ae_of_all μ fun y => (abs_le.mp (hbound y)).1) (m := information R lambda₀ Y T₀ n F₀)
      rwa [condExp_const hm] at h
    have hu : ∀ᵐ y ∂μ, μ[X | information R lambda₀ Y T₀ n F₀] y ≤ (1 : ℝ) := by
      have h := condExp_mono hInt (integrable_const (1 : ℝ))
        (ae_of_all μ fun y => (abs_le.mp (hbound y)).2) (m := information R lambda₀ Y T₀ n F₀)
      rwa [condExp_const hm] at h
    filter_upwards [hl, hu] with y hy₁ hy₂
    change max (-1) (min 1 (μ[X | information R lambda₀ Y T₀ n F₀] y)) = μ[X | information R lambda₀ Y T₀ n F₀] y
    rw [min_eq_right hy₂, max_eq_right hy₁]

end

end OrdinaryV89.AffineRecordCode
