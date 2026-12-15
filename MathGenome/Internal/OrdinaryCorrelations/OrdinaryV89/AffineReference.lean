import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineReference
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineFields
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApCondition
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Filter MeasureTheory Set
open scoped ENNReal

namespace OrdinaryV89.AffineReference

open AffineFieldsSpec AffineModelSpec AffineRecords CodingModelSpec
open AffineReferenceSpec hiding prefixWeight

noncomputable section

abbrev prefixWeight : prefixWeightType := @AffineReferenceSpec.prefixWeight

variable {k : ℕ} {v : Factors k} (A : Model v)

private abbrev data := A.prefixModel.toPrefixData
private abbrev rawMeasure := CodingRawSpec.raw (data A)
private abbrev weight (y : PositiveRecord k) := ENNReal.ofReal (Real.exp (-(data A).u y))

private theorem measurable_weight : Measurable (weight A) :=
  (Real.continuous_exp.measurable.comp (data A).measurable_u.neg).ennreal_ofReal

theorem reference_probability : AffineReferenceSpec.referenceProbabilityStatement := by
  intro k v A
  constructor
  rw [reference, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ y, ENNReal.ofReal (Real.exp (-(data A).u y)) ∂rawMeasure A) = 1
  rw [← lintegral_map (f := fun x : ℝ => ENNReal.ofReal (Real.exp (-x)))
    (Real.continuous_exp.measurable.comp measurable_id.neg).ennreal_ofReal (data A).measurable_u,
    CodingRaw.rawMarginal (data A), ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_exp_neg_Ioi 0) (ae_of_all _ fun x => (Real.exp_pos (-x)).le)]
  rw [integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

theorem reference_equivalence : referenceEquivalenceStatement := by
  intro k v A
  have h₁ : reference A ≪ rawMeasure A := withDensity_absolutelyContinuous _ _
  have h₂ : rawMeasure A ≪ reference A :=
    withDensity_absolutelyContinuous' (measurable_weight A).aemeasurable
      (ae_of_all _ fun y => ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _))
  have h := CodingRaw.nullEquivalence (data A)
  exact ⟨⟨h₁, h₂⟩, ⟨h₁.trans h.1, h.2.trans h₂⟩⟩

theorem prefix_density : prefixDensityStatement := by
  intro k v A t
  let P := data A
  have hcut : MeasurableSet (P.cutoffEvent t) := P.measurable_u measurableSet_Iic
  have hm : Measurable (prefixWeight A t) :=
    ((Real.continuous_exp.measurable.comp P.measurable_u).div_const _).ennreal_ofReal.indicator hcut
  have hb : ∀ y, prefixWeight A t y ≤ ENNReal.ofReal (Real.exp t.val / t.val) := by
    intro y
    unfold prefixWeight AffineReferenceSpec.prefixWeight
    by_cases hy : y ∈ P.cutoffEvent t
    · rw [indicator_of_mem hy]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hy) t.property.le)
    · rw [indicator_of_notMem hy]
      exact zero_le
  have hprod : weight A * prefixWeight A t =
      (P.cutoffEvent t).indicator (fun _ => ENNReal.ofReal t.val⁻¹) := by
    funext y
    change weight A y * prefixWeight A t y = _
    unfold prefixWeight AffineReferenceSpec.prefixWeight
    by_cases hy : y ∈ P.cutoffEvent t
    · rw [indicator_of_mem hy, indicator_of_mem hy]
      change ENNReal.ofReal (Real.exp (-P.u y)) *
        ENNReal.ofReal (Real.exp (P.u y) / t.val) = ENNReal.ofReal t.val⁻¹
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_div_assoc, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, one_div]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
  have he : A.prefixModel.M t = (reference A).withDensity (prefixWeight A t) := by
    change _ = ((rawMeasure A).withDensity (weight A)).withDensity _
    rw [← withDensity_mul _ (measurable_weight A) hm, hprod, withDensity_indicator hcut,
      withDensity_const, CodingRaw.restrictRaw P t, smul_smul,
      ENNReal.ofReal_inv_of_pos t.property,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr t.property) ENNReal.ofReal_ne_top,
      one_smul]
  have := reference_probability A
  refine ⟨hm, hb, he, ?_⟩
  rw [he]
  exact Measure.rnDeriv_withDensity _ hm

theorem dilation_nonsingular : dilationNonsingularStatement := by
  intro k v A a
  have h := (CodingRaw.dilationNonsingular (data A) a (A.prefixModel.dilation_law a)).1
  exact h.mono (reference_equivalence A).1.1 (reference_equivalence A).1.2

theorem shift_preserves_reference :
    MeasurePreserving A.prefixModel.S (reference A) (reference A) := by
  let P := data A
  have hS := CodingRaw.shiftRaw P
  refine ⟨P.S.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply P.S.measurable hs, reference,
    withDensity_apply _ (P.S.measurable hs), withDensity_apply _ hs]
  change (∫⁻ y in P.S ⁻¹' s, weight A y ∂rawMeasure A) =
    ∫⁻ y in s, weight A y ∂rawMeasure A
  calc
    _ = ∫⁻ y in P.S ⁻¹' s, weight A (P.S y) ∂rawMeasure A :=
      lintegral_congr (fun y => by
        change ENNReal.ofReal (Real.exp (-P.u y)) = ENNReal.ofReal (Real.exp (-P.u (P.S y)))
        rw [P.shift_u])
    _ = _ := hS.setLIntegral_comp_preimage hs (measurable_weight A)

theorem shift_nonsingular : shiftNonsingularStatement := by
  intro k v A i
  have h := shift_preserves_reference A
  cases i with
  | ofNat n =>
    rw [show Int.ofNat n = (n : ℤ) from rfl]
    unfold shiftAt
    rw [zpow_natCast, Equiv.Perm.coe_pow]
    exact h.iterate n
  | negSucc n =>
    unfold shiftAt
    rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
    exact (h.symm A.prefixModel.S).iterate (n + 1)

theorem measurable_dilationInvariantUnder : measurableInvariantStatement := by
  intro k v A scales E mE hE F
  constructor
  · intro hF
    refine ⟨hF.mono (AffineFields.dilationInvariantUnder_le_completedSpace A scales) le_rfl, ?_⟩
    intro a ha
    obtain ⟨code, hcode, hinj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated
      (α := E)
    have h : ∀ n : ℕ, ∀ᵐ y ∂reference A,
        code (F (A.prefixModel.D a y)) n = code (F y) n := by
      intro n
      have hm : Measurable[dilationInvariantUnder A scales] (fun y => code (F y) n) :=
        ((measurable_pi_apply n).comp hcode).comp hF
      have he := (hm (measurableSet_singleton true)).2 a ha
      filter_upwards [he] with y hy
      change (code (F (A.prefixModel.D a y)) n ∈ ({true} : Set Bool)) =
        (code (F y) n ∈ ({true} : Set Bool)) at hy
      exact Bool.eq_iff_iff.mpr (Iff.of_eq hy)
    filter_upwards [ae_all_iff.mpr h] with y hy
    exact hinj (funext hy)
  · rintro ⟨hm, hi⟩
    intro s hs
    exact ⟨hm hs, fun a ha => (hi a ha).preimage s⟩

theorem testField_le_dilationInvariant : testFieldSubsetStatement := by
  intro k v A
  apply MeasurableSpace.generateFrom_le
  rintro s (hnull | ⟨F, _, B, hB, rfl⟩)
  · refine ⟨NullMeasurableSet.of_null hnull, fun a _ => ?_⟩
    have hs : ∀ᵐ y ∂reference A, y ∉ s := ae_iff.mpr (by simpa using hnull)
    filter_upwards [(dilation_nonsingular A a).ae hs, hs] with y hy hy'
    change (A.prefixModel.D a y ∈ s) = (y ∈ s)
    simp [hy, hy']
  · exact stronglyMeasurable_condExp.measurable hB

private theorem measurable_central (j : Fin k) :
    Measurable (fun y : PositiveRecord k => centralReading j y.val) := by
  have h := (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp measurable_subtype_coe)) :
    Measurable (fun y : PositiveRecord k => y.val.2.2.2))
  exact measurable_subtype_coe.comp
    ((measurable_pi_apply (0 : ℤ)).comp
      ((measurable_pi_apply (1 : ℕ+)).comp ((measurable_pi_apply j).comp h)))

theorem centralReading_invariant : centralReadingStatement := by
  intro k v A j
  have h : ∀ᵐ y ∂reference A,
      (∀ j a b, ‖(y.val.2.2.2 j a b : ℂ)‖ = 1) ∧
      (∀ j (a c : ℕ+) (b : ℤ), y.val.2.2.2 j (a * c) ((c : ℕ) * b) = y.val.2.2.2 j a b) :=
    (reference_equivalence A).2.1.ae_le A.readings_ae
  refine ⟨(measurable_dilationInvariantUnder A univ _).2 ⟨(measurable_central j).nullMeasurable, ?_⟩,
    h.mono fun y hy => hy.1 j 1 0⟩
  intro a _
  filter_upwards [h] with y hy
  change centralReading j (A.prefixModel.D a y).val = centralReading j y.val
  rw [A.dilate_eq]
  simpa [centralReading, shiftedReading, dilate] using
    congrArg (fun z : K => (z : ℂ)) (hy.2 j 1 a 0)

theorem projectedReading_properties : projectedReadingStatement := by
  intro k v A j
  let μ := completedReference A
  let X : PositiveRecord k → ℂ := fun y => centralReading j y.val
  have hT : testField A ≤ completedSpace A := AffineFields.testField_le_completedSpace A
  have hZ : Measurable[testField A] (projectedReading A j) :=
    stronglyMeasurable_condExp.measurable
  have := reference_probability A
  have : IsProbabilityMeasure μ := ⟨measure_univ (μ := reference A)⟩
  have hX : ∀ᵐ y ∂μ, ‖X y‖ = 1 := (centralReading_invariant A j).2
  have hXm : Measurable[completedSpace A] X := (measurable_central j).nullMeasurable
  have hXi : Integrable X μ := Integrable.of_bound hXm.aestronglyMeasurable 1
    (hX.mono fun _ h => h.le)
  have hnorm := @ApCondition.normBound _ ℂ (completedSpace A) _ μ _ _ hT X hXi
  have hrhs : μ[(fun y => ‖X y‖) | testField A] =ᵐ[μ] (fun _ => (1 : ℝ)) :=
    (condExp_congr_ae hX).trans (by rw [condExp_const hT])
  refine ⟨hZ, ?_, ((measurable_dilationInvariantUnder A univ _).1
    (hZ.mono (testField_le_dilationInvariant A) le_rfl)).2 |> fun h a => h a (mem_univ a)⟩
  filter_upwards [hnorm, hrhs] with y h₁ h₂
  exact h₂ ▸ h₁

theorem common_versions : commonVersionsStatement := by
  intro k v A ι η E hι hη mE hE F T hF hT
  choose G hG hFG using fun i => (show NullMeasurable (F i) (reference A) from hF i).aemeasurable
  have he : ∀ᵐ y ∂reference A,
      (∀ i, F i y = G i y) ∧ ∀ i a, F i (T a y) = G i (T a y) :=
    (ae_all_iff.mpr hFG).and (ae_all_iff.mpr fun i =>
      ae_all_iff.mpr fun a => (hT a).ae_eq_comp (hFG i))
  obtain ⟨N, hN, hm, h0⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  refine ⟨G, Nᶜ, hG, hm.compl, by simpa only [compl_compl], ?_, ?_⟩
  · intro t
    rw [compl_compl]
    have hd := (prefix_density A t).2.2.1
    rw [hd]
    exact withDensity_absolutelyContinuous _ _ h0
  · intro y hy
    by_contra hf
    exact hy (hN hf)

end
end OrdinaryV89.AffineReference
