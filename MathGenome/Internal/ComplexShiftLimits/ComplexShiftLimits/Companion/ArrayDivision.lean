import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayDivision
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayActions
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRealize
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal ComplexConjugate BoundedContinuousFunction

namespace ComplexShiftLimits.Companion.ArrayDivision

open OrdinaryV89 (ArithmeticSequence OneBounded prefixIndices zeroExtend ProfiniteInt)
open OrdinaryV89.AffineRecords (Record PositiveRecord positiveTime Phases phaseLaw
  time centralReading Factors phase)
open OrdinaryV89.CodingModelSpec (PrefixData PrefixModel Cutoff scaleCutoff uniformPrefix)
open ArrayRecordsSpec (sample finiteLaw rowLaw shift shiftBy dilate multiplierFactors
  reverseDilation PrefixLimits)
open ArrayDataSpec (ArrayHypothesis dilationError)

open private realCutoffTest tendstoTests
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayActions
open private cutoff_ratio clopen_divisible
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineActions
open private continuous_reading scaleTime_inv
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineInverseReadings

noncomputable section

variable {k : ℕ}

private def readingDistance (j : Fin k) (a c : ℕ+) (b : ℤ) (y : Record k) : ℝ :=
  dist (y.2.2.2 j (a * c) ((c : ℕ) * b) : ℂ) (y.2.2.2 j a b : ℂ)

private theorem continuous_readingDistance (j : Fin k) (a c : ℕ+) (b : ℤ) :
    Continuous (readingDistance j a c b) :=
  (continuous_reading j (a * c) ((c : ℕ) * b)).dist (continuous_reading j a b)

private def pointError (v : ArithmeticSequence) (α : ShiftSpec.Phase) (c : ℕ+) (n : ℕ) : ℝ :=
  ‖v ((c : ℕ) * n) - (α (c : ℕ) : ℂ) * v n‖

private theorem sample_distance (α : Fin k → ShiftSpec.Phase)
    (v : Fin k → ArithmeticSequence) (hv : ∀ j, OneBounded (v j))
    (N : ℝ) (n : ℕ) (ζ : Phases k) (j : Fin k) (a c : ℕ+) (b : ℤ) :
    let m : ℤ := (a : ℕ) * (n : ℤ) + b
    readingDistance j a c b (sample α v hv N n ζ) =
      if 0 < m then pointError (v j) (α j) c m.toNat else 0 := by
  dsimp only
  let m : ℤ := (a : ℕ) * (n : ℤ) + b
  have hc : (0 : ℤ) < (c : ℕ) := by exact_mod_cast c.property
  have harg : ((((a * c : ℕ+) : ℕ) : ℤ) * n + (c : ℕ) * b : ℤ) = (c : ℕ) * m := by
    push_cast
    dsimp [m]
    ring
  rw [readingDistance, dist_eq_norm]
  change ‖(ζ j : ℂ) * conj (α j (↑(a * c) : ℕ) : ℂ) *
    zeroExtend (v j) (↑((a * c : ℕ+) : ℕ) * (n : ℤ) + (c : ℕ) * b) - (ζ j : ℂ) * conj (α j (a : ℕ) : ℂ) * zeroExtend (v j) m‖ = _
  rw [harg]
  by_cases hm : 0 < m
  · rw [ite_eq_left hm, OrdinaryV89.zeroExtend_positive _ _ (mul_pos hc hm),
      OrdinaryV89.zeroExtend_positive _ _ hm, Int.toNat_mul hc.le hm.le, Int.toNat_natCast]
    have hmul : ((α j (↑(a * c) : ℕ) : Circle) : ℂ) =
        (α j (a : ℕ) : ℂ) * (α j (c : ℕ) : ℂ) := by
      exact (congrArg (fun z : Circle => (z : ℂ))
        ((α j).map_mul a.property c.property)).trans (Circle.coe_mul _ _)
    rw [hmul, map_mul, pointError]
    have hunit : conj (α j (c : ℕ) : ℂ) * (α j (c : ℕ) : ℂ) = 1 := by
      rw [mul_comm, Complex.mul_conj', Circle.norm_coe]
      norm_num
    rw [show (ζ j : ℂ) * (conj (α j (a : ℕ) : ℂ) * conj (α j (c : ℕ) : ℂ)) *
          v j ((c : ℕ) * m.toNat) -
        (ζ j : ℂ) * conj (α j (a : ℕ) : ℂ) * v j m.toNat =
        (ζ j : ℂ) * conj (α j (a : ℕ) : ℂ) * conj (α j (c : ℕ) : ℂ) *
          (v j ((c : ℕ) * m.toNat) - (α j (c : ℕ) : ℂ) * v j m.toNat) by
      rw [mul_sub]
      congr 1
      · ring
      · calc
          _ = (ζ j : ℂ) * conj (α j (a : ℕ) : ℂ) * v j m.toNat *
              (conj (α j (c : ℕ) : ℂ) * (α j (c : ℕ) : ℂ)) := by rw [hunit, mul_one]
          _ = _ := by ring]
    simp only [norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul]
    rfl
  · rw [ite_eq_right hm, OrdinaryV89.zeroExtend_nonpositive _ _
      (mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_gt hm)),
      OrdinaryV89.zeroExtend_nonpositive _ _ (le_of_not_gt hm)]
    simp

private theorem affine_sum_le (v : ArithmeticSequence) (α : ShiftSpec.Phase)
    (c a : ℕ+) (b : ℤ) {N : ℕ} (hN : 0 < N) (t : ℝ) (ht : 0 < t) :
    (∑ n ∈ prefixIndices (4 * t * N),
      if 0 < (a : ℕ) * (n : ℤ) + b then
        pointError v α c ((a : ℕ) * (n : ℤ) + b).toNat else 0) ≤
      ∑ m ∈ prefixIndices ((4 * t * (a : ℝ) + b.natAbs) * N), pointError v α c m := by
  classical
  let f : ℕ → ℤ := fun n => (a : ℕ) * (n : ℤ) + b
  let I := (prefixIndices (4 * t * N)).filter fun n => 0 < f n
  have ha : 0 < (a : ℕ) := a.property
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hinj : Set.InjOn (fun n => (f n).toNat) (I : Set ℕ) := by
    intro x hx y hy he
    have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    change (f x).toNat = (f y).toNat at he
    have he' : f x = f y := by omega
    have hmul : ((a : ℕ) : ℤ) * x = ((a : ℕ) : ℤ) * y := add_right_cancel he'
    have hac : ((a : ℕ) : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
    exact_mod_cast mul_left_cancel₀ hac hmul
  change (∑ n ∈ prefixIndices (4 * t * N),
      if 0 < f n then pointError v α c (f n).toNat else 0) ≤ _
  rw [← Finset.sum_filter, ← Finset.sum_image (s := I) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => norm_nonneg _)
  intro m hm
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨hn, hf⟩ := Finset.mem_filter.mp hn
  have hn' := (Finset.mem_Icc.mp hn).2
  have hle : (n : ℝ) ≤ 4 * t * N := (Nat.cast_le.mpr hn').trans (Nat.floor_le (by positivity))
  have hb : (b : ℝ) ≤ (b.natAbs : ℝ) := by
    rw [← Int.cast_natCast]
    exact Int.cast_le.mpr (by omega)
  have hval : ((f n).toNat : ℝ) = (a : ℝ) * n + (b : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hf.le]
    simp [f]
  apply Finset.mem_Icc.mpr
  refine ⟨by omega, (Nat.le_floor_iff (by positivity)).mpr ?_⟩
  rw [hval]
  have h₁ := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ a by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hN' (show (0 : ℝ) ≤ (b.natAbs : ℝ) by positivity)
  nlinarith only [h₁, hb, h₂]

theorem meanReadingDistance : ArrayDivisionSpec.meanReadingDistanceStatement := by
  intro k α v N h t ht j a c b
  let f := readingDistance j a c b
  let A : ℝ := 4 * t * (a : ℝ) + b.natAbs
  have hA : 0 < A := by dsimp [A]; positivity
  have hN : Tendsto (fun l => (N l : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.2.1
  have hf := continuous_readingDistance j a c b
  let q : ℕ → ℝ := fun l => (⌊4 * t * (N l : ℝ)⌋₊ : ℝ) / (4 * t * N l)
  let I : ℕ → ℝ := fun l => ∫ y, f y ∂rowLaw α v h.2.2.1 N l t
  have hq : Tendsto q atTop (𝓝 1) := cutoff_ratio hN ht
  have hz : Tendsto (fun l => q l * I l) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (h.2.2.2 j c A hA).div_const (4 * t))
    · intro l
      exact mul_nonneg (by dsimp [q]; positivity) (integral_nonneg fun _ => dist_nonneg)
    · intro l
      change (_ : ℝ) * (∫ y, f y ∂finiteLaw α (v l) (h.2.2.1 l) (N l : ℝ) t) ≤
        dilationError (N l) (v l j) (α j) c A / (4 * t)
      rw [realCutoffTest α (v l) (h.2.2.1 l) _ _ f hf]
      simp only [f, sample_distance, integral_const, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_smul]
      rw [dilationError, div_div, mul_comm (N l : ℝ), ← inv_mul_eq_div]
      exact mul_le_mul_of_nonneg_left
        (affine_sum_le (v l j) (α j) c a b (h.1 l) t ht)
        (by positivity : 0 ≤ (4 * t * (N l : ℝ))⁻¹)
  have hd := hz.div hq (by norm_num : (1 : ℝ) ≠ 0)
  rw [zero_div] at hd
  refine hd.congr' ?_
  filter_upwards [(tendsto_order.mp hq).1 0 zero_lt_one] with l hl
  exact mul_div_cancel_left₀ (I l) hl.ne'

theorem scaledReadings : ArrayDivisionSpec.scaledReadingsStatement := by
  intro k α v N h M hlim t ht
  simp only [ae_all_iff]
  intro j a c b
  let f := readingDistance j a c b
  have hf := continuous_readingDistance j a c b
  have hzero : (∫ y, f y ∂(M t : Measure (Record k))) = 0 :=
    tendsto_nhds_unique (tendstoTests hlim ht f hf) (meanReadingDistance α v N h t ht j a c b)
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => dist_nonneg)
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))).mp hzero
  exact hz.mono fun _ hy => Subtype.ext (dist_eq_zero.mp hy)

open private ae_reference_of_prefix makeInverse measurable_time recordPresentation
  positiveShift positiveShift_iterate positiveDilation measurable_positiveDilation
  reverse_mem_positiveTime cond_eq_of_restrict
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRealize

private theorem reverse_dilate_of_readings (w : Factors k) (c : ℕ+) (y : Record k)
    (h : ∀ (j : Fin k) (a : ℕ+) (b : ℤ),
      y.2.2.2 j (a * c) ((c : ℕ) * b) = y.2.2.2 j a b) :
    OrdinaryV89.AffineRecords.reverseDilation w c (OrdinaryV89.AffineRecords.dilate w c y) = y := by
  let : NeZero (c : ℕ) := ⟨c.property.ne'⟩
  refine Prod.ext (scaleTime_inv (c : ℝ) (Nat.cast_pos.mpr c.property) y.1) ?_
  refine Prod.ext (Function.leftInverse_invFun
    (OrdinaryV89.ApDivision.image (c : ℕ)).2.1 y.2.1) (Prod.ext ?_ ?_)
  · funext j
    change phase w j c * ((phase w j c)⁻¹ * y.2.2.1 j) = y.2.2.1 j
    simp [← mul_assoc]
  · funext j a b
    exact h j a b

private theorem model_nonsingular {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω) :
    let ν := P.toPrefixData.reference
    Measure.map P.S ν ≪ ν ∧ Measure.map P.S.symm ν ≪ ν ∧
      ∀ c : ℕ+, Measure.map (P.D c) ν ≪ ν ∧
        Measure.map (P.dilationInverse c).R (ν.comap Subtype.val) ≪ ν := by
  let Q := P.toPrefixData
  have hs := OrdinaryV89.CodingRaw.shiftRaw Q
  have he := OrdinaryV89.CodingRaw.nullEquivalence Q
  refine ⟨(hs.quasiMeasurePreserving.mono he.2 he.1).absolutelyContinuous,
    ((hs.symm Q.S).quasiMeasurePreserving.mono he.2 he.1).absolutelyContinuous, ?_⟩
  intro c
  refine ⟨(OrdinaryV89.CodingRaw.dilationNonsingular Q c (P.dilation_law c)).2.absolutelyContinuous,
    ?_⟩
  let R := P.dilationInverse c
  have hi := (OrdinaryV89.CodingRaw.inverseNonsingular Q c (P.dilation_law c) R).2
  have hm : Measurable (fun y : Q.phase c => y.val) := measurable_subtype_coe
  have hcomp : OrdinaryV89.CodingRawSpec.inverse Q c R ∘
      (Subtype.val : Q.phase c → Ω) = R.R := by
    funext y
    simp [OrdinaryV89.CodingRawSpec.inverse, y.property]
  have heq : (Q.reference.comap (Subtype.val : Q.phase c → Ω)).map R.R =
      (Q.reference.restrict (Q.phase c)).map (OrdinaryV89.CodingRawSpec.inverse Q c R) := by
    rw [← map_comap_subtype_coe (OrdinaryV89.CodingModel.measurable_phase Q c),
      Measure.map_map hi.measurable hm, hcomp]
  rw [heq]
  exact hi.absolutelyContinuous

theorem prefixModel : ArrayDivisionSpec.prefixModelStatement := by
  intro k hk α v N h M hlim
  let w := multiplierFactors hk α
  have hpos (t : Cutoff) := OrdinaryV89.AffineWeak.positiveRecord_law
    t.property (M t.val) (hlim.marginal t.val t.property)
  let ν (t : Cutoff) := (hpos t).choose
  let μ (t : Cutoff) : Measure (PositiveRecord k) := ν t
  let i : PositiveRecord k → Record k := Subtype.val
  have hi : MeasurableEmbedding i :=
    MeasurableEmbedding.subtype_coe OrdinaryV89.AffineRecords.positiveTime_measurable
  have hmap (t : Cutoff) : (μ t).map i = (M t.val : Measure (Record k)) :=
    (hpos t).choose_spec.1
  have hprob (t : Cutoff) : IsProbabilityMeasure (μ t) :=
    inferInstanceAs (IsProbabilityMeasure (ν t : Measure (PositiveRecord k)))
  let g : PositiveRecord k → ℝ × ProfiniteInt × Phases k :=
    fun y => (time y.val, y.val.2.1, y.val.2.2.1)
  have hg : Measurable g := (measurable_time.comp hi.measurable).prodMk
    ((measurable_snd.fst.prodMk measurable_snd.snd.fst).comp hi.measurable)
  have hjoint (t : Cutoff) :
      (μ t).map g = (uniformPrefix t).prod (ProfiniteInt.haar.prod (phaseLaw k)) :=
    (hpos t).choose_spec.2
  have hD (c : ℕ+) : Measurable (dilate hk α c) :=
    (ArrayActions.continuousActions.2 hk α c).measurable
  let Q : PrefixData (PositiveRecord k) :=
    { borelPresentation := ⟨recordPresentation⟩
      u := time ∘ i
      measurable_u := measurable_time.comp hi.measurable
      z := fun x => x.val.2.1
      measurable_z := measurable_snd.fst.comp hi.measurable
      M := μ
      probability := hprob
      joint_law := by
        intro t
        let q : ℝ × ProfiniteInt × Phases k → ℝ × ProfiniteInt := Prod.map id Prod.fst
        change (μ t).map (q ∘ g) = _
        rw [← Measure.map_map (measurable_id.prodMap measurable_fst) hg, hjoint,
          ← Measure.map_prod_map _ _ measurable_id measurable_fst]
        simp
      consistency := by
        intro s t hst
        let F := OrdinaryV89.AffineWeakSpec.cutoff (k := k) s.val
        have hF : MeasurableSet F := (isClosed_Iic.preimage continuous_fst).measurableSet
        have hE : i ⁻¹' F = {x | time x.val ≤ s.val} :=
          Set.ext fun x => OrdinaryV89.AffineWeak.mem_cutoff_iff s.property x.val x.property
        have heq : (μ t).restrict (i ⁻¹' F) = ENNReal.ofReal (s.val / t.val) • μ s := by
          apply hi.map_injective
          rw [← Measure.restrict_map hi.measurable hF, Measure.map_smul _ hi.measurable.aemeasurable,
            hmap t, hmap s]
          exact hlim.restrict_eq s.val t.val s.property hst.le
        let := hprob s
        change μ s = cond (μ t) {x | time x.val ≤ s.val}
        rw [← hE]
        exact (cond_eq_of_restrict (hi.measurable hF)
          (ENNReal.ofReal_pos.mpr (div_pos s.property t.property)).ne'
          ENNReal.ofReal_ne_top heq).symm
      S := positiveShift
      shift_preserves := by
        intro t
        refine ⟨positiveShift.measurable, hi.map_injective ?_⟩
        rw [Measure.map_map hi.measurable positiveShift.measurable]
        change (μ t).map (shift ∘ i) = _
        have hs : Measurable (shift : Record k → Record k) :=
          (ArrayActions.continuousActions.1 k 1).measurable
        rw [← Measure.map_map hs hi.measurable, hmap t,
          (ArrayActions.shiftPreserves α v h.2.2.1 N M h.1 h.2.1 hlim t.val t.property).1]
      shift_u := fun x => (ArrayActions.shiftCoordinates k).2.2 1 x.val |>.2.1
      shift_z := fun x => (ArrayActions.shiftCoordinates k).2.2 1 x.val |>.2.2.1
      D := positiveDilation w
      measurable_D := measurable_positiveDilation w
      dilate_u := fun c x => ((ArrayActions.dilationCoordinates hk α).2.2.2 c x.val x.property).2.1
      dilate_z := fun c x => ((ArrayActions.dilationCoordinates hk α).2.2.2 c x.val x.property).2.2.1
      dilate_one := funext fun x => Subtype.ext
        (congrFun (ArrayActions.dilationCoordinates hk α).1 x.val)
      dilate_mul := fun c d => funext fun x => Subtype.ext
        (congrFun ((ArrayActions.dilationCoordinates hk α).2.1 c d) x.val)
      dilate_shift := fun c => funext fun x => Subtype.ext (by
        change dilate hk α c (shift x.val) =
          ((positiveShift : PositiveRecord k → PositiveRecord k)^[(c : ℕ)]
            (positiveDilation w c x)).val
        rw [positiveShift_iterate]
        exact congrFun ((ArrayActions.dilationCoordinates hk α).2.2.1 c) x.val) }
  have hdiv (c : ℕ+) (x : PositiveRecord k) : Q.D c x ∈ Q.phase c :=
    OrdinaryV89.AffineInverseReadings.dilate_mem_divisibility (v := w) c x.val
  have hLaw (c : ℕ+) (t : Cutoff) :
      (Q.M t).map (Q.D c) = cond (Q.M (scaleCutoff c t)) (Q.phase c) := by
    apply hi.map_injective
    let E := OrdinaryV89.AffineActionsSpec.divisible (k := k) c
    have hE : MeasurableSet E := (clopen_divisible c).1.measurableSet
    change ((μ t).map (positiveDilation w c)).map i =
      (cond (μ (scaleCutoff c t)) (i ⁻¹' E)).map i
    have hmass : μ (scaleCutoff c t) (i ⁻¹' E) = (M ((c : ℝ) * t.val) : Measure (Record k)) E := by
      rw [← Measure.map_apply hi.measurable hE, hmap]
      rfl
    rw [Measure.map_map hi.measurable (Q.measurable_D c), ProbabilityTheory.cond, hmass,
      Measure.map_smul _ hi.measurable.aemeasurable, ← Measure.restrict_map hi.measurable hE,
      hmap]
    change (μ t).map (dilate hk α c ∘ i) = _
    rw [← Measure.map_map (hD c) hi.measurable, hmap]
    exact ArrayActions.dilationConditioned hk α v h.2.2.1 N M h.1 h.2.1 hlim t.val c t.property
  have hread : ∀ᵐ y ∂Q.reference,
      ∀ (j : Fin k) (a c : ℕ+) (b : ℤ),
        y.val.2.2.2 j (a * c) ((c : ℕ) * b) = y.val.2.2.2 j a b := by
    apply ae_reference_of_prefix Q
    intro t
    have hs := scaledReadings α v N h M hlim t.val t.property
    rw [← hmap t, hi.ae_map_iff] at hs
    exact hs
  let R (c : ℕ+) (y : Q.phase c) : PositiveRecord k :=
    ⟨reverseDilation hk α c y.val.val, reverse_mem_positiveTime w c y.val⟩
  let : StandardBorelSpace (PositiveRecord k) := OrdinaryV89.CodingModel.standardBorel Q
  let inv (c : ℕ+) : Q.DilationInverse c := by
    refine makeInverse Q c (hdiv c) (hLaw c) (R c) ?_ ?_
    · let j : Q.phase c → OrdinaryV89.AffineInverseReadingsSpec.divisibilityLocus (k := k) c :=
        fun y => ⟨y.val.val, y.property⟩
      have hj : Measurable j := (hi.measurable.comp measurable_subtype_coe).subtype_mk
      exact ((OrdinaryV89.AffineInverseReadings.reverseDilation_regularity w c).2.comp hj).subtype_mk
    · exact hread.mono fun y hy => Subtype.ext (reverse_dilate_of_readings w c y.val
        (fun j a b => hy j a c b))
  let P : PrefixModel (PositiveRecord k) :=
    { toPrefixData := Q, dilationInverse := inv, dilation_law := hLaw }
  refine ⟨P, hmap, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl,
    fun _ _ => rfl, model_nonsingular P, ?_⟩
  refine hread.mono fun y hy => ⟨hy, fun j c => ?_⟩
  change (y.val.2.2.2 j (1 * c) 0 : ℂ) = y.val.2.2.2 j 1 0
  exact congrArg Subtype.val (by simpa using hy j 1 c 0)


end

end ComplexShiftLimits.Companion.ArrayDivision
