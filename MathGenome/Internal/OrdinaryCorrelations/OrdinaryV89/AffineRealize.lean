import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRealize
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingModel
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineWeak
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineActions
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineInverseReadings
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal BoundedContinuousFunction BigOperators

namespace OrdinaryV89.AffineRealize

open AffineRecords AffineModelSpec CodingModelSpec AffineRealizeSpec

noncomputable section

private theorem ae_reference_of_prefix {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω)
    {p : Ω → Prop} (h : ∀ t, ∀ᵐ x ∂P.M t, p x) :
    ∀ᵐ x ∂P.reference, p x :=
  Measure.ae_sum_iff.mpr fun _ => Measure.ae_smul_measure (h _) _

/-- A measurable lift of a dilation to its zero residue class carries the law
to a measure equivalent to the restricted prefix law on that class. -/
private theorem phase_comap_ac {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω)
    (c : ℕ+) (hD : ∀ x, P.D c x ∈ P.phase c)
    (hLaw : ∀ t, (P.M t).map (P.D c) = cond (P.M (scaleCutoff c t)) (P.phase c))
    (s : Cutoff) :
    ∃ t : Cutoff, (P.M s).comap (Subtype.val : P.phase c → Ω) ≪
      (P.M t).map (fun x => (⟨P.D c x, hD x⟩ : P.phase c)) := by
  let t : Cutoff := ⟨s.val / (c : ℝ), div_pos s.property (Nat.cast_pos.mpr c.property)⟩
  have hts : scaleCutoff c t = s := by
    apply Subtype.ext
    change (c : ℝ) * (s.val / (c : ℝ)) = s.val
    field_simp
  let E := P.phase c
  let i : E → Ω := Subtype.val
  let D' : Ω → E := fun x => ⟨P.D c x, hD x⟩
  have hm : Measurable D' := (P.measurable_D c).subtype_mk
  have hi := MeasurableEmbedding.subtype_coe (CodingModel.measurable_phase P c)
  have he : ((P.M t).map D').map i = ((P.M s) E)⁻¹ • (P.M s).restrict E := by
    rw [Measure.map_map hi.measurable hm]
    change (P.M t).map (P.D c) = _
    simpa only [hts, ProbabilityTheory.cond] using hLaw t
  have hmass : ((P.M s) E)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ne_of_lt (by
      let := P.probability s
      exact measure_lt_top _ _))
  have he' : (P.M t).map D' = ((P.M s) E)⁻¹ • (P.M s).comap i := by
    apply hi.map_injective
    rwa [Measure.map_smul _ hi.measurable.aemeasurable,
      map_comap_subtype_coe (CodingModel.measurable_phase P c)]
  exact ⟨t, he' ▸ Measure.absolutelyContinuous_smul hmass⟩

private def makeInverse {Ω : Type*} [MeasurableSpace Ω] [MeasurableEq Ω] (P : PrefixData Ω)
    (c : ℕ+) (hD : ∀ x, P.D c x ∈ P.phase c)
    (hLaw : ∀ t, (P.M t).map (P.D c) = cond (P.M (scaleCutoff c t)) (P.phase c))
    (R : P.phase c → Ω) (hm : Measurable R)
    (hleft : ∀ᵐ x ∂P.reference, R ⟨P.D c x, hD x⟩ = x) : P.DilationInverse c where
  R := R
  measurable_R := hm
  left_inverse := hleft.mono fun x hx => ⟨hD x, hx⟩
  right_inverse := by
    rw [ae_restrict_iff' (CodingModel.measurable_phase P c)]
    apply ae_reference_of_prefix P
    intro s
    rw [← ae_restrict_iff' (CodingModel.measurable_phase P c)]
    apply (ae_restrict_iff_subtype (CodingModel.measurable_phase P c)).mpr
    obtain ⟨t, ht⟩ := phase_comap_ac P c hD hLaw s
    apply ht.ae_le
    have hloc : ∀ᵐ x ∂P.M t, R ⟨P.D c x, hD x⟩ = x := (CodingModel.prefix_absolutelyContinuous P t).ae_le hleft
    have hmeas : Measurable (fun x => (⟨P.D c x, hD x⟩ : P.phase c)) :=
      (P.measurable_D c).subtype_mk
    have heq : ∀ᵐ y ∂(P.M t).map (fun x => (⟨P.D c x, hD x⟩ : P.phase c)),
        P.D c (R y) = y.val := by
      apply (ae_map_iff hmeas.aemeasurable (measurableSet_eq_fun
        ((P.measurable_D c).comp hm) measurable_subtype_coe)).mpr
      exact hloc.mono fun x hx => congrArg (P.D c) hx
    exact heq.mono fun y hy _ => hy

variable {k : ℕ}

private theorem measurable_time : Measurable (time : Record k → ℝ) :=
  (measurable_subtype_coe.comp measurable_fst).div
    (measurable_const.sub (measurable_subtype_coe.comp measurable_fst))

private def recordPresentation : BorelPresentation (PositiveRecord k) where
  ambient := Record k
  metric := TopologicalSpace.metrizableSpaceMetric _
  compact := inferInstance
  carrier := positiveTime
  carrier_borel := by
    rw [← BorelSpace.measurable_eq (α := Record k)]
    exact positiveTime_measurable
  equiv := by
    have h := BorelSpace.measurable_eq (α := Record k)
    refine @MeasurableEquiv.cast (PositiveRecord k) (PositiveRecord k)
      (MeasurableSpace.comap Subtype.val (inferInstance : MeasurableSpace (Record k)))
      (MeasurableSpace.comap Subtype.val (borel (Record k))) rfl ?_
    exact heq_of_eq (congrArg (MeasurableSpace.comap Subtype.val) h)

private def positiveShift : PositiveRecord k ≃ᵐ PositiveRecord k where
  toFun y := ⟨shift y.val, y.property⟩
  invFun y := ⟨shiftBy (-1) y.val, y.property⟩
  left_inv y := Subtype.ext ((AffineActions.shiftCoordinates k).1 y.val)
  right_inv y := Subtype.ext ((AffineActions.shiftCoordinates k).2.1 y.val)
  measurable_toFun := ((AffineActions.continuousActions.1 k 1).measurable.comp
    measurable_subtype_coe).subtype_mk
  measurable_invFun := ((AffineActions.continuousActions.1 k (-1)).measurable.comp
    measurable_subtype_coe).subtype_mk

private def positiveDilation (v : Factors k) (c : ℕ+) (y : PositiveRecord k) :
    PositiveRecord k :=
  ⟨dilate v c y.val, ((AffineActions.dilationCoordinates v).2.2.2 c y.val y.property).1⟩

private theorem measurable_positiveDilation (v : Factors k) (c : ℕ+) :
    Measurable (positiveDilation v c) :=
  (((AffineActions.continuousActions.2 v c).measurable).comp measurable_subtype_coe).subtype_mk

private theorem positiveShift_iterate (n : ℕ) (x : PositiveRecord k) :
    ((positiveShift : PositiveRecord k → PositiveRecord k)^[n] x).val =
      shift^[n] x.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

private theorem reverse_mem_positiveTime (v : Factors k) (c : ℕ+) (y : PositiveRecord k) :
    reverseDilation v c y.val ∈ positiveTime := by
  let r : ℝ := (c : ℝ)⁻¹
  have hr : 0 < r := inv_pos.mpr (Nat.cast_pos.mpr c.property)
  have hy := y.property
  have hd : 0 < 1 - (y.val.1 : ℝ) + r * (y.val.1 : ℝ) :=
    add_pos (sub_pos.mpr hy.2) (mul_pos hr hy.1)
  change 0 < r * (y.val.1 : ℝ) / (1 - (y.val.1 : ℝ) + r * (y.val.1 : ℝ)) ∧
    r * (y.val.1 : ℝ) / (1 - (y.val.1 : ℝ) + r * (y.val.1 : ℝ)) < 1
  exact ⟨div_pos (mul_pos hr hy.1) hd, (div_lt_one hd).mpr (by linarith [hy.2])⟩

private theorem cond_eq_of_restrict {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure ν] {E : Set Ω} {r : ℝ≥0∞}
    (hE : MeasurableSet E) (hr : r ≠ 0) (hrt : r ≠ ∞)
    (h : μ.restrict E = r • ν) : cond μ E = ν := by
  have hm : μ E = r := by
    simpa [Measure.restrict_apply' hE] using congrArg (fun μ : Measure Ω => μ univ) h
  rw [ProbabilityTheory.cond, h, hm, smul_smul, ENNReal.inv_mul_cancel hr hrt, one_smul]

theorem realization : realizationStatement := by
  intro k v N hN hNtop
  obtain ⟨φ, L, hφ, hL, hrestrict, _⟩ := AffineWeak.weakLimits v N hN hNtop
  let ν : Cutoff → ProbabilityMeasure (PositiveRecord k) := fun t =>
    (AffineWeak.positiveRecord_law t.property (L t.val) (hL t.val t.property).2.1).choose
  have hν (t : Cutoff) := (AffineWeak.positiveRecord_law t.property (L t.val)
    (hL t.val t.property).2.1).choose_spec
  let M : Cutoff → Measure (PositiveRecord k) := fun t => ν t
  let i : PositiveRecord k → Record k := Subtype.val
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe positiveTime_measurable
  have hmap (t : Cutoff) : (M t).map i = (L t.val : Measure (Record k)) := (hν t).1
  have hprob (t : Cutoff) : IsProbabilityMeasure (M t) := inferInstanceAs
    (IsProbabilityMeasure (ν t : Measure (PositiveRecord k)))
  have huniform (t : Cutoff) : IsProbabilityMeasure (uniformPrefix t) := by
    apply cond_isProbabilityMeasure_of_finite <;>
      simp [Real.volume_Ioc, t.property]
  have hlim : AffineActionsSpec.HasPrefixLimits v (fun l => (N (φ l) : ℝ)) L :=
    ⟨fun l => Nat.cast_pos.mpr (hN _),
      tendsto_natCast_atTop_atTop.comp (hNtop.comp hφ.tendsto_atTop),
      fun t ht f hf => (hL t ht).1 (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)⟩
  let g : PositiveRecord k → ℝ × ProfiniteInt × Phases k :=
    fun y => (time y.val, y.val.2.1, y.val.2.2.1)
  have hg : Measurable g := (measurable_time.comp hi.measurable).prodMk
    ((measurable_snd.fst.prodMk measurable_snd.snd.fst).comp hi.measurable)
  have hjoint (t : Cutoff) :
      (M t).map g = (uniformPrefix t).prod (ProfiniteInt.haar.prod (phaseLaw k)) := (hν t).2
  have hhaar (t : ℝ) (ht : 0 < t) :
      (L t : Measure (Record k)).map (fun y => y.2.1) = ProfiniteInt.haar := by
    let T : Cutoff := ⟨t, ht⟩
    have := huniform T
    rw [← hmap T, Measure.map_map measurable_snd.fst hi.measurable]
    change (M T).map ((Prod.fst ∘ Prod.snd) ∘ g) = _
    rw [← Measure.map_map (measurable_fst.comp measurable_snd) hg, hjoint,
      ← Measure.map_map measurable_fst measurable_snd]
    simp
  let P : PrefixData (PositiveRecord k) :=
    { borelPresentation := ⟨recordPresentation⟩
      u := time ∘ i
      measurable_u := measurable_time.comp hi.measurable
      z := fun x => x.val.2.1
      measurable_z := measurable_snd.fst.comp hi.measurable
      M := M
      probability := hprob
      joint_law := by
        intro t
        let q : ℝ × ProfiniteInt × Phases k → ℝ × ProfiniteInt := Prod.map id Prod.fst
        change (M t).map (q ∘ g) = _
        rw [← Measure.map_map (measurable_id.prodMap measurable_fst) hg, hjoint,
          ← Measure.map_prod_map _ _ measurable_id measurable_fst]
        simp
      consistency := by
        intro s t hst
        let E : Set (PositiveRecord k) := {x | time x.val ≤ s.val}
        let F := AffineWeakSpec.cutoff (k := k) s.val
        have hF : MeasurableSet F := isClosed_Iic.preimage continuous_fst |>.measurableSet
        have hE : i ⁻¹' F = E :=
          Set.ext fun x => AffineWeak.mem_cutoff_iff s.property x.val x.property
        have heq : (M t).restrict E = ENNReal.ofReal (s.val / t.val) • M s := by
          apply hi.map_injective
          rw [← hE, ← Measure.restrict_map hi.measurable hF, Measure.map_smul _ hi.measurable.aemeasurable,
            hmap t, hmap s]
          exact hrestrict s.val t.val s.property hst.le
        let := hprob s
        exact (cond_eq_of_restrict (hE ▸ hi.measurable hF)
          ((ENNReal.ofReal_pos.mpr (div_pos s.property t.property)).ne') ENNReal.ofReal_ne_top heq).symm
      S := positiveShift
      shift_preserves := by
        intro t
        refine ⟨positiveShift.measurable, hi.map_injective ?_⟩
        rw [Measure.map_map hi.measurable positiveShift.measurable]
        change (M t).map (shift ∘ i) = _
        have hshift : Measurable (shift : Record k → Record k) :=
          (AffineActions.continuousActions.1 k 1).measurable
        rw [← Measure.map_map hshift hi.measurable,
          hmap t, AffineActions.shiftPreserves v _ L hlim t.val t.property]
      shift_u := fun x => (AffineActions.shiftCoordinates k).2.2 x.val |>.2.1
      shift_z := fun x => (AffineActions.shiftCoordinates k).2.2 x.val |>.2.2.1
      D := positiveDilation v
      measurable_D := measurable_positiveDilation v
      dilate_u := fun c x =>
        ((AffineActions.dilationCoordinates v).2.2.2 c x.val x.property).2.1
      dilate_z := fun c x =>
        ((AffineActions.dilationCoordinates v).2.2.2 c x.val x.property).2.2
      dilate_one := funext fun x => Subtype.ext
        (congrFun (AffineActions.dilationCoordinates v).1 x.val)
      dilate_mul := fun c d => funext fun x => Subtype.ext
        (congrFun ((AffineActions.dilationCoordinates v).2.1 c d) x.val)
      dilate_shift := fun c => funext fun x => Subtype.ext (by
        change dilate v c (shift x.val) =
          ((positiveShift : PositiveRecord k → PositiveRecord k)^[(c : ℕ)]
            (positiveDilation v c x)).val
        rw [positiveShift_iterate]
        exact congrFun ((AffineActions.dilationCoordinates v).2.2.1 c) x.val) }
  have hdiv (c : ℕ+) (x : PositiveRecord k) : P.D c x ∈ P.phase c :=
    AffineInverseReadings.dilate_mem_divisibility (v := v) c x.val
  have hLaw (c : ℕ+) (t : Cutoff) : (P.M t).map (P.D c) =
      cond (P.M (scaleCutoff c t)) (P.phase c) := by
    have heq : (P.M t).map (P.D c) =
        (c : ℝ≥0∞) • (P.M (scaleCutoff c t)).restrict (P.phase c) := by
      apply hi.map_injective
      have hF : MeasurableSet (AffineActionsSpec.divisible (k := k) c) := by
        let : NeZero (c : ℕ) := ⟨c.property.ne'⟩
        exact ((ProfiniteInt.continuous_residue c.val).measurable.comp measurable_snd.fst)
          (measurableSet_singleton (0 : ZMod c.val))
      change ((M t).map (positiveDilation v c)).map i =
        ((c : ℝ≥0∞) • (M (scaleCutoff c t)).restrict
          (i ⁻¹' AffineActionsSpec.divisible c)).map i
      rw [Measure.map_map hi.measurable (P.measurable_D c),
        Measure.map_smul _ hi.measurable.aemeasurable,
        ← Measure.restrict_map hi.measurable hF]
      change (M t).map (dilate v c ∘ i) = _
      rw [← Measure.map_map (AffineActions.continuousActions.2 v c).measurable hi.measurable,
        hmap t, hmap (scaleCutoff c t)]
      exact AffineActions.dilationLaw v _ L hlim hhaar t.val c t.property
    let : IsProbabilityMeasure ((P.M t).map (P.D c)) := by
      let := P.probability t
      exact (Measure.isProbabilityMeasure_map_iff (P.measurable_D c).aemeasurable).mpr (P.probability t)
    exact (cond_eq_of_restrict (CodingModel.measurable_phase P c) (by simp)
      (by simp) (by
        rw [heq, smul_smul, ENNReal.inv_mul_cancel (by exact_mod_cast c.property.ne')
          (by simp), one_smul] :
        (P.M (scaleCutoff c t)).restrict (P.phase c) =
          (c : ℝ≥0∞)⁻¹ • (P.M t).map (P.D c))).symm
  let : StandardBorelSpace (PositiveRecord k) := CodingModel.standardBorel P
  let hInv (c : ℕ+) : P.DilationInverse c := by
    let R : P.phase c → PositiveRecord k := fun y =>
      ⟨reverseDilation v c y.val.val, reverse_mem_positiveTime v c y.val⟩
    refine makeInverse P c (hdiv c) (hLaw c) R ?_ ?_
    · let j : P.phase c → AffineInverseReadingsSpec.divisibilityLocus (k := k) c :=
        fun y => ⟨y.val.val, y.property⟩
      have hj : Measurable j := (hi.measurable.comp measurable_subtype_coe).subtype_mk
      exact ((AffineInverseReadings.reverseDilation_regularity v c).2.comp hj).subtype_mk
    · apply ae_reference_of_prefix P
      intro t
      have h := AffineInverseReadings.ae_reverseDilation v _ t.val (L t.val)
        t.property hlim.2.1 (hlim.2.2 t.val t.property)
      rw [← hmap t, hi.ae_map_iff] at h
      exact h.mono fun y hy => Subtype.ext (hy c)
  let A : Model v :=
    { prefixModel := { toPrefixData := P, dilationInverse := hInv, dilation_law := hLaw }
      time_eq := fun _ => rfl
      residue_eq := fun _ => rfl
      shift_eq := fun _ => rfl
      dilate_eq := fun _ _ => rfl
      readings_ae := by
        apply ae_reference_of_prefix P
        intro t
        have h := AffineInverseReadings.ae_readings v _ t.val (L t.val)
          t.property hlim.2.1 (hlim.2.2 t.val t.property)
        rw [← hmap t, hi.ae_map_iff] at h
        exact h }
  refine ⟨φ, A, hφ, ⟨hlim.2.1, ?_⟩, hjoint⟩
  intro t f
  change Tendsto _ _ (𝓝 (∫ y, f y ∂(M t).map i))
  rw [hmap t]
  exact (hL t.val t.property).1 f

theorem ae_centralReading : centralReadingStatement := by
  intro k v A
  filter_upwards [A.readings_ae] with y hy
  intro j c
  rw [A.dilate_eq]
  change (y.val.2.2.2 j (1 * c) 0 : ℂ) = y.val.2.2.2 j 1 0
  exact congrArg Subtype.val (by simpa using hy.2 j 1 c 0)

theorem nonsingular : nonsingularStatement := by
  intro k v A
  let Q := A.prefixModel
  let P := Q.toPrefixData
  have hs : ∀ t, (P.M t).map P.S = P.M t :=
    fun t => (P.shift_preserves t).map_eq
  have hsi (t : Cutoff) : (P.M t).map P.S.symm = P.M t := by
    conv_lhs => rw [← hs t, Measure.map_map P.S.symm.measurable P.S.measurable]
    simp
  have lift_ac (f : PositiveRecord k → PositiveRecord k) (hf : Measurable f)
      (h : ∀ t, (P.M t).map f ≪ P.reference) :
      P.reference.map f ≪ P.reference := by
    unfold PrefixData.reference
    rw [Measure.map_sum hf.aemeasurable]
    apply Measure.absolutelyContinuous_sum_left
    intro j
    rw [Measure.map_smul _ hf.aemeasurable]
    exact (h _).smul_left _
  refine ⟨lift_ac _ P.S.measurable (fun t => by rw [hs t]; exact CodingModel.prefix_absolutelyContinuous P t),
    lift_ac _ P.S.symm.measurable (fun t => by rw [hsi t]; exact CodingModel.prefix_absolutelyContinuous P t), ?_⟩
  intro c
  refine ⟨lift_ac _ (P.measurable_D c) (fun t => ?_), ?_⟩
  · rw [Q.dilation_law c t, ProbabilityTheory.cond]
    exact (Measure.restrict_le_self.absolutelyContinuous.trans
      (CodingModel.prefix_absolutelyContinuous P _)).smul_left _
  · let R := (Q.dilationInverse c).R
    have hm : Measurable R := (Q.dilationInverse c).measurable_R
    have hd (x : PositiveRecord k) : P.D c x ∈ P.phase c := by
      change ProfiniteInt.Divides (c : ℕ) _
      rw [A.residue_eq, A.dilate_eq]
      exact AffineInverseReadings.dilate_mem_divisibility (v := v) c x.val
    let D' : PositiveRecord k → P.phase c := fun x => ⟨P.D c x, hd x⟩
    have hdm : Measurable D' := (P.measurable_D c).subtype_mk
    have he (t : Cutoff) : ((P.M t).map D').map R = P.M t := by
      rw [Measure.map_map hm hdm]
      have hl : ∀ᵐ x ∂P.M t, ∃ h : P.D c x ∈ P.phase c, R ⟨P.D c x, h⟩ = x :=
        (CodingModel.prefix_absolutelyContinuous P t).ae_le (Q.dilationInverse c).left_inverse
      calc
        (P.M t).map (R ∘ D') = (P.M t).map id :=
          Measure.map_congr (hl.mono fun _ ⟨_, hx⟩ => hx)
        _ = _ := Measure.map_id
    have hc (s : Cutoff) :
        ((P.M s).comap (Subtype.val : P.phase c → PositiveRecord k)).map R ≪
          P.reference := by
      obtain ⟨t, ht⟩ := phase_comap_ac P c hd (Q.dilation_law c) s
      have hmap := ht.map hm
      change ((P.M s).comap Subtype.val).map R ≪ ((P.M t).map D').map R at hmap
      rw [he t] at hmap
      exact hmap.trans (CodingModel.prefix_absolutelyContinuous P t)
    apply Measure.AbsolutelyContinuous.mk
    intro B hB hnull
    rw [Measure.map_apply hm hB]
    have hrestrict : ∀ᵐ y ∂P.reference.restrict (P.phase c),
        ∀ hy : y ∈ P.phase c, R ⟨y, hy⟩ ∉ B := by
      rw [ae_restrict_iff' (CodingModel.measurable_phase P c)]
      apply ae_reference_of_prefix P
      intro s
      rw [← ae_restrict_iff' (CodingModel.measurable_phase P c)]
      apply (ae_restrict_iff_subtype (CodingModel.measurable_phase P c)).mpr
      have h := hc s hnull
      rw [Measure.map_apply hm hB] at h
      have hz : ∀ᵐ y ∂(P.M s).comap (Subtype.val : P.phase c → PositiveRecord k),
          R y ∉ B :=
        ae_iff.mpr (by
          change (Measure.comap Subtype.val (P.M s)) {y | ¬ R y ∉ B} = 0
          simp only [not_not]
          exact h)
      exact hz.mono fun y hy _ => hy
    have hz : ∀ᵐ y ∂P.reference.comap (Subtype.val : P.phase c → PositiveRecord k),
        R y ∉ B :=
      ((ae_restrict_iff_subtype (CodingModel.measurable_phase P c)).mp hrestrict).mono
        fun y hy => hy y.property
    change (Measure.comap Subtype.val P.reference) {y | R y ∈ B} = 0
    simpa only [Set.notMem_ofPred_iff, not_not] using ae_iff.mp hz

open private shiftBy_add shiftBy_zero from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineActions

private theorem iterate_shiftBy
    (T : PositiveRecord k → PositiveRecord k) (i : ℤ)
    (hT : ∀ y, (T y).val = shiftBy i y.val) (n : ℕ) (y : PositiveRecord k) :
    (T^[n] y).val = shiftBy ((n : ℤ) * i) y.val := by
  induction n with
  | zero => simp [shiftBy_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', hT, ih, shiftBy_add]
    have he : i + (n : ℤ) * i = (↑(n + 1) : ℤ) * i := by push_cast; ring
    rw [he]

theorem shiftedReading_iterates : shiftedReadingStatement := by
  intro k v A j n y
  let S := A.prefixModel.S
  have hS (x : PositiveRecord k) : (S x).val = shiftBy 1 x.val := A.shift_eq x
  have hSi (x : PositiveRecord k) : (S.symm x).val = shiftBy (-1) x.val := by
    calc
      (S.symm x).val = shiftBy (-1) (shift (S.symm x).val) :=
        ((AffineActions.shiftCoordinates k).1 (S.symm x).val).symm
      _ = shiftBy (-1) x.val := by
        change shiftBy (-1) (shiftBy 1 (S.symm x).val) = shiftBy (-1) x.val
        rw [← hS, S.apply_symm_apply]
  change _ = centralReading j ((S : PositiveRecord k → PositiveRecord k)^[n] y).val ∧
    _ = centralReading j ((S.symm : PositiveRecord k → PositiveRecord k)^[n] y).val
  constructor
  · rw [iterate_shiftBy _ 1 hS, mul_one]
    simp [centralReading, shiftedReading, shiftBy]
  · rw [iterate_shiftBy _ (-1) hSi, mul_neg_one]
    simp [centralReading, shiftedReading, shiftBy]

open private integral_finiteLaw from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineActions

private theorem real_test_at_original_cutoff
    (v : Factors k) (d : CorrelationData k) (N : ℕ) (F : ℂ →L[ℝ] ℝ) :
    (∫ y, F (shiftedObservable d.weight d.period d.shifts y)
      ∂finiteLaw v (N : ℝ) (1 / 4)) =
      F (shiftedAverage v d.weight d.period d.shifts (N : ℝ)) := by
  have hc := continuous_shiftedObservable d.weight d.period d.shifts
  change (∫ y, (F ∘ shiftedObservable d.weight d.period d.shifts) y ∂_) = _
  rw [integral_finiteLaw v _ _ _ (F.continuous.comp hc)]
  simp only [Function.comp_apply]
  have hcut : (4 : ℝ) * (1 / 4) * (N : ℝ) = N := by ring
  have hs (n : ℕ) (ζ : Phases k) :=
    shiftedObservable_sample v d.weight d.period d.shifts (N : ℝ) n ζ
  simp only [hcut, Nat.floor_natCast, hs, integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_smul]
  rw [shiftedAverage, prefixAverage, div_eq_inv_mul]
  rw [← Complex.ofReal_inv, ← Complex.real_smul]
  rw [map_smul, map_sum, smul_eq_mul]

theorem correlation_eq : correlationStatement := by
  intro k v A d N φ γ hN hφ hreal hγ
  let t : Cutoff := ⟨1 / 4, by norm_num⟩
  let f := shiftedObservable d.weight d.period d.shifts
  have hf : Continuous f := continuous_shiftedObservable d.weight d.period d.shifts
  have hCorr : correlation A d = ∫ y, f y ∂compactLaw A t := by
    unfold correlation PrefixData.expectation compactLaw
    rw [integral_map measurable_subtype_coe.aemeasurable hf.measurable.aestronglyMeasurable]
  have heq (F : ℂ →L[ℝ] ℝ) : F (correlation A d) = F γ := by
    let H : Record k →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨F ∘ f, F.continuous.comp hf⟩
    have h₁ := hreal.2 t H
    have h₂ := F.continuous.continuousAt.tendsto.comp (hγ.comp hφ.tendsto_atTop)
    have hlim := tendsto_nhds_unique h₁ (h₂.congr fun l => by
      change F (prefixAverage _ _) =
        ∫ y, F (f y) ∂finiteLaw v (N (φ l) : ℝ) (1 / 4)
      rw [real_test_at_original_cutoff, shiftedAverage_eq_prefixAverage _ _ _ _ _ d.periodic])
    change (∫ y, F (f y) ∂compactLaw A t) = F γ at hlim
    have := A.prefixModel.probability t
    have : IsProbabilityMeasure (compactLaw A t) :=
      (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr
        (A.prefixModel.probability t)
    rw [F.integral_comp_comm (hf.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace f))] at hlim
    rwa [hCorr]
  apply Complex.ext
  · exact heq (RCLike.reCLM (K := ℂ))
  · exact heq (RCLike.imCLM (K := ℂ))

end

end OrdinaryV89.AffineRealize
