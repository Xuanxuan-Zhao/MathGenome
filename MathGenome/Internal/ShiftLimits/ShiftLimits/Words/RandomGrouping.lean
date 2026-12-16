import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.Grouping
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcConcavity
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.RandomGrouping
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Analysis.Convex.Integral

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ShiftLimits

noncomputable section

private def groupingSeed : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Ico 0 1), ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; norm_num⟩⟩

private theorem finiteSampler {X : Type*} [MeasurableSpace X] {n : ℕ}
    (d : Fin n) (p : Fin n → X → ℝ) (hp : ∀ i, Measurable (p i))
    (hn : ∀ i x, 0 ≤ p i x) :
    ∃ q : X × ℝ → Fin n, Measurable q ∧
      ∀ x, (∑ i, p i x) = 1 → ∀ i,
        (groupingSeed : Measure ℝ) ((fun u => q (x, u)) ⁻¹' {i}) = ENNReal.ofReal (p i x) := by
  classical
  let w (x : X) (j : ℕ) := if h : j < n then p ⟨j, h⟩ x else 0
  let b (x : X) (j : ℕ) := ∑ k ∈ Finset.range j, w x k
  have hstep (x : X) (j : ℕ) : b x (j + 1) = b x j + w x j :=
    Finset.sum_range_succ _ _
  have hbmono (x : X) : Monotone (b x) := monotone_nat_of_le_succ fun j => by
    rw [hstep]
    exact le_add_of_nonneg_right (by unfold w; split <;> simp [hn])
  have hbzero (x : X) : b x 0 = 0 := by simp [b]
  have hbn (x : X) : b x n = ∑ i, p i x := by
    change (∑ k ∈ Finset.range n, w x k) = _
    rw [← Fin.sum_univ_eq_sum_range (w x)]
    exact Finset.sum_congr rfl fun i _ => dite_eq_left i.isLt
  let A (i : Fin n) : Set (X × ℝ) :=
    {z | z.2 ∈ Ico (b z.1 i.val) (b z.1 (i.val + 1))}
  have hA (i : Fin n) : MeasurableSet (A i) := by
    have hmb (j : ℕ) : Measurable (fun x => b x j) := by
      apply Finset.measurable_sum
      intro k _
      by_cases hk : k < n
      · simpa [w, hk] using hp ⟨k, hk⟩
      · simp [w, hk]
    exact (measurableSet_le ((hmb _).comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd ((hmb _).comp measurable_fst))
  have hunique {z : X × ℝ} {i j : Fin n} (hi : z ∈ A i) (hj : z ∈ A j) : i = j := by
    change b z.1 i.val ≤ z.2 ∧ z.2 < b z.1 (i.val + 1) at hi
    change b z.1 j.val ≤ z.2 ∧ z.2 < b z.1 (j.val + 1) at hj
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · exact (not_lt_of_ge ((hbmono z.1 hij).trans hj.1) hi.2).elim
    · exact Fin.ext hij
    · exact (not_lt_of_ge ((hbmono z.1 hij).trans hi.1) hj.2).elim
  let q (z : X × ℝ) := if h : ∃ i, z ∈ A i then h.choose else d
  have hq {z : X × ℝ} {i : Fin n} (hi : z ∈ A i) : q z = i := by
    have h : ∃ j, z ∈ A j := ⟨i, hi⟩
    exact (dite_eq_left h).trans (hunique h.choose_spec hi)
  have hqm : Measurable q := by
    apply measurable_to_countable'
    intro i
    have he : {z | q z = i} =
        A i ∪ ((⋃ j, A j)ᶜ ∩ {z | d = i}) := by
      ext z
      by_cases h : ∃ j, z ∈ A j
      · constructor
        · intro hz
          have heq : h.choose = i := (hq h.choose_spec).symm.trans hz
          exact Or.inl (heq ▸ h.choose_spec)
        · rintro (hz | hz)
          · exact hq hz
          · exact (hz.1 (mem_iUnion.mpr h)).elim
      · have hmem : z ∉ ⋃ j, A j := fun hz => h (mem_iUnion.mp hz)
        have hi : z ∉ A i := fun hz => h ⟨i, hz⟩
        simp [q, hi, not_exists.mp h]
    change MeasurableSet {z | q z = i}
    rw [he]
    refine (hA i).union ((MeasurableSet.iUnion hA).compl.inter ?_)
    by_cases h : d = i <;> simp [h]
  refine ⟨q, hqm, ?_⟩
  intro x hx i
  have hb1 : b x n = 1 := (hbn x).trans hx
  have hcover (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) : ∃ i, (x, u) ∈ A i := by
    have hex : ∃ j, u < b x j := ⟨n, by simpa [hb1] using hu.2⟩
    have hj := Nat.find_spec hex
    have hjn : Nat.find hex ≤ n := Nat.find_min' hex (show u < b x n by simpa [hb1] using hu.2)
    have hj0 : Nat.find hex ≠ 0 := by
      intro he
      rw [he, hbzero] at hj
      exact (not_lt_of_ge hu.1) hj
    let k := Nat.find hex - 1
    have hk : k + 1 = Nat.find hex := by dsimp [k]; omega
    have hkn : k < n := by omega
    refine ⟨⟨k, hkn⟩, ?_⟩
    change b x k ≤ u ∧ u < b x (k + 1)
    exact ⟨le_of_not_gt (Nat.find_min hex (by omega)), hk ▸ hj⟩
  have hfiber : (fun u => q (x, u)) ⁻¹' {i} ∩ Ico (0 : ℝ) 1 =
      Ico (b x i.val) (b x (i.val + 1)) := by
    ext u
    constructor
    · rintro ⟨hu, huv⟩
      obtain ⟨j, hj⟩ := hcover u huv
      have he : j = i := (hq hj).symm.trans hu
      exact he ▸ hj
    · intro hu
      refine ⟨hq (z := (x, u)) hu, ?_, ?_⟩
      · exact ((hbzero x).ge.trans (hbmono x (Nat.zero_le _))).trans hu.1
      · exact hu.2.trans_le ((hbmono x i.isLt).trans_eq hb1)
  change volume.restrict (Ico 0 1) _ = _
  rw [Measure.restrict_apply' measurableSet_Ico, hfiber, Real.volume_Ico, hstep,
    add_sub_cancel_left]
  rw [show w x i.val = p i x from dite_eq_left i.isLt]

private theorem measure_eq_of_supported_finset {Y : Type*} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {μ ν : Measure Y} (s : Finset Y)
    (hμ : μ (s : Set Y)ᶜ = 0) (hν : ν (s : Set Y)ᶜ = 0)
    (hatom : ∀ y ∈ s, μ {y} = ν {y}) : μ = ν := by
  classical
  ext t _
  let r := s.filter fun y => y ∈ t
  have hr : (r : Set Y) = t ∩ (s : Set Y) := by ext y; simp [r, and_comm]
  have hsub : (r : Set Y) ⊆ t := hr ▸ inter_subset_left
  have hdiff : t \ (r : Set Y) ⊆ (s : Set Y)ᶜ := by
    rw [hr]
    intro y hy hys
    exact hy.2 ⟨hy.1, hys⟩
  rw [← measure_eq_measure_of_null_sdiff hsub (measure_mono_null hdiff hμ),
    ← measure_eq_measure_of_null_sdiff hsub (measure_mono_null hdiff hν),
    ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun y hy => hatom y (Finset.mem_filter.mp hy).1

/-- Realize a randomized finite assignment with one independent uniform seed. -/
private theorem realizeGrouping {m : ℕ} {W : ProbabilityMeasure (CircleWord m)}
    (Γ : RandomizedGrouping W) :
    ∃ (s : Finset (CircleWord m)) (c : CircleWord m × ℝ → CircleWord m),
      Measurable c ∧ (∀ z, c z ∈ s) ∧
      (Γ.val.map Prod.snd : Measure (CircleWord m)) (s : Set (CircleWord m)) = 1 ∧
      ((W : Measure (CircleWord m)).prod (groupingSeed : Measure ℝ)).map
        (fun z => (z.1, c z)) = (Γ.val : Measure (CircleWord m × CircleWord m)) := by
  classical
  let ρ : Measure (CircleWord m × CircleWord m) := Γ.val
  let K := ρ.condKernel
  obtain ⟨S, hS, hm⟩ := Γ.property.2
  let s := hS.toFinset
  have hsS : (s : Set (CircleWord m)) = S := hS.coe_toFinset
  have hmass : ρ.snd (s : Set (CircleWord m)) = 1 := by rw [hsS]; exact hm
  have hnonempty : s.Nonempty := by
    by_contra h
    have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he] at hmass
  let e := s.equivFin.symm
  let v (i : Fin s.card) : CircleWord m := e i
  have hv : ∀ i, v i ∈ s := fun i => (e i).property
  have hv_inj : Function.Injective v := fun _ _ h => e.injective (Subtype.ext h)
  have hfs : ρ.fst = (W : Measure (CircleWord m)) := congrArg Subtype.val Γ.property.1
  have hdis : (W : Measure (CircleWord m)) ⊗ₘ K = ρ := by
    rw [← hfs]
    exact Measure.disintegrate ρ ρ.condKernel
  have hnull : ρ.snd (s : Set (CircleWord m))ᶜ = 0 := by
    rw [measure_compl s.measurableSet (measure_ne_top _ _), hmass, measure_univ, tsub_self]
  have hk : ∀ᵐ x ∂(W : Measure (CircleWord m)), K x (s : Set (CircleWord m))ᶜ = 0 := by
    apply (lintegral_eq_zero_iff (K.measurable_coe s.measurableSet.compl)).mp
    rw [← setLIntegral_univ, ← Measure.compProd_apply_prod MeasurableSet.univ
      s.measurableSet.compl, hdis]
    simpa only [Measure.snd_apply s.measurableSet.compl, univ_prod] using hnull
  let p (i : Fin s.card) (x : CircleWord m) := (K x).real {v i}
  have hp : ∀ i, Measurable (p i) := fun i =>
    (K.measurable_coe (measurableSet_singleton (v i))).ennreal_toReal
  let d : Fin s.card := ⟨0, Finset.card_pos.mpr hnonempty⟩
  obtain ⟨q, hq, hqmass⟩ := finiteSampler d p hp (fun _ _ => measureReal_nonneg)
  let c := v ∘ q
  have hc : Measurable c := (measurable_of_countable v).comp hq
  refine ⟨s, c, hc, fun z => hv (q z), hmass, ?_⟩
  have hsection : ∀ᵐ x ∂(W : Measure (CircleWord m)),
      (groupingSeed : Measure ℝ).map (fun u => c (x, u)) = K x := by
    filter_upwards [hk] with x hx
    have hsum : ∑ i, p i x = 1 := by
      have hsprob : K x (s : Set (CircleWord m)) = 1 := by
        have h := measure_add_measure_compl (μ := K x) s.measurableSet
        rw [hx, add_zero, measure_univ] at h
        exact h
      have hsumm : ∑ i, K x {v i} = 1 := by
        rw [← hsprob, ← sum_measure_singleton]
        exact (e.sum_comp (fun a : s => K x {a.val})).trans
          (Finset.sum_attach s (fun a => K x {a}))
      simp only [p, measureReal_def, ← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),
        hsumm, ENNReal.toReal_one]
    have hmc : Measurable (fun u => c (x, u)) := hc.comp measurable_prodMk_left
    refine measure_eq_of_supported_finset s ?_ hx ?_
    · rw [Measure.map_apply hmc s.measurableSet.compl]
      have he : (fun u => c (x, u)) ⁻¹' (s : Set (CircleWord m))ᶜ = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun u hu => hu (hv (q (x, u)))
      rw [he, measure_empty]
    · intro y hy
      let i := e.symm ⟨y, hy⟩
      have hi : v i = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
      rw [← hi, Measure.map_apply hmc (measurableSet_singleton _)]
      have he : (fun u => c (x, u)) ⁻¹' {v i} = (fun u => q (x, u)) ⁻¹' {i} := by
        ext u
        exact ⟨fun h => hv_inj h, fun h => congrArg v h⟩
      rw [he, hqmass x hsum i, show p i x = (K x {v i}).toReal from rfl,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hg : Measurable (fun z : CircleWord m × ℝ => (z.1, c z)) :=
    measurable_fst.prodMk hc
  ext t ht
  change _ = ρ t
  rw [Measure.map_apply hg ht, Measure.prod_apply (hg ht), ← hdis, Measure.compProd_apply ht]
  apply lintegral_congr_ae
  filter_upwards [hsection] with x hx
  have hcx : Measurable (fun u => c (x, u)) := hc.comp measurable_prodMk_left
  rw [← hx, Measure.map_apply hcx (measurable_prodMk_left ht)]
  rfl


private theorem measurable_groupingJointFamily {m : ℕ}
    (W : ProbabilityMeasure (CircleWord m)) {c : CircleWord m × ℝ → CircleWord m}
    (hc : Measurable c) (rules : ℝ → WordGrouping m)
    (hrules : ∀ u, (rules u).val = fun w => c (w, u)) :
    Measurable (fun u => groupingJointLaw W (rules u)) := by
  let g := fun z : CircleWord m × ℝ => (z.1, c z)
  have hg : Measurable g := measurable_fst.prodMk hc
  apply Measurable.subtype_mk
  have h := (Measure.measurable_map g hg).comp
    (Measurable.map_prodMk_right (μ := (W : Measure (CircleWord m))) (β := ℝ))
  convert h using 1
  funext u
  change (W : Measure (CircleWord m)).map (fun w => (w, (rules u).val w)) =
    ((W : Measure (CircleWord m)).map (fun w => (w, u))).map g
  rw [Measure.map_map hg measurable_prodMk_right, hrules]
  rfl

private theorem seeded_barycentre {m : ℕ}
    (W : ProbabilityMeasure (CircleWord m)) {c : CircleWord m × ℝ → CircleWord m}
    (hc : Measurable c) (rules : ℝ → WordGrouping m)
    (hrules : ∀ u, (rules u).val = fun w => c (w, u)) :
    (barycentre groupingSeed (fun u => groupingJointLaw W (rules u))
      (measurable_groupingJointFamily W hc rules hrules).aemeasurable :
        Measure (CircleWord m × CircleWord m)) =
      ((W : Measure (CircleWord m)).prod (groupingSeed : Measure ℝ)).map
        (fun z => (z.1, c z)) := by
  have hg : Measurable (fun z : CircleWord m × ℝ => (z.1, c z)) :=
    measurable_fst.prodMk hc
  ext t ht
  rw [barycentre_apply _ _ _ ht, Measure.map_apply hg ht, Measure.prod_apply_symm (hg ht)]
  congr 1
  funext u
  change (W : Measure (CircleWord m)).map (fun w => (w, (rules u).val w)) t = _
  have hgraph : Measurable (fun w => (w, (rules u).val w)) :=
    measurable_id.prodMk (rules u).property.1
  rw [Measure.map_apply hgraph ht, hrules]
  rfl

private theorem measurable_pooledResidual {m : ℕ} [NeZero m] :
    Measurable (@pooledResidual m _) := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro t ht
  let f := fun z : (CircleWord m × CircleWord m) × Fin m => z.1.1 z.2 * (z.1.2 z.2)⁻¹
  let U := uniformOn (univ : Set (Fin m))
  have hf : Measurable f := measurable_groupingResidual m
  have ht' := hf ht
  change Measurable (fun Γ : ProbabilityMeasure (CircleWord m × CircleWord m) =>
    ((Γ : Measure (CircleWord m × CircleWord m)).prod U).map f t)
  simp_rw [Measure.map_apply hf ht, Measure.prod_apply ht']
  exact (Measure.measurable_lintegral (measurable_measure_prodMk_left ht')).comp
    measurable_subtype_coe

private theorem pooledResidual_barycentre {m : ℕ} [NeZero m] {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (J : Ω → ProbabilityMeasure (CircleWord m × CircleWord m))
    (hJ : Measurable J) :
    pooledResidual (barycentre P J hJ.aemeasurable) =
      barycentre P (fun u => pooledResidual (J u))
        (measurable_pooledResidual.comp hJ).aemeasurable := by
  apply ProbabilityMeasure.toMeasure_injective
  ext t ht
  let f := fun z : (CircleWord m × CircleWord m) × Fin m => z.1.1 z.2 * (z.1.2 z.2)⁻¹
  let U := uniformOn (univ : Set (Fin m))
  have hf : Measurable f := measurable_groupingResidual m
  have ht' := hf ht
  rw [barycentre_apply _ _ _ ht]
  change ((barycentre P J hJ.aemeasurable :
    Measure (CircleWord m × CircleWord m)).prod U).map f t =
    ∫⁻ u, ((J u : Measure (CircleWord m × CircleWord m)).prod U).map f t ∂(P : Measure Ω)
  simp_rw [Measure.map_apply hf ht, Measure.prod_apply ht']
  exact Measure.lintegral_bind (measurable_subtype_coe.comp hJ).aemeasurable
    (measurable_measure_prodMk_left ht').aemeasurable

open private integrable_comp_of_ae_unitInterval from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.BinaryConcavity
open private integrable_arcEntropy_random from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcConcavity

private theorem groupingClassEntropy_jensen {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (J : Ω → ProbabilityMeasure (CircleWord m × CircleWord m))
    (hJ : Measurable J) (s : Finset (CircleWord m))
    (hs : ∀ u, ((J u).map Prod.snd : Measure (CircleWord m)) (s : Set (CircleWord m)) = 1)
    (hρs : ((barycentre P J hJ.aemeasurable).map Prod.snd : Measure (CircleWord m))
      (s : Set (CircleWord m)) = 1) :
    Integrable (fun u => groupingClassEntropy (J u)) (P : Measure Ω) ∧
      (∫ u, groupingClassEntropy (J u) ∂(P : Measure Ω)) ≤
        groupingClassEntropy (barycentre P J hJ.aemeasurable) := by
  let ρ := barycentre P J hJ.aemeasurable
  let p (y : CircleWord m) (u : Ω) :=
    ((J u : Measure (CircleWord m × CircleWord m)).real (Prod.snd ⁻¹' {y}))
  have hpm (y : CircleWord m) : Measurable (p y) :=
    ((Measure.measurable_coe (measurable_snd (measurableSet_singleton y))).comp
      (measurable_subtype_coe.comp hJ)).ennreal_toReal
  have hp (y : CircleWord m) :
      ∀ᵐ u ∂(P : Measure Ω), p y u ∈ Icc (0 : ℝ) 1 :=
    Filter.Eventually.of_forall fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩
  have hi (y : CircleWord m) :
      Integrable (fun u => Real.negMulLog (p y u)) (P : Measure Ω) :=
    integrable_comp_of_ae_unitInterval (hpm y).aemeasurable (hp y) Real.continuous_negMulLog
  have hpi (y : CircleWord m) : Integrable (p y) (P : Measure Ω) :=
    integrable_comp_of_ae_unitInterval (hpm y).aemeasurable (hp y) continuous_id
  have hclass (u : Ω) : groupingClassEntropy (J u) =
      (∑ y ∈ s, Real.negMulLog (p y u)) / Real.log 2 := by
    rw [groupingClassEntropy_eq_sum (J u) s (hs u)]
    simp only [measureReal_def, p, ProbabilityMeasure.map_apply' _ measurable_snd.aemeasurable
      (measurableSet_singleton _)]
  have hρclass : groupingClassEntropy ρ =
      (∑ y ∈ s, Real.negMulLog (∫ u, p y u ∂(P : Measure Ω))) / Real.log 2 := by
    rw [groupingClassEntropy_eq_sum ρ s hρs]
    apply congrArg (fun a : ℝ => a / Real.log 2)
    apply Finset.sum_congr rfl
    intro y _
    congr 1
    have hset : MeasurableSet ((Prod.snd : CircleWord m × CircleWord m → CircleWord m) ⁻¹' {y}) :=
      measurable_snd (measurableSet_singleton y)
    rw [measureReal_def, ProbabilityMeasure.map_apply' _ measurable_snd.aemeasurable
      (measurableSet_singleton _)]
    change ((barycentre P J hJ.aemeasurable : Measure (CircleWord m × CircleWord m))
      (Prod.snd ⁻¹' {y})).toReal = _
    rw [barycentre_apply _ _ _ hset]
    exact (integral_toReal
      (((Measure.measurable_coe hset).comp (measurable_subtype_coe.comp hJ)).aemeasurable)
      (Filter.Eventually.of_forall fun u =>
        measure_lt_top (J u : Measure (CircleWord m × CircleWord m)) _)).symm
  simp_rw [hclass]
  constructor
  · exact (integrable_finsetSum s fun y _ => hi y).div_const _
  · rw [integral_div, integral_finsetSum _ (fun y _ => hi y), hρclass]
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    apply Finset.sum_le_sum
    intro y _
    exact Real.concaveOn_negMulLog.le_map_integral Real.continuous_negMulLog.continuousOn
      isClosed_Ici ((hp y).mono fun _ hx => hx.1) (hpi y) (hi y)


private theorem groupingCost_nonneg {m : ℕ} [NeZero m] {α coefficient : ℝ}
    (hcoef : 0 ≤ coefficient) (Γ : ProbabilityMeasure (CircleWord m × CircleWord m)) :
    0 ≤ groupingCost α coefficient Γ := by
  have hH : 0 ≤ groupingClassEntropy Γ :=
    div_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by norm_num))
  have hF : 0 ≤ arcEntropy α (pooledResidual Γ) := by
    apply integral_nonneg
    intro u
    let p := arcProbability α (pooledResidual Γ) u
    have hp0 : 0 ≤ p := measureReal_nonneg
    have hp1 : p ≤ 1 := measureReal_le_one
    exact div_nonneg
      (add_nonneg (Real.negMulLog_nonneg hp0 hp1)
        (Real.negMulLog_nonneg (sub_nonneg.mpr hp1) (sub_le_self _ hp0)))
      (Real.log_nonneg (by norm_num))
  exact add_nonneg (mul_nonneg hcoef hH) (mul_nonneg (Nat.cast_nonneg _) hF)

theorem randomizedGroupingInfimum_eq :
    RandomGroupingSpec.randomizedGroupingInfimumEqStatement := by
  classical
  intro m _ α coefficient hα hcoef W
  have hcoef₀ : 0 ≤ coefficient := by linarith
  let detCost := fun c : WordGrouping m => groupingCost α coefficient (groupingJointLaw W c)
  let randCost := fun Γ : RandomizedGrouping W => groupingCost α coefficient Γ.val
  have hdet : BddBelow (range detCost) :=
    ⟨0, fun _ ⟨c, hc⟩ => hc ▸ groupingCost_nonneg hcoef₀ (groupingJointLaw W c)⟩
  have hrand : BddBelow (range randCost) :=
    ⟨0, fun _ ⟨Γ, hΓ⟩ => hΓ ▸ groupingCost_nonneg hcoef₀ Γ.val⟩
  let c₀ : WordGrouping m :=
    ⟨fun _ => 1, measurable_const, (finite_singleton 1).subset range_const_subset⟩
  let : Nonempty (WordGrouping m) := ⟨c₀⟩
  let : Nonempty (RandomizedGrouping W) :=
    ⟨⟨groupingJointLaw W c₀, groupingJointLaw_admissible W c₀⟩⟩
  change (⨅ Γ, randCost Γ) = ⨅ c, detCost c
  apply le_antisymm
  · apply le_ciInf
    intro c
    exact ciInf_le hrand ⟨groupingJointLaw W c, groupingJointLaw_admissible W c⟩
  · apply le_ciInf
    intro Γ
    obtain ⟨s, c, hc, hcs, hΓs, hlaw⟩ := realizeGrouping Γ
    let rules (u : ℝ) : WordGrouping m :=
      ⟨fun w => c (w, u), hc.comp measurable_prodMk_right,
        s.finite_toSet.subset (range_subset_iff.mpr fun w => hcs (w, u))⟩
    let J (u : ℝ) := groupingJointLaw W (rules u)
    have hJ : Measurable J := measurable_groupingJointFamily W hc rules fun _ => rfl
    have hρ : barycentre groupingSeed J hJ.aemeasurable = Γ.val := by
      apply Subtype.ext
      exact (seeded_barycentre W hc rules (fun _ => rfl)).trans hlaw
    have hJs (u : ℝ) :
        ((J u).map Prod.snd : Measure (CircleWord m)) (s : Set (CircleWord m)) = 1 := by
      let g := fun w => (w, c (w, u))
      have hg : Measurable g := measurable_id.prodMk (rules u).property.1
      change (((W : Measure (CircleWord m)).map g).map Prod.snd) (s : Set (CircleWord m)) = 1
      rw [Measure.map_map measurable_snd hg,
        Measure.map_apply (measurable_snd.comp hg) s.measurableSet]
      have hpre : (Prod.snd ∘ g) ⁻¹' (s : Set (CircleWord m)) = univ :=
        eq_univ_of_forall fun w => hcs (w, u)
      rw [hpre, measure_univ]
    obtain ⟨hHi, hH⟩ := groupingClassEntropy_jensen groupingSeed J hJ s hJs (hρ ▸ hΓs)
    rw [hρ] at hH
    let L : ℝ → ProbabilityMeasure Circle := fun u => pooledResidual (J u)
    have hL := (measurable_pooledResidual.comp hJ).aemeasurable (μ := (groupingSeed : Measure ℝ))
    have hLρ : barycentre groupingSeed L hL = pooledResidual Γ.val := by
      rw [← pooledResidual_barycentre groupingSeed J hJ, hρ]
    have hFi : Integrable (fun u => arcEntropy α (L u)) (groupingSeed : Measure ℝ) :=
      (integrable_arcEntropy_random hα groupingSeed L hL).integral_prod_right
    have hF : (∫ u, arcEntropy α (L u) ∂(groupingSeed : Measure ℝ)) ≤
        arcEntropy α (pooledResidual Γ.val) := by
      have h := arcEntropy_barycentre_gap α hα groupingSeed L hL
      change (2 / Real.log 2) *
          (∫ u, arcDistance α (L u) (barycentre groupingSeed L hL) ^ 2
            ∂(groupingSeed : Measure ℝ)) ≤
        arcEntropy α (barycentre groupingSeed L hL) -
          ∫ u, arcEntropy α (L u) ∂(groupingSeed : Measure ℝ) at h
      rw [hLρ] at h
      have hn : 0 ≤ (2 / Real.log 2) *
          (∫ u, arcDistance α (L u) (pooledResidual Γ.val) ^ 2 ∂(groupingSeed : Measure ℝ)) :=
        mul_nonneg (div_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
          (integral_nonneg fun _ => sq_nonneg _)
      linarith
    calc
      (⨅ d, detCost d) ≤ ∫ u, groupingCost α coefficient (J u) ∂(groupingSeed : Measure ℝ) := by
        change (⨅ d, detCost d) ≤ ∫ u, coefficient * groupingClassEntropy (J u) +
          (m : ℝ) * arcEntropy α (L u) ∂(groupingSeed : Measure ℝ)
        simpa only [integral_const, probReal_univ, one_smul, Pi.add_apply] using
          integral_mono (integrable_const (⨅ d, detCost d))
            ((hHi.const_mul coefficient).add (hFi.const_mul (m : ℝ)))
            (fun u => ciInf_le hdet (rules u))
      _ ≤ randCost Γ := by
        change (∫ u, coefficient * groupingClassEntropy (J u) +
            (m : ℝ) * arcEntropy α (L u) ∂(groupingSeed : Measure ℝ)) ≤
          coefficient * groupingClassEntropy Γ.val + (m : ℝ) * arcEntropy α (pooledResidual Γ.val)
        rw [integral_add (hHi.const_mul _) (hFi.const_mul _), integral_const_mul, integral_const_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hH hcoef₀)
          (mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg _))

end

end ShiftLimits
