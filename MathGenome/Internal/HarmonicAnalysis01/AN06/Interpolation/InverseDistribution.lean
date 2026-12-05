import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.Rearrangement
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.InverseDistribution
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Monotone

/-! Inverse distribution on the positive half-line. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace AN06.Interpolation

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  {μ : Measure X} {f : X → E}

theorem antitone_distribution (μ : Measure X) (f : X → E) :
    Antitone (distribution μ f) := by
  intro a b hab
  exact measure_mono fun _ hx => hab.trans_lt hx

theorem distribution_rightContinuous (_hf : AEMeasurable (fun x => ‖f x‖) μ)
    (a : ℝ) : Tendsto (distribution μ f) (𝓝[>] a) (𝓝 (distribution μ f a)) := by
  let levels := {q : ℚ // a < (q : ℝ)}
  let tails : levels → Set X := fun q => {x | (q.val : ℝ) < ‖f x‖}
  have hunion : (⋃ q, tails q) = {x | a < ‖f x‖} := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨q, hq⟩
      exact q.property.trans (show (q.val : ℝ) < ‖f x‖ from hq)
    · intro hx
      obtain ⟨q, haq, hqx⟩ := exists_rat_btwn (show a < ‖f x‖ from hx)
      exact ⟨⟨q, haq⟩, hqx⟩
  have hd : Directed (· ⊆ ·) tails := by
    intro q r
    by_cases hqr : (q.val : ℝ) ≤ (r.val : ℝ)
    · exact ⟨q, Subset.rfl, fun _ hx => hqr.trans_lt hx⟩
    · exact ⟨r, fun _ hx => (le_of_not_ge hqr).trans_lt hx, Subset.rfl⟩
  have hsup : sSup (distribution μ f '' Ioi a) = distribution μ f a := by
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨b, hb, rfl⟩
      exact antitone_distribution μ f (le_of_lt hb)
    · change μ {x | a < ‖f x‖} ≤ _
      rw [← hunion, hd.measure_iUnion]
      exact iSup_le fun q => le_sSup ⟨(q.val : ℝ), q.property, rfl⟩
  rw [← hsup]
  exact (antitone_distribution μ f).tendsto_nhdsGT a

theorem lt_rearrangement_iff (hf : AEMeasurable (fun x => ‖f x‖) μ)
    {s a : ℝ} (_hs : 0 < s) (ha : 0 ≤ a) :
    ENNReal.ofReal a < rearrangement μ f s ↔ ENNReal.ofReal s < distribution μ f a := by
  constructor
  · intro h
    by_contra! hle
    exact h.not_ge (sInf_le ⟨a, ⟨ha, hle⟩, rfl⟩)
  · intro h
    have he : ∀ᶠ b in 𝓝[>] a, ENNReal.ofReal s < distribution μ f b :=
      (tendsto_order.mp (distribution_rightContinuous hf a)).1 _ h
    obtain ⟨b, hb, hDb⟩ :=
      (show (∀ᶠ b in 𝓝[>] a, b ∈ Ioi a) from self_mem_nhdsWithin).and he |>.exists
    have hab : a < b := hb
    refine (ENNReal.ofReal_lt_ofReal_iff (ha.trans_lt hab)).mpr hab |>.trans_le ?_
    apply le_sInf
    rintro _ ⟨c, ⟨_, hDc⟩, rfl⟩
    apply ENNReal.ofReal_le_ofReal
    by_contra! hcb
    exact hDb.not_ge ((antitone_distribution μ f hcb.le).trans hDc)

private theorem exists_ofReal_between {x y : ℝ≥0∞} (h : x < y) :
    ∃ a : ℝ, 0 < a ∧ x < ENNReal.ofReal a ∧ ENNReal.ofReal a < y := by
  obtain ⟨z, hxz, hzy⟩ := exists_between h
  have hz : z ≠ ∞ := ne_top_of_lt hzy
  refine ⟨z.toReal, ENNReal.toReal_pos (ne_of_gt (bot_le.trans_lt hxz)) hz, ?_, ?_⟩
  · rwa [ENNReal.ofReal_toReal hz]
  · rwa [ENNReal.ofReal_toReal hz]

theorem rearrangement_rightContinuous (hf : AEMeasurable (fun x => ‖f x‖) μ)
    {s : ℝ} (hs : 0 < s) :
    Tendsto (rearrangement μ f) (𝓝[>] s) (𝓝 (rearrangement μ f s)) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    obtain ⟨a, ha, hza, har⟩ := exists_ofReal_between hz
    have hD := (lt_rearrangement_iff hf hs ha.le).mp har
    obtain ⟨b, _, hsb, hbD⟩ := exists_ofReal_between hD
    have hsb' : s < b := lt_of_not_ge fun hle => hsb.not_ge (ENNReal.ofReal_le_ofReal hle)
    filter_upwards [Ioo_mem_nhdsGT hsb'] with u hu
    have hu' : 0 < u := hs.trans hu.1
    have hDu := (ENNReal.ofReal_le_ofReal hu.2.le).trans_lt hbD
    exact hza.trans ((lt_rearrangement_iff hf hu' ha.le).mpr hDu)
  · intro z hz
    filter_upwards [self_mem_nhdsWithin (a := s) (s := Ioi s)] with u hu
    exact (antitone_rearrangement μ f (le_of_lt hu)).trans_lt hz

private theorem volume_pos_ofReal_lt (z : ℝ≥0∞) :
    volume {s : ℝ | 0 < s ∧ ENNReal.ofReal s < z} = z := by
  by_cases hz : z = ∞
  · subst z
    simp only [ENNReal.ofReal_lt_top, and_true]
    exact Real.volume_Ioi
  · have he : {s : ℝ | 0 < s ∧ ENNReal.ofReal s < z} = Ioo 0 z.toReal := by
      ext s
      change (0 < s ∧ ENNReal.ofReal s < z) ↔ (0 < s ∧ s < z.toReal)
      by_cases hs : 0 < s
      · simp only [hs, true_and]
        conv_lhs => rw [← ENNReal.ofReal_toReal hz]
        constructor
        · intro h
          exact lt_of_not_ge fun hle => h.not_ge (ENNReal.ofReal_le_ofReal hle)
        · intro h
          exact (ENNReal.ofReal_lt_ofReal_iff (hs.trans h)).mpr h
      · simp [hs]
    rw [he, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hz]

theorem rearrangement_equimeasurable (hf : AEMeasurable (fun x => ‖f x‖) μ)
    {a : ℝ} (ha : 0 ≤ a) :
    (volume.restrict (Ioi (0 : ℝ))) {s | ENNReal.ofReal a < rearrangement μ f s} =
      distribution μ f a := by
  rw [Measure.restrict_apply (measurableSet_lt measurable_const (measurable_rearrangement μ f))]
  convert volume_pos_ofReal_lt (distribution μ f a) using 1
  congr 1
  ext s
  change (ENNReal.ofReal a < rearrangement μ f s ∧ 0 < s) ↔
    (0 < s ∧ ENNReal.ofReal s < distribution μ f a)
  rw [and_comm]
  exact and_congr_right fun hs => lt_rearrangement_iff hf hs ha

/-- The measure of a strict superlevel on the initial interval `(0,t)`. -/
theorem measure_rearrangement_superlevel_Ioo (hf : AEMeasurable (fun x => ‖f x‖) μ)
    {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) :
    (volume.restrict (Ioo (0 : ℝ) t)) {s | ENNReal.ofReal a < rearrangement μ f s} =
      min (ENNReal.ofReal t) (distribution μ f a) := by
  rw [Measure.restrict_apply (measurableSet_lt measurable_const (measurable_rearrangement μ f))]
  convert volume_pos_ofReal_lt (min (ENNReal.ofReal t) (distribution μ f a)) using 1
  congr 1
  ext s
  change (ENNReal.ofReal a < rearrangement μ f s ∧ (0 < s ∧ s < t)) ↔
    (0 < s ∧ ENNReal.ofReal s < min (ENNReal.ofReal t) (distribution μ f a))
  rw [lt_min_iff, ENNReal.ofReal_lt_ofReal_iff ht]
  constructor
  · rintro ⟨h, hs, hst⟩
    exact ⟨hs, hst, (lt_rearrangement_iff hf hs ha).mp h⟩
  · rintro ⟨hs, hst, h⟩
    exact ⟨(lt_rearrangement_iff hf hs ha).mpr h, hs, hst⟩

theorem lintegral_rearrangement_eq (hf : AEMeasurable (fun x => ‖f x‖) μ)
    {t : ℝ} (ht : 0 < t) :
    (∫⁻ s in Ioo (0 : ℝ) t, rearrangement μ f s ∂volume) =
      ∫⁻ a in Ioi (0 : ℝ), min (ENNReal.ofReal t) (distribution μ f a) ∂volume := by
  classical
  let S : Set (ℝ × ℝ) := {z | ENNReal.ofReal z.2 < rearrangement μ f z.1}
  have hS : MeasurableSet S :=
    measurableSet_lt (ENNReal.continuous_ofReal.measurable.comp measurable_snd)
      ((measurable_rearrangement μ f).comp measurable_fst)
  let kernel : ℝ → ℝ → ℝ≥0∞ := fun s a => S.indicator 1 (s, a)
  have hrow (s : ℝ) :
      (∫⁻ a in Ioi (0 : ℝ), kernel s a ∂volume) = rearrangement μ f s := by
    change (∫⁻ a in Ioi (0 : ℝ), {a | ENNReal.ofReal a < rearrangement μ f s}.indicator 1 a
      ∂volume) = _
    have hm : MeasurableSet {a | ENNReal.ofReal a < rearrangement μ f s} :=
      measurableSet_lt ENNReal.continuous_ofReal.measurable measurable_const
    rw [lintegral_indicator_one hm, Measure.restrict_apply hm, inter_comm]
    exact volume_pos_ofReal_lt _
  have hcol (a : ℝ) (ha : 0 < a) :
      (∫⁻ s in Ioo (0 : ℝ) t, kernel s a ∂volume) =
        min (ENNReal.ofReal t) (distribution μ f a) := by
    change (∫⁻ s in Ioo (0 : ℝ) t, {s | ENNReal.ofReal a < rearrangement μ f s}.indicator 1 s
      ∂volume) = _
    rw [lintegral_indicator_one
      (measurableSet_lt measurable_const (measurable_rearrangement μ f))]
    exact measure_rearrangement_superlevel_Ioo hf ht ha.le
  calc
    _ = ∫⁻ s in Ioo (0 : ℝ) t, ∫⁻ a in Ioi (0 : ℝ), kernel s a ∂volume ∂volume := by
      simp only [hrow]
    _ = ∫⁻ a in Ioi (0 : ℝ), ∫⁻ s in Ioo (0 : ℝ) t, kernel s a ∂volume ∂volume :=
      lintegral_lintegral_swap (f := kernel)
        (show Measurable (Function.uncurry kernel) from measurable_const.indicator hS).aemeasurable
    _ = _ := lintegral_congr_ae <|
      (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun a ha => hcol a ha

private theorem le_of_forall_ofReal_lt {F : ℝ≥0∞ → ℝ≥0∞} (hF : Continuous F)
    (hmono : Monotone F) (hzero : F 0 = 0) {x C : ℝ≥0∞}
    (h : ∀ {a : ℝ}, 0 < a → ENNReal.ofReal a < x → F (ENNReal.ofReal a) ≤ C) :
    F x ≤ C := by
  let A := {a : ℝ // 0 < a ∧ ENNReal.ofReal a < x}
  have hx : (⨆ a : A, ENNReal.ofReal a.val) = x := by
    refine le_antisymm (iSup_le fun a => a.property.2.le) ?_
    by_contra! hlt
    obtain ⟨a, ha, hbelow, hax⟩ := exists_ofReal_between hlt
    exact hbelow.not_ge (le_iSup (fun a : A => ENNReal.ofReal a.val) ⟨a, ha, hax⟩)
  rw [← hx, Monotone.map_iSup_of_continuousAt hF.continuousAt hmono hzero]
  exact iSup_le fun a => h a.property.1 a.property.2

private theorem ae_dtOverT_iff {P : ℝ → Prop} :
    (∀ᵐ t ∂dtOverT, P t) ↔ ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), P t := by
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal t⁻¹) :=
    ENNReal.continuous_ofReal.measurable.comp measurable_inv
  unfold dtOverT RearrangementSpec.dtOverTValue
  rw [ae_withDensity_iff hm]
  apply eventually_congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have hpos : 0 < ENNReal.ofReal t⁻¹ := ENNReal.ofReal_pos.mpr (inv_pos.mpr ht)
  simp [hpos.ne']

theorem lorentzSize_top_eq_weakSize (hf : AEMeasurable (fun x => ‖f x‖) μ)
    {p : ℝ} (hp : 1 ≤ p) : lorentzSize μ p ∞ f = weakSize μ p f := by
  let q : ℝ := 1 / p
  have hq : 0 < q := one_div_pos.mpr (zero_lt_one.trans_le hp)
  let profile : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal s ^ q * rearrangement μ f s
  unfold lorentzSize RearrangementSpec.lorentzSizeValue RearrangementSpec.halfLineNormValue
  rw [ite_eq_left rfl]
  change essSup profile dtOverT = _
  apply le_antisymm
  · refine essSup_le_of_ae_le _ ?_ isCobounded_le_of_bot
    change ∀ᵐ s ∂dtOverT, profile s ≤ weakSize μ p f
    rw [ae_dtOverT_iff]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    change ENNReal.ofReal s ^ q * rearrangement μ f s ≤ weakSize μ p f
    apply le_of_forall_ofReal_lt (F := fun x => ENNReal.ofReal s ^ q * x)
    · exact ENNReal.continuous_const_mul
        (ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofReal_lt_top.ne).ne
    · exact fun _ _ h => mul_le_mul_right h _
    · exact mul_zero _
    · intro a ha har
      have hd := (lt_rearrangement_iff hf hs ha.le).mp har
      calc
        _ ≤ ENNReal.ofReal a * distribution μ f a ^ q := by
          rw [mul_comm (ENNReal.ofReal s ^ q)]
          exact mul_le_mul_right (ENNReal.rpow_le_rpow hd.le hq.le) _
        _ ≤ _ := le_iSup₂
          (f := fun (a : ℝ) (_ : 0 < a) => ENNReal.ofReal a * distribution μ f a ^ q) a ha
  · have hbound := ae_dtOverT_iff.mp (ENNReal.ae_le_essSup (μ := dtOverT) profile)
    have hbound' := (ae_restrict_iff' (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi).mp
      hbound
    change (⨆ a : ℝ, ⨆ (_ : 0 < a), ENNReal.ofReal a * distribution μ f a ^ q) ≤ _
    refine iSup_le fun a => iSup_le fun ha => ?_
    apply le_of_forall_ofReal_lt (F := fun x => ENNReal.ofReal a * x ^ q)
    · exact (ENNReal.continuous_const_mul ENNReal.ofReal_lt_top.ne).comp
        ENNReal.continuous_rpow_const
    · exact fun _ _ h => mul_le_mul_right (ENNReal.rpow_le_rpow h hq.le) _
    · rw [ENNReal.zero_rpow_of_pos hq, mul_zero]
    · intro b hb hbd
      obtain ⟨c, _, hbc, hcd⟩ := exists_ofReal_between hbd
      have hbc' : b < c := lt_of_not_ge fun hle => hbc.not_ge (ENNReal.ofReal_le_ofReal hle)
      have hvol : volume (Ioo b c) ≠ 0 := by
        rw [Real.volume_Ioo]
        exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hbc')).ne'
      have hlocal : ∀ᵐ s ∂volume.restrict (Ioo b c), profile s ≤ essSup profile dtOverT :=
        (ae_restrict_iff' measurableSet_Ioo).mpr
          (hbound'.mono fun s hs hmem => hs (hb.trans hmem.1))
      obtain ⟨s, hs, hse⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol hlocal
      have hspos : 0 < s := hb.trans hs.1
      have hsd := (ENNReal.ofReal_le_ofReal hs.2.le).trans_lt hcd
      have har := (lt_rearrangement_iff hf hspos ha.le).mpr hsd
      calc
        _ ≤ profile s := by
          change ENNReal.ofReal a * ENNReal.ofReal b ^ q ≤
            ENNReal.ofReal s ^ q * rearrangement μ f s
          rw [mul_comm (ENNReal.ofReal a)]
          exact mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hs.1.le) hq.le) har.le
        _ ≤ _ := hse

end AN06.Interpolation
