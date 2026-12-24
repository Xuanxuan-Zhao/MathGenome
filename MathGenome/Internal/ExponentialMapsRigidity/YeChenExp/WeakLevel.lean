import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Mollify
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WeakLevel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology ContDiff

namespace YeChenExp.WeakLevel

abbrev coordinateLine := Specs.YeChenExp.WeakLevel.coordinateLine

private def direction (vertical : Bool) : ℂ := if vertical then Complex.I else 1

private def coordinates (vertical : Bool) : (ℝ × ℝ) ≃ᵐ ℂ :=
  if vertical then Complex.measurableEquivRealProd.symm
  else MeasurableEquiv.prodComm.trans Complex.measurableEquivRealProd.symm

private theorem coordinates_apply (vertical : Bool) (s t : ℝ) :
    coordinates vertical (s, t) = coordinateLine vertical s t := by
  cases vertical <;> rfl

private theorem coordinates_preserving (vertical : Bool) :
    MeasurePreserving (coordinates vertical) ((volume : Measure ℝ).prod volume) planeArea := by
  have h := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  cases vertical
  · exact h.comp Measure.measurePreserving_swap
  · exact h

private theorem line_hasDerivAt (vertical : Bool) (s t : ℝ) :
    HasDerivAt (coordinateLine vertical s) (direction vertical) t := by
  cases vertical
  · convert (Complex.ofRealCLM.hasDerivAt (x := t)).add_const
      ((s : ℂ) * Complex.I) using 1 <;>
      try simp [direction]
    funext x
    apply Complex.ext <;> simp [coordinateLine, Specs.YeChenExp.WeakLevel.coordinateLine]
  · convert ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add
      (s : ℂ) using 1 <;>
      try simp [direction]
    funext x
    apply Complex.ext <;> simp [coordinateLine, Specs.YeChenExp.WeakLevel.coordinateLine]

private theorem line_continuous (vertical : Bool) (s : ℝ) :
    Continuous (coordinateLine vertical s) :=
  continuous_iff_continuousAt.mpr fun t => (line_hasDerivAt vertical s t).continuousAt

private theorem ac_of_dist_le {E : Type*} [PseudoMetricSpace E] {F : ℝ → E} {G : ℝ → ℝ}
    {a b : ℝ} (hG : AbsolutelyContinuousOnInterval G a b)
    (h : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, dist (F x) (F y) ≤ dist (G x) (G y)) :
    AbsolutelyContinuousOnInterval F a b := by
  rw [absolutelyContinuousOnInterval_iff] at hG ⊢
  intro ε hε
  obtain ⟨δ, hδ, hG⟩ := hG ε hε
  refine ⟨δ, hδ, fun I hI hlen => lt_of_le_of_lt ?_ (hG I hI hlen)⟩
  apply Finset.sum_le_sum
  intro i hi
  have hends := hI.1 i hi
  exact h _ hends.1 _ hends.2

private theorem ac_of_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F g : ℝ → E} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b)
    (hF : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, F y - F x = ∫ t in x..y, g t) :
    AbsolutelyContinuousOnInterval F a b := by
  apply ac_of_dist_le (hg.norm.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc (a := a) (b := b)))
  intro x hx y hy
  rw [dist_comm (F x), dist_comm (∫ v in a..x, ‖g v‖), dist_eq_norm, hF _ hx _ hy, Real.dist_eq,
    intervalIntegral.integral_interval_sub_left
      (hg.norm.mono_set (uIcc_subset_uIcc left_mem_uIcc hy))
      (hg.norm.mono_set (uIcc_subset_uIcc left_mem_uIcc hx)),
    intervalIntegral.abs_intervalIntegral_eq]
  exact (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := g)).trans (le_abs_self _)

private theorem smallRadii_neBot : NeBot Mollify.smallRadii := by
  apply comap_neBot
  intro S hS
  have h : S ∈ 𝓝[>] (0 : ℝ) := nhdsWithin_le_nhds hS
  obtain ⟨r, hr, hrS⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.mp h)
  exact ⟨⟨r/2, half_pos hr⟩, hrS ⟨half_pos hr, half_lt_self hr⟩⟩

private theorem integrable_coordinates {E : Type*} [NormedAddCommGroup E]
    {w : ℂ → E} (hw : Integrable w planeArea) (vertical : Bool) :
    Integrable (fun p : ℝ × ℝ => w (coordinateLine vertical p.1 p.2))
      ((volume : Measure ℝ).prod volume) := by
  have he := (coordinates_preserving vertical).integrable_comp
    hw.aestronglyMeasurable
  simpa only [Function.comp_def, ← coordinates_apply, Prod.mk.eta] using he.mpr hw

/-- Summable planar errors give linewise convergence on one full-measure set,
so the integral identity holds there for every interval contained in the compact set. -/
private theorem compact_line_primitive {𝕜 : Type} [RCLike 𝕜] {U K : Set ℂ}
    {f g : ℂ → 𝕜} {vertical : Bool}
    (hf : ContinuousOn f U) (hg : HasWeakPartialOn U (direction vertical) f g)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∀ᵐ s : ℝ ∂volume, ∀ a b : ℝ, MapsTo (coordinateLine vertical s) (uIcc a b) K →
      IntervalIntegrable (g ∘ coordinateLine vertical s) volume a b ∧
      f (coordinateLine vertical s b) - f (coordinateLine vertical s a) =
        ∫ t in a..b, g (coordinateLine vertical s t) := by
  let := smallRadii_neBot
  let L := coordinateLine vertical
  have hInt : Integrable (K.indicator g) planeArea :=
    (hg.2.2.1.integrableOn_compact_subset hKU hK).integrable_indicator hK.measurableSet
  let error (r : Mollify.Radius) : ℂ → 𝕜 := Mollify.localSmooth U r g - g
  have he : Tendsto (fun r => ∫⁻ z in K, ‖error r z‖ₑ ∂planeArea) Mollify.smallRadii (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (Mollify.tendsto_local_lp le_rfl ENNReal.one_ne_top hg.1
      (fun C hC hCU => memLp_one_iff_integrable.mpr
        (hg.2.2.1.integrableOn_compact_subset hCU hC)) K hK hKU) (fun _ => zero_le) (fun _ => lintegral_enorm_le_eLpNorm_one)
  have hclose := Mollify.tendsto_uniformly_on_compacts hg.1 hf K hK hKU
  have hr (n : ℕ) : ∃ r : Mollify.Radius, K ⊆ Mollify.innerDomain U r ∧
      (∀ z ∈ K, dist (Mollify.localSmooth U r f z) (f z) < 1 / ((n : ℝ) + 1)) ∧
      (∫⁻ z in K, ‖error r z‖ₑ ∂planeArea) < (2⁻¹ : ℝ≥0∞) ^ n := by
    have h1 := Mollify.eventually_subset_innerDomain hg.1 hK hKU
    have h2 := (Metric.tendstoUniformlyOn_iff.mp hclose) (1 / ((n : ℝ) + 1)) (by positivity)
    have h3 := he.eventually (gt_mem_nhds (show 0 < (2⁻¹ : ℝ≥0∞) ^ n from ENNReal.pow_pos (by simp) _))
    exact (h1.and ((h2.mono fun r hr z hz => by simpa [dist_comm] using hr z hz).and h3)).exists
  choose r hrK hrclose hrerr using hr
  have hsm (n : ℕ) (u : ℂ → 𝕜) (hu : LocallyIntegrableOn u U planeArea) :
      ContDiffOn ℝ ∞ (Mollify.localSmooth U (r n) u) (Mollify.innerDomain U (r n)) :=
    Mollify.smooth_locally_integrable hg.1 hu (r n)
  have hIntSm (n : ℕ) : Integrable (K.indicator (Mollify.localSmooth U (r n) g)) planeArea :=
    (((hsm n g hg.2.2.1).continuousOn.mono (hrK n)).integrableOn_compact hK).integrable_indicator
      hK.measurableSet
  let E (n : ℕ) (p : ℝ × ℝ) := K.indicator (error (r n)) (L p.1 p.2)
  have hE (n : ℕ) : Integrable (E n) ((volume : Measure ℝ).prod volume) := by
    apply integrable_coordinates (vertical := vertical)
    convert (hIntSm n).sub hInt using 1
    exact indicator_sub' _ _ _
  let S (n : ℕ) (s : ℝ) := ∫⁻ t, ‖E n (s,t)‖ₑ
  have hSmeas (n : ℕ) : AEMeasurable (S n) volume :=
    (hE n).aestronglyMeasurable.enorm.lintegral_prod_right'
  have hSbound (n : ℕ) : (∫⁻ s, S n s) ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
    change (∫⁻ s, ∫⁻ t, ‖E n (s,t)‖ₑ) ≤ _
    rw [← lintegral_prod _ (hE n).aestronglyMeasurable.enorm]
    change (∫⁻ p : ℝ × ℝ, ‖K.indicator (error (r n)) (L p.1 p.2)‖ₑ ∂volume.prod volume) ≤ _
    have hl (p : ℝ × ℝ) : L p.1 p.2 = coordinates vertical p :=
      (coordinates_apply vertical p.1 p.2).symm
    simp only [hl]
    rw [(coordinates_preserving vertical).lintegral_comp_emb (coordinates vertical).measurableEmbedding
      (fun z => ‖K.indicator (error (r n)) z‖ₑ)]
    have hindicator : (fun z => ‖K.indicator (error (r n)) z‖ₑ) =
        K.indicator (fun z => ‖error (r n) z‖ₑ) := by
      ext z
      by_cases hz : z ∈ K <;> simp [hz]
    rw [hindicator, lintegral_indicator hK.measurableSet]
    exact (hrerr n).le
  have hs : ∀ᵐ s : ℝ ∂volume, Tendsto (fun n => S n s) atTop (𝓝 0) := by
    have hfinite : (∫⁻ s, ∑' n, S n s) ≠ ⊤ := by
      rw [lintegral_tsum hSmeas]
      apply ne_of_lt
      exact (ENNReal.tsum_le_tsum hSbound).trans_lt (by simp)
    exact (ae_lt_top' (AEMeasurable.tsum hSmeas) hfinite).mono
      fun s h => ENNReal.tendsto_atTop_zero_of_tsum_ne_top h.ne
  have hlines := (integrable_coordinates hInt vertical).prod_right_ae
  have hlinesSm := ae_all_iff.mpr (fun n => (integrable_coordinates (hIntSm n) vertical).prod_right_ae)
  filter_upwards [hs, hlines, hlinesSm] with s hs hlines hlinesSm
  intro a b hab
  have hline (w : ℂ → 𝕜) (hw : Integrable (fun t => K.indicator w (L s t)) volume) :
      IntervalIntegrable (w ∘ L s) volume a b :=
    (hw.intervalIntegrable).congr (fun t ht => indicator_of_mem (hab (uIoc_subset_uIcc ht)) _)
  have hi : IntervalIntegrable (g ∘ L s) volume a b := hline g hlines
  have hiSm (n : ℕ) : IntervalIntegrable (Mollify.localSmooth U (r n) g ∘ L s) volume a b :=
    hline _ (hlinesSm n)
  refine ⟨hi, ?_⟩
  have hFTC (n : ℕ) :
      (∫ t in a..b, Mollify.localSmooth U (r n) g (L s t)) =
        Mollify.localSmooth U (r n) f (L s b) - Mollify.localSmooth U (r n) f (L s a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      have ht' := hrK n (hab ht)
      have hdiff := (hsm n f hg.2.1).differentiableOn (by simp) _ ht'
      have hder := (hdiff.differentiableAt ((Mollify.isOpen_innerDomain U (r n)).mem_nhds ht')).hasFDerivAt
      have hc := hder.comp_hasDerivAt t (line_hasDerivAt vertical s t)
      rw [Mollify.commute_weak_partial hg (r n) _ ht'] at hc
      exact hc
    · exact hiSm n
  have htends (z : ℂ) (hz : z ∈ K) :
      Tendsto (fun n => Mollify.localSmooth U (r n) f z) atTop (𝓝 (f z)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hrclose n z hz).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hbound (n : ℕ) :
      ‖(∫ t in a..b, Mollify.localSmooth U (r n) g (L s t)) -
          (∫ t in a..b, g (L s t))‖ₑ ≤ S n s := by
    rw [← intervalIntegral.integral_sub (by simpa only [Function.comp_def] using hiSm n)
      (by simpa only [Function.comp_def] using hi)]
    rw [← ofReal_norm, intervalIntegral.norm_integral_eq_norm_integral_uIoc, ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_indicator measurableSet_uIoc]
    apply lintegral_mono
    intro t
    by_cases ht : t ∈ uIoc a b
    · rw [indicator_of_mem ht]
      change ‖error (r n) (L s t)‖ₑ ≤ ‖K.indicator (error (r n)) (L s t)‖ₑ
      rw [indicator_of_mem (hab (uIoc_subset_uIcc ht))]
    · simp [ht]
  have htint : Tendsto (fun n => ∫ t in a..b, Mollify.localSmooth U (r n) g (L s t))
      atTop (𝓝 (∫ t in a..b, g (L s t))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_eq_norm]
    have hreal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hs
    simp only [Function.comp_def, ENNReal.toReal_zero] at hreal
    apply squeeze_zero (fun _ => norm_nonneg _) _ hreal
    intro n
    rw [← toReal_enorm]
    apply ENNReal.toReal_mono _ (hbound n)
    simpa only [S, E, error, indicator_sub', Pi.sub_apply] using
      ((hlinesSm n).sub hlines).hasFiniteIntegral.ne
  exact tendsto_nhds_unique
    ((htends _ (hab right_mem_uIcc)).sub (htends _ (hab left_mem_uIcc)))
    (htint.congr hFTC)

private theorem line_primitive {𝕜 : Type} [RCLike 𝕜] {U : Set ℂ}
    {f g : ℂ → 𝕜} {vertical : Bool}
    (hf : ContinuousOn f U) (hg : HasWeakPartialOn U (direction vertical) f g) :
    ∀ᵐ s : ℝ ∂volume, ∀ a b : ℝ, MapsTo (coordinateLine vertical s) (uIcc a b) U →
      IntervalIntegrable (g ∘ coordinateLine vertical s) volume a b ∧
      f (coordinateLine vertical s b) - f (coordinateLine vertical s a) =
        ∫ t in a..b, g (coordinateLine vertical s t) := by
  let := hg.1.locallyCompactSpace
  let K := CompactExhaustion.choice U
  let C (n : ℕ) := Subtype.val '' (K n)
  have hC (n : ℕ) : IsCompact (C n) := (K.isCompact n).image continuous_subtype_val
  have hCU (n : ℕ) : C n ⊆ U := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hall := ae_all_iff.mpr fun n => compact_line_primitive hf hg (hC n) (hCU n)
  filter_upwards [hall] with s hs
  intro a b hab
  let line : uIcc a b → U := fun t => ⟨coordinateLine vertical s t, hab t.2⟩
  have hl : Continuous line := ((line_continuous vertical s).comp continuous_subtype_val).subtype_mk _
  let := isCompact_iff_compactSpace.mp (isCompact_uIcc (a := a) (b := b))
  obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact (isCompact_univ.image hl)
  apply hs n a b
  intro t ht
  exact ⟨line ⟨t, ht⟩, hn ⟨⟨t, ht⟩, mem_univ _, rfl⟩, rfl⟩

private theorem line_acl {𝕜 : Type} [RCLike 𝕜] {U : Set ℂ}
    {f g : ℂ → 𝕜} {vertical : Bool}
    (hf : ContinuousOn f U) (hg : HasWeakPartialOn U (direction vertical) f g) :
    ∀ᵐ s : ℝ ∂volume, ∀ a b : ℝ, MapsTo (coordinateLine vertical s) (uIcc a b) U →
      let F := f ∘ coordinateLine vertical s
      let G := g ∘ coordinateLine vertical s
      IntervalIntegrable G volume a b ∧ F b - F a = (∫ t in a..b, G t) ∧
        AbsolutelyContinuousOnInterval F a b ∧
        ∀ᵐ t : ℝ ∂volume.restrict (uIoo a b), HasDerivAt F (G t) t := by
  filter_upwards [line_primitive hf hg] with s hs
  intro a b hab
  dsimp only
  obtain ⟨hi, he⟩ := hs a b hab
  have hFTC x (hx : x ∈ uIcc a b) y (hy : y ∈ uIcc a b) :=
    (hs x y (hab.mono_left (uIcc_subset_uIcc hx hy))).2
  refine ⟨hi, he, ac_of_primitive hi hFTC, ?_⟩
  have ho : IsOpen (uIoo a b) := isOpen_Ioo
  apply (ae_restrict_iff' ho.measurableSet).mpr
  filter_upwards [hi.ae_hasDerivAt_integral] with t ht ht'
  apply (ht (uIoo_subset_uIcc_self ht') a left_mem_uIcc).const_add (f (coordinateLine vertical s a))
    |>.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds ht'] with x hx
  have h := hFTC a left_mem_uIcc x (uIoo_subset_uIcc_self hx)
  exact (eq_add_of_sub_eq h).trans (add_comm _ _)

theorem coordinate_acl : Specs.YeChenExp.WeakLevel.coordinate_acl_type := by
  intro 𝕜 _ U f dx dy hc hg vertical
  cases vertical
  · exact line_acl (vertical := false) hc hg.2.2.2.1
  · exact line_acl (vertical := true) hc hg.2.2.2.2

private theorem ae_derivative_on_line {𝕜 : Type} [RCLike 𝕜] {U : Set ℂ}
    {f g : ℂ → 𝕜} {vertical : Bool}
    (hf : ContinuousOn f U) (hg : HasWeakPartialOn U (direction vertical) f g) :
    ∀ᵐ s : ℝ ∂volume, ∀ᵐ t : ℝ ∂volume, coordinateLine vertical s t ∈ U →
      HasDerivAt (f ∘ coordinateLine vertical s) (g (coordinateLine vertical s t)) t := by
  filter_upwards [line_acl hf hg] with s hs
  let L := coordinateLine vertical s
  have hpre := hg.1.preimage (line_continuous vertical s)
  have hall : ∀ᵐ t : ℝ ∂volume, ∀ p : ℚ × ℚ,
      MapsTo L (uIcc (p.1 : ℝ) (p.2 : ℝ)) U →
        t ∈ uIoo (p.1 : ℝ) (p.2 : ℝ) → HasDerivAt (f ∘ L) (g (L t)) t := by
    apply ae_all_iff.mpr
    intro p
    by_cases h : MapsTo L (uIcc (p.1 : ℝ) (p.2 : ℝ)) U
    · have ho : IsOpen (uIoo (p.1 : ℝ) (p.2 : ℝ)) := isOpen_Ioo
      exact ((ae_restrict_iff' ho.measurableSet).mp (hs _ _ h).2.2.2).mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ hc => (h hc).elim
  filter_upwards [hall] with t ht htU
  obtain ⟨a, b, hat, htb, hsub⟩ :
      ∃ a b : ℝ, a < t ∧ t < b ∧ Ioo a b ⊆ L ⁻¹' U := by
    obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hpre.mem_nhds htU)
    exact ⟨a,b,hab.1,hab.2,hsub⟩
  obtain ⟨p, hap, hpt⟩ := exists_rat_btwn hat
  obtain ⟨q, htq, hqb⟩ := exists_rat_btwn htb
  have hpq : (p : ℝ) ≤ q := (hpt.trans htq).le
  refine ht (p,q) ?_ (by simpa [uIoo, min_eq_left hpq, max_eq_right hpq] using And.intro hpt htq)
  rw [uIcc_of_le hpq]
  exact fun _ hx => hsub ⟨hap.trans_le hx.1, hx.2.trans_lt hqb⟩

private theorem ae_derivative_zero_on_level {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F g : ℝ → E) (c : E) :
    ∀ᵐ t : ℝ ∂volume, F t = c → HasDerivAt F (g t) t → g t = 0 := by
  let S := F ⁻¹' {c}
  have hn := (countable_setOfPred_isolated_right_within (s := S)).measure_zero (μ := volume)
  have hae : ∀ᵐ t : ℝ ∂volume, ¬ (t ∈ S ∧ 𝓝[S ∩ Ioi t] t = ⊥) := by
    rw [ae_iff]
    simpa only [not_not] using hn
  filter_upwards [hae] with t ht hF hD
  have htS : t ∈ S := hF
  have hnb : NeBot (𝓝[S ∩ Ioi t] t) := ⟨fun hb => ht ⟨htS, hb⟩⟩
  have hacc : AccPt t (𝓟 S) := by
    rw [accPt_principal_iff_nhdsWithin]
    exact hnb.mono (nhdsWithin_mono _ fun _ hx => ⟨hx.1, ne_of_gt hx.2⟩)
  have hz : HasDerivWithinAt F 0 S t :=
    (hasDerivWithinAt_const t S c).congr (fun _ hx => hx) hF
  exact (hD.hasDerivWithinAt.derivWithin hacc.uniqueDiffWithinAt).symm.trans
    (hz.derivWithin hacc.uniqueDiffWithinAt)

private theorem partial_zero_on_level {𝕜 : Type} [RCLike 𝕜] {U : Set ℂ}
    {f g : ℂ → 𝕜} {vertical : Bool}
    (hf : ContinuousOn f U) (hg : HasWeakPartialOn U (direction vertical) f g) (c : 𝕜) :
    ∀ᵐ z ∂planeArea.restrict (U ∩ f ⁻¹' {c}), g z = 0 := by
  classical
  let L := coordinateLine vertical
  let C := coordinates vertical
  have hC := coordinates_preserving vertical
  let A := U ∩ f ⁻¹' {c}
  have hA : MeasurableSet A := by
    have hm : Measurable (U.piecewise f 0) :=
      hf.measurable_piecewise continuous_const.continuousOn hg.1.measurableSet
    have he : A = U ∩ (U.piecewise f 0) ⁻¹' {c} := by
      ext z
      simp only [A, mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact and_congr_right fun hz => by simp [hz]
    rw [he]
    exact hg.1.measurableSet.inter (hm (measurableSet_singleton c))
  have hm := hg.2.2.1.aestronglyMeasurable
  let gₘ := hm.mk g
  have hgm : Measurable gₘ := hm.stronglyMeasurable_mk.measurable
  have hEq : ∀ᵐ z ∂planeArea, z ∈ U → g z = gₘ z :=
    (ae_restrict_iff' hg.1.measurableSet).mp hm.ae_eq_mk
  have hEqLine := ae_ae_of_ae_prod (hC.quasiMeasurePreserving.ae hEq)
  suffices he : ∀ᵐ z ∂planeArea, z ∈ A → gₘ z = 0 by
    rw [ae_restrict_iff' hA]
    filter_upwards [he, hEq] with z hz heq hzA
    exact (heq hzA.1).trans (hz hzA)
  have hMeas : MeasurableSet {z | z ∈ A → gₘ z = 0} := by
    have hset : {z | z ∈ A → gₘ z = 0} = Aᶜ ∪ gₘ ⁻¹' {0} := by
      ext z
      exact imp_iff_not_or
    rw [hset]
    exact hA.compl.union (hgm (measurableSet_singleton 0))
  rw [← hC.map_eq, ae_map_iff C.measurable.aemeasurable hMeas]
  apply (ae_prod_iff_ae_ae (C.measurable hMeas)).mpr
  filter_upwards [ae_derivative_on_line hf hg, hEqLine] with s hs hEqS
  filter_upwards [hs, hEqS, ae_derivative_zero_on_level (f ∘ L s) (g ∘ L s) c] with t ht hEqT hz
  rw [show C (s,t) = L s t from coordinates_apply ..] at hEqT ⊢
  intro hA'
  exact (hEqT hA'.1).symm.trans (hz hA'.2 (ht hA'.1))

theorem weak_gradient_zero_on_level : Specs.YeChenExp.WeakLevel.weak_gradient_zero_on_level_type := by
  intro 𝕜 _ U f dx dy hc hg c
  exact (partial_zero_on_level (vertical := false) hc hg.2.2.2.1 c).and
    (partial_zero_on_level (vertical := true) hc hg.2.2.2.2 c)

private theorem interval_meets_frontier {S : Set ℝ} (hS : IsOpen S) {x y : ℝ}
    (hx : x ∈ S) (hy : y ∉ S) : (uIcc x y ∩ frontier S).Nonempty := by
  by_contra hn
  rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hn
  have hout : ∀ t ∈ uIcc x y, t ∉ S → t ∉ closure S := by
    intro t ht htS hcl
    exact hn t ⟨ht, by simpa [frontier, hS.interior_eq] using And.intro hcl htS⟩
  have hcover : uIcc x y ⊆ S ∪ (closure S)ᶜ := by
    intro t ht
    by_cases hm : t ∈ S
    · exact Or.inl hm
    · exact Or.inr (hout t ht hm)
  obtain ⟨z, _, hzS, hzC⟩ := isPreconnected_uIcc S _ hS isClosed_closure.isOpen_compl
    hcover ⟨x, left_mem_uIcc, hx⟩ ⟨y, right_mem_uIcc, hout y right_mem_uIcc hy⟩
  exact hzC (subset_closure hzS)

/-- Control increments across the boundary by passing through a boundary
point where the continuous function vanishes. -/
private theorem indicator_ac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F g : ℝ → E} {a b : ℝ} {S : Set ℝ} (hS : IsOpen S) (hzero : EqOn F 0 (frontier S))
    (hg : IntervalIntegrable g volume a b)
    (hF : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, F y - F x = ∫ t in x..y, g t) :
    AbsolutelyContinuousOnInterval (S.indicator F) a b := by
  let G (x : ℝ) := ∫ t in a..x, ‖g t‖
  have hG := hg.norm.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc (a := a) (b := b))
  have hdist (x y : ℝ) (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b) :
      dist (G x) (G y) = |∫ t in x..y, ‖g t‖| := by
    rw [dist_comm (G x), Real.dist_eq]
    exact congrArg abs (intervalIntegral.integral_interval_sub_left
      (hg.norm.mono_set (uIcc_subset_uIcc left_mem_uIcc hy))
      (hg.norm.mono_set (uIcc_subset_uIcc left_mem_uIcc hx)))
  have hnorm (x y : ℝ) (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b) :
      dist (F x) (F y) ≤ dist (G x) (G y) := by
    rw [hdist x y hx hy, dist_comm (F x), dist_eq_norm, hF x hx y hy]
    exact intervalIntegral.norm_integral_le_abs_integral_norm
  have hmixed (x y : ℝ) (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b)
      (hxS : x ∈ S) (hyS : y ∉ S) : dist (S.indicator F x) (S.indicator F y) ≤ dist (G x) (G y) := by
    obtain ⟨z, hzx, hzS⟩ := interval_meets_frontier hS hxS hyS
    have hz := uIcc_subset_uIcc hx hy hzx
    rw [indicator_of_mem hxS, indicator_of_notMem hyS, ← (show F z = 0 from hzero hzS)]
    refine (hnorm x z hx hz).trans ?_
    rw [hdist x z hx hz, hdist x y hx hy]
    exact intervalIntegral.abs_integral_mono_interval
      (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc left_mem_uIcc hzx))
      (Eventually.of_forall fun _ => norm_nonneg _)
      (hg.norm.mono_set (uIcc_subset_uIcc hx hy))
  refine ac_of_dist_le hG ?_
  intro x hx y hy
  by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
  · simpa [hxS, hyS] using hnorm x y hx hy
  · exact hmixed x y hx hy hxS hyS
  · simpa only [dist_comm] using hmixed y x hy hx hyS hxS
  · simp [hxS, hyS]

private theorem hasDerivAt_indicator_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {S : Set ℝ} {x : ℝ} (hx : x ∉ S) (hzero : F x = 0)
    (h : HasDerivAt F 0 x) : HasDerivAt (S.indicator F) 0 x := by
  apply HasDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  filter_upwards [h.isLittleO.bound hc] with t ht
  simp only [smul_zero, sub_zero, hzero] at ht
  simp only [smul_zero, sub_zero, indicator_of_notMem hx]
  by_cases htS : t ∈ S
  · exact (indicator_of_mem htS F) ▸ ht
  · simpa [htS] using mul_nonneg hc.le (norm_nonneg (t-x))

private theorem ae_indicator_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F g : ℝ → E} {S : Set ℝ} (hS : IsOpen S) (hzero : EqOn F 0 (frontier S))
    (hD : ∀ᵐ t : ℝ ∂volume, HasDerivAt F (g t) t) :
    ∀ᵐ t : ℝ ∂volume, HasDerivAt (S.indicator F) (S.indicator g t) t := by
  filter_upwards [hD, ae_derivative_zero_on_level F g 0] with t ht hlevel
  by_cases htS : t ∈ S
  · rw [indicator_of_mem htS]
    exact ht.congr_of_eventuallyEq ((show ∀ᶠ z in 𝓝 t, z ∈ S from hS.mem_nhds htS).mono fun _ hz => indicator_of_mem hz F)
  rw [indicator_of_notMem htS]
  by_cases hcl : t ∈ closure S
  · have hz : F t = 0 := hzero (by simpa [frontier, hS.interior_eq] using And.intro hcl htS)
    have hg := hlevel hz ht
    exact hasDerivAt_indicator_zero htS hz (hg ▸ ht)
  · apply (hasDerivAt_const t (0 : E)).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with y hy
    exact indicator_of_notMem (fun h => hy (subset_closure h)) F

private theorem integral_eq_sub_of_ac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F g : ℝ → E} {a b : ℝ} (hF : AbsolutelyContinuousOnInterval F a b)
    (hg : IntervalIntegrable g volume a b)
    (hD : ∀ᵐ t : ℝ ∂volume, t ∈ uIcc a b → HasDerivAt F (g t) t) :
    (∫ t in a..b, g t) = F b - F a := by
  let G (x : ℝ) := ∫ t in a..x, g t
  have hG : AbsolutelyContinuousOnInterval G a b := by
    apply ac_of_primitive hg
    intro x hx y hy
    exact intervalIntegral.integral_interval_sub_left
      (hg.mono_set (uIcc_subset_uIcc left_mem_uIcc hy))
      (hg.mono_set (uIcc_subset_uIcc left_mem_uIcc hx))
  have hzero : ∀ᵐ t : ℝ ∂volume, t ∈ uIcc a b →
      HasDerivAt (F - G) 0 t := by
    filter_upwards [hD, hg.ae_hasDerivAt_integral] with t ht hgt htI
    simpa only [sub_self] using (ht htI).sub (hgt htI a left_mem_uIcc)
  obtain ⟨c, hc⟩ := (hF.sub hG).const_of_ae_hasDerivAt_zero hzero
  have ha := hc a left_mem_uIcc
  have hb := hc b right_mem_uIcc
  change F a - G a = c at ha
  change F b - G b = c at hb
  simp [G] at ha
  rw [← ha] at hb
  change G b = F b - F a
  exact eq_sub_of_add_eq (by simpa [add_comm] using (sub_eq_iff_eq_add.mp hb).symm)


set_option maxHeartbeats 300000 in
/-- Test the linewise product rule and integrate over the transverse coordinate. -/
private theorem partial_indicator {𝕜 : Type} [RCLike 𝕜] {U : Set ℂ}
    {f g : ℂ → 𝕜} {vertical : Bool} (hU : IsOpen U) (hf : Continuous f)
    (hzero : EqOn f 0 (frontier U))
    (hg : HasWeakPartialOn univ (direction vertical) f g) :
    HasWeakPartialOn univ (direction vertical) (U.indicator f) (U.indicator g) := by
  let L := coordinateLine vertical
  let f₀ := U.indicator f
  let g₀ := U.indicator g
  have hf₀ : LocallyIntegrable f₀ planeArea :=
    (locallyIntegrableOn_univ.mp hg.2.1).indicator hU.measurableSet
  have hg₀ : LocallyIntegrable g₀ planeArea :=
    (locallyIntegrableOn_univ.mp hg.2.2.1).indicator hU.measurableSet
  refine ⟨isOpen_univ, locallyIntegrableOn_univ.mpr hf₀, locallyIntegrableOn_univ.mpr hg₀, ?_⟩
  intro φ hφ
  rw [restrict_univ]
  let Dφ (z : ℂ) := fderiv ℝ φ z (direction vertical)
  have hDcont : Continuous Dφ :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hiG : Integrable (fun z => g₀ z * φ z) planeArea := by
    simpa [mul_comm] using hg₀.integrable_smul_left_of_hasCompactSupport hφ.1.continuous hφ.2.1
  have hiF : Integrable (fun z => f₀ z * Dφ z) planeArea := by
    simpa [mul_comm] using hf₀.integrable_smul_left_of_hasCompactSupport
      hDcont (hφ.2.1.fderiv_apply ℝ (direction vertical))
  have hsum : (∫ z, g₀ z * φ z + f₀ z * Dφ z ∂planeArea) = 0 := by
    have hC := coordinates_preserving vertical
    let W (z : ℂ) := g₀ z * φ z + f₀ z * Dφ z
    change (∫ z, W z ∂planeArea) = _
    rw [← hC.integral_comp' W]
    have hi : Integrable (fun p : ℝ × ℝ => W (L p.1 p.2)) (volume.prod volume) :=
      integrable_coordinates (w := W) (hiG.add hiF) vertical
    have hCL (p : ℝ × ℝ) : coordinates vertical p = L p.1 p.2 := coordinates_apply vertical p.1 p.2
    simp only [hCL]
    rw [integral_prod _ hi]
    apply integral_eq_zero_of_ae
    obtain ⟨R, hR, hball⟩ := hφ.2.1.isBounded.subset_ball_lt 0 (0 : ℂ)
    let a := -R
    let b := R
    have hlineNorm (s t : ℝ) : |t| ≤ ‖L s t‖ := by
      cases vertical
      · exact Complex.abs_re_le_norm (coordinateLine false s t)
      · exact Complex.abs_im_le_norm (coordinateLine true s t)
    have hout (s t : ℝ) (ht : t ∉ Ioo a b) : L s t ∉ tsupport φ := by
      intro hts
      have h := hball hts
      rw [Metric.mem_ball, dist_zero_right] at h
      have htR : |t| < R := (hlineNorm s t).trans_lt h
      exact ht (abs_lt.mp htR)
    have hfzero (s t : ℝ) (ht : t ∉ Ioo a b) : φ (L s t) = 0 :=
      image_eq_zero_of_notMem_tsupport (hout s t ht)
    have hDzero (s t : ℝ) (ht : t ∉ Ioo a b) : Dφ (L s t) = 0 := by
      simp [Dφ, fderiv_of_notMem_tsupport ℝ (hout s t ht)]
    filter_upwards [line_primitive hf.continuousOn hg, ae_derivative_on_line hf.continuousOn hg,
      hi.prod_right_ae] with s hs hsD hsInt
    let S := L s ⁻¹' U
    let F := f ∘ L s
    let G := g ∘ L s
    let ψ := φ ∘ L s
    have hS : IsOpen S := hU.preimage (line_continuous vertical s)
    have hSzero : EqOn F 0 (frontier S) := fun t ht =>
      hzero ((line_continuous vertical s).frontier_preimage_subset U ht)
    have hF₀ (t : ℝ) : S.indicator F t = f₀ (L s t) := by
      by_cases ht : L s t ∈ U <;> simp [F, f₀, S, ht]
    have hG₀ (t : ℝ) : S.indicator G t = g₀ (L s t) := by
      by_cases ht : L s t ∈ U <;> simp [G, g₀, S, ht]
    have hAC : AbsolutelyContinuousOnInterval (S.indicator F) a b :=
      indicator_ac hS hSzero (hs a b (mapsTo_univ _ _)).1
        (fun x _ y _ => (hs x y (mapsTo_univ _ _)).2)
    have hψD (t : ℝ) : HasDerivAt ψ (Dφ (L s t)) t :=
      (hφ.1.differentiable (by simp) (L s t)).hasFDerivAt.comp_hasDerivAt t
        (line_hasDerivAt vertical s t)
    have hψac : AbsolutelyContinuousOnInterval ψ a b := by
      apply ContDiffOn.absolutelyContinuousOnInterval
      have hLc : ContDiff ℝ 1 (L s) := by
        apply contDiff_one_iff_deriv.mpr
        refine ⟨fun t => (line_hasDerivAt vertical s t).differentiableAt, ?_⟩
        have hder : deriv (L s) = fun _ => direction vertical :=
          funext fun t => (line_hasDerivAt vertical s t).deriv
        rw [hder]
        exact continuous_const
      exact ((hφ.1.of_le (show (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) by simp)).comp hLc).contDiffOn
    have hProdD : ∀ᵐ t : ℝ ∂volume, t ∈ uIcc a b →
        HasDerivAt (fun v => S.indicator F v * ψ v) (W (L s t)) t := by
      have hh := ae_indicator_derivative hS hSzero (hsD.mono fun _ ht => ht (mem_univ _))
      filter_upwards [hh] with t ht _
      have ht' : HasDerivAt (S.indicator F) (S.indicator G t) t := ht
      have hmul := ht'.mul (hψD t)
      rw [hF₀ t, hG₀ t] at hmul
      exact hmul
    let P (t : ℝ) := S.indicator F t * ψ t
    have hPac : AbsolutelyContinuousOnInterval P a b := hAC.smul hψac
    have hFTC := integral_eq_sub_of_ac (F := P) (g := fun t => W (L s t))
      hPac hsInt.intervalIntegrable hProdD
    have ha : a ∉ Ioo a b := fun h => lt_irrefl _ h.1
    have hb : b ∉ Ioo a b := fun h => lt_irrefl _ h.2
    have hP : P b - P a = 0 := by
      simp only [P, ψ, Function.comp_apply, hfzero s a ha, hfzero s b hb, mul_zero, sub_zero]
    have hsupp : Function.support (fun t => W (L s t)) ⊆ Ioc a b := by
      intro t ht
      by_contra h
      have ht' : t ∉ Ioo a b := fun hi => h ⟨hi.1, hi.2.le⟩
      exact ht (by simp only [W, hfzero s t ht', hDzero s t ht', mul_zero, add_zero])
    exact (intervalIntegral.integral_eq_integral_of_support_subset (μ := volume) hsupp).symm.trans
      (hFTC.trans hP)
  rw [integral_add hiG hiF] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

theorem weak_gradient_indicator : Specs.YeChenExp.WeakLevel.weak_gradient_indicator_type := by
  intro 𝕜 _ U f dx dy hU hf hzero hg
  have hLp (u : ℂ → 𝕜) (hu : LocallyL2On univ u) : LocallyL2On univ (U.indicator u) := by
    intro K hK hKU
    rw [memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet]
    exact (hu K hK hKU).mono_measure restrict_le_self
  exact ⟨hf.indicator hzero, hLp f hg.1, hLp dx hg.2.1, hLp dy hg.2.2.1,
    partial_indicator (vertical := false) hU hf hzero hg.2.2.2.1,
    partial_indicator (vertical := true) hU hf hzero hg.2.2.2.2⟩

end YeChenExp.WeakLevel
