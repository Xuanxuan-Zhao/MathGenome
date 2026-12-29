import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.IntervalNets
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace FourVolumes.EQ01
open Nets Translation Time
universe u
variable {T : {t : ℝ // 0 < t}} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {F : Set (Lp Z p (timeMeasure T))}

omit [Fact (1 ≤ p)] [NormedSpace ℝ Z] [CompleteSpace Z] in
private lemma approxTB {E : Type*} [PseudoMetricSpace E] (g : Lp Z p (timeMeasure T) → E)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ A : Set E, TotallyBounded A ∧
      ∀ u ∈ F, ∃ y ∈ A, edist (g u) y ≤ ε) : TotallyBounded (g '' F) := by
  refine EMetric.totallyBounded_iff.mpr fun ε he => ?_
  have he' := ENNReal.half_pos he.ne'
  obtain ⟨A,hA,ha⟩ := h _ he'
  obtain ⟨s,hs,hc⟩ := EMetric.totallyBounded_iff.mp hA _ he'
  refine ⟨s,hs,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨y,hy,hy'⟩ := ha u hu
  obtain ⟨z,hz,hz'⟩ := mem_iUnion₂.mp (hc hy)
  refine mem_iUnion₂.mpr ⟨z,hz,Metric.mem_eball.mpr ?_⟩
  by_cases ht : ε = ∞
  · subst ε
    exact edist_lt_top _ _
  exact (edist_triangle (g u) y z).trans_lt (by
    calc
      _ ≤ ε / 2 + edist y z := add_le_add_left hy' _
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add_left (ENNReal.div_lt_top ht (by simp)).ne (Metric.mem_eball.mp hz')
      _ = ε := ENNReal.add_halves ε)

lemma modulus_zero (h : Small T p F) :
    Tendsto (translationModulus T p F) (𝓝 0) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε he => ?_
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (ENNReal.tendsto_nhds_zero.mp h ε he)
  filter_upwards [gt_mem_nhds (show 0 < b from hb)] with d hd
  exact iSup_le fun x => iSup_le fun hx => iSup_le fun _ =>
    hb' (show x ∈ Ioo 0 b from ⟨hx.1,hx.2.trans_lt hd⟩)

private lemma compact_of_partitions (h : Small T p F)
    (ha : ∀ N, 2 ≤ N → Approximation T p F N) : IsCompact (closure F) := by
  apply isCompact_iff_totallyBounded_isComplete.mpr
  refine ⟨TotallyBounded.closure ?_, isClosed_closure.isComplete⟩
  rw [← image_id (s := F)]
  apply approxTB
  intro ε he
  have ht := ENNReal.Tendsto.const_mul
    (a := (2 : ℝ≥0∞) ^ (1 / p.toReal))
    ((modulus_zero h).comp (tendsto_const_div_atTop_nhds_zero_nat T.val))
    (Or.inr (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp)).ne)
  rw [mul_zero] at ht
  obtain ⟨N,hN,hε⟩ := ((eventually_ge_atTop 2).and
    (ENNReal.tendsto_nhds_zero.mp ht ε he)).exists
  obtain ⟨P,_,hb,hp⟩ := ha N hN
  exact ⟨_,hb,fun u hu => ⟨_,mem_image_of_mem P hu,(hp u hu).trans hε⟩⟩

local instance timeFinite (T : {t : ℝ // 0 < t}) : IsFiniteMeasure (timeMeasure T) := by
  unfold timeMeasure timeInterval
  infer_instance

omit [NormedSpace ℝ Z] [CompleteSpace Z] in
private lemma intCell (u : Lp Z p (timeMeasure T)) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T.val) :
    IntegrableOn u (Ioo a b) :=
  ((Lp.memLp u).integrable (Fact.out : 1 ≤ p)).mono_measure
    (Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl)

private lemma shiftCell (a b h : ℝ) :
    MeasurePreserving (fun x => x + h) (volume.restrict (Ioo a b))
      (volume.restrict (Ioo (a+h) (b+h))) := by
  have H := (measurePreserving_add_right volume h).restrict_preimage
    (measurableSet_Ioo (a := a+h) (b := b+h))
  simpa [show (fun x => x + h) ⁻¹' Ioo (a+h) (b+h) = Ioo a b by ext; simp] using H

private lemma shiftBound {a d h : ℝ} (ha : 0 ≤ a) (hh : 0 < h)
    (hb : a+d+h ≤ T.val) {u : Lp Z p (timeMeasure T)} (hu : u ∈ F) :
    edist (∫ t in Ioo (a+h) (a+d+h), u t) (∫ t in Ioo a (a+d), u t) ≤
      supTranslationNorm T p F h * ENNReal.ofReal d ^ (1 - 1 / p.toReal) := by
  have hm := shiftCell a (a+d) h
  have hem : MeasurableEmbedding (fun x => x + h) :=
    (MeasurableEquiv.addRight h).measurableEmbedding
  have hi := (hm.integrable_comp (Lp.stronglyMeasurable u).aestronglyMeasurable).mpr (intCell u (by linarith) hb)
  change Integrable (fun x => u (x+h)) _ at hi
  have hj := intCell u ha (show a+d ≤ T.val by linarith)
  have hs := (hi.sub hj).aestronglyMeasurable
  rw [← hm.integral_comp hem u, edist_eq_enorm_sub, ← integral_sub hi hj]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  erw [← eLpNorm_one_eq_lintegral_enorm hs]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ p) hs).trans ?_
  simp only [Measure.restrict_apply_univ, Real.volume_Ioo, add_sub_cancel_left,
    ENNReal.toReal_one, div_one]
  apply mul_le_mul_left
  refine le_trans ?_ (le_iSup₂ (f := fun v _ => translationNorm T p v h) u hu)
  exact eLpNorm_mono_measure _ (Measure.restrict_mono (Ioo_subset_Ioo ha (by linarith)) le_rfl)

-- A small inward shift approximates either endpoint integral uniformly.
private lemma cellTB (hi : Interior T p F) (hs : Small T p F)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hdT : d < T.val) (hb : a+d ≤ T.val) :
    TotallyBounded ((fun u : Lp Z p (timeMeasure T) => ∫ t in Ioo a (a+d), u t) '' F) := by
  apply approxTB
  intro ε he
  have hq : 0 ≤ 1 - 1 / p.toReal := by
    by_cases ht : p = ∞
    · simp [ht]
    have hp := ENNReal.toReal_mono ht (Fact.out : 1 ≤ p)
    simp only [ENNReal.toReal_one] at hp
    exact sub_nonneg.mpr (div_le_self zero_le_one hp)
  have ht := ENNReal.Tendsto.mul_const hs
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg hq (ENNReal.ofReal_ne_top (r := d))))
  rw [zero_mul] at ht
  obtain ⟨h,hε,h0,hlt⟩ := ((ENNReal.tendsto_nhds_zero.mp ht ε he).and
    (Eventually.and (eventually_mem_nhdsWithin) (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (sub_pos.mpr hdT))))).exists
  change 0 < h at h0
  change h < T.val - d at hlt
  by_cases h1 : a+d < T.val
  · by_cases h2 : 0 < a
    · exact ⟨_,(hi a _ h2 (by linarith) h1).totallyBounded.subset subset_closure,
        fun u hu => ⟨_,mem_image_of_mem _ hu,by simp⟩⟩
    refine ⟨_,(hi (a+h) (a+d+h) (by linarith) (by linarith) (by linarith)).totallyBounded.subset
      subset_closure, fun u hu => ⟨_,mem_image_of_mem _ hu,?_⟩⟩
    rw [edist_comm]
    exact (shiftBound ha h0 (by linarith) hu).trans hε
  refine ⟨_,(hi (a-h) (a-h+d) (by linarith) (by linarith) (by linarith)).totallyBounded.subset
    subset_closure, fun u hu => ⟨_,mem_image_of_mem _ hu,?_⟩⟩
  have H := shiftBound (a := a-h) (d := d) (by linarith) h0 (by linarith) hu
  rw [sub_add_cancel, show a-h+d+h = a+d by ring] at H
  exact H.trans hε


private def cell {N : ℕ} (d : ℝ) (i : Fin N) := Ioo (i.val*d) (i.val*d+d)

private lemma cellEnd {N : ℕ} {d : ℝ} (hd : 0 < d) (he : N*d = T.val)
    (i : Fin N) : i.val*d+d ≤ T.val := by
  rw [← he]
  simpa [add_mul] using mul_le_mul_of_nonneg_right
    (show (i.val:ℝ)+1 ≤ N by exact_mod_cast i.isLt) hd.le

private lemma cellUnique {N : ℕ} {d x : ℝ} (hd : 0 < d) {i j : Fin N}
    (hi : x ∈ cell d i) (hj : x ∈ cell d j) : i = j := by
  have aux : ∀ k l : Fin N, x ∈ cell d k → x ∈ cell d l → ¬ k.val < l.val := by
    intro k l hk hl h
    have h' := mul_le_mul_of_nonneg_right (show (k.val:ℝ)+1 ≤ l.val by exact_mod_cast h) hd.le
    rw [add_mul,one_mul] at h'
    exact (hk.2.trans_le h').not_ge hl.1.le
  exact Fin.ext (le_antisymm (not_lt.mp (aux j i hj hi)) (not_lt.mp (aux i j hi hj)))

private lemma stepFamily (hi : Interior T p F) (hs : Small T p F) {N : ℕ} {d : ℝ}
    (hd : 0 < d) (hdT : d < T.val) (he : N*d = T.val) :
    ∃ P : Lp Z p (timeMeasure T) → Lp Z p (timeMeasure T),
      (∀ u, ∀ i : Fin N, ∀ᵐ t ∂volume.restrict (cell d i),
        P u t = d⁻¹ • ∫ s in cell d i, u s) ∧ TotallyBounded (P '' F) := by
  let A (i : Fin N) (u : Lp Z p (timeMeasure T)) := ∫ s in cell d i, u s
  let B (i : Fin N) (z : Z) : Lp Z p (timeMeasure T) :=
    indicatorConstLp p (show MeasurableSet (cell d i) from measurableSet_Ioo)
      (measure_ne_top _ _) z
  have hc (i : Fin N) : Continuous (B i) := by
    let k := (timeMeasure T).real (cell d i) ^ (1 / p.toReal)
    apply LipschitzWith.continuous (K := ⟨k, by unfold k; positivity⟩)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm,mul_comm]
    unfold B
    rw [indicatorConstLp_sub]
    exact norm_indicatorConstLp_le
  let G (v : Fin N → Z) := ∑ i, B i (d⁻¹ • v i)
  have hg : Continuous G := continuous_finsetSum _ fun i _ =>
    (hc i).comp (continuous_const.smul (continuous_apply i))
  let P (u : Lp Z p (timeMeasure T)) := G (fun i => A i u)
  refine ⟨P,?_,?_⟩
  · intro u i
    have hm : volume.restrict (cell d i) ≤ timeMeasure T :=
      Measure.restrict_mono (Ioo_subset_Ioo (by positivity) (cellEnd hd he i)) le_rfl
    have hB : ∀ᵐ t ∂timeMeasure T, ∀ j : Fin N, B j (d⁻¹ • A j u) t =
        (cell d j).indicator (fun _ => d⁻¹ • A j u) t :=
      ae_all_iff.mpr fun j => indicatorConstLp_coeFn
    filter_upwards [ae_restrict_mem (show MeasurableSet (cell d i) from measurableSet_Ioo),
      ae_mono hm hB, ae_mono hm (Lp.coeFn_fun_finsetSum Finset.univ
        (fun j => B j (d⁻¹ • A j u)))] with t ht hbt hsum
    refine hsum.trans ?_
    simp only [hbt]
    rw [Finset.sum_eq_single i, indicator_of_mem ht]
    · intro j _ hj
      exact indicator_of_notMem (fun h => hj (cellUnique hd h ht)) _
    · simp
  · have hk (i : Fin N) : IsCompact (closure (A i '' F)) :=
      isCompact_iff_totallyBounded_isComplete.mpr
        ⟨(cellTB hi hs (by positivity) hd hdT (cellEnd hd he i)).closure,isClosed_closure.isComplete⟩
    apply ((isCompact_univ_pi hk).image hg).totallyBounded.subset
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨fun i => A i u, fun i _ => subset_closure (mem_image_of_mem _ hu),rfl⟩


private def forward (d : ℝ) (u : ℝ → Z) (φ : ℝ≥0∞ → ℝ≥0∞) (t s : ℝ) :=
  (Ioo t (d+t)).indicator (fun y => φ ‖u y - u t‖ₑ) s

omit [NormedSpace ℝ Z] [CompleteSpace Z] in
private lemma forwardMeas {u : ℝ → Z} (hu : StronglyMeasurable u)
    {φ : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable φ) (d : ℝ) :
    Measurable (Function.uncurry (forward d u φ)) := by
  exact (hf.comp ((hu.comp_measurable measurable_snd).sub
    (hu.comp_measurable measurable_fst)).enorm).indicator
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_const.add measurable_fst)))

omit [NormedSpace ℝ Z] [CompleteSpace Z] in
private lemma forwardBound {u : ℝ → Z} (hu : StronglyMeasurable u)
    {φ : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable φ) {d : ℝ} {C : ℝ≥0∞}
    (hc : ∀ h ∈ Ioo 0 d, (∫⁻ t in translationInterval T h,
      φ ‖u (t+h) - u t‖ₑ) ≤ C) :
    (∫⁻ t, ∫⁻ s, forward d u φ t s ∂timeMeasure T ∂timeMeasure T) ≤
      C * ENNReal.ofReal d := by
  let G (t h : ℝ) := (timeInterval T).indicator (fun y => φ ‖u y - u t‖ₑ) (h+t)
  have hg : Measurable (Function.uncurry G) :=
    (hf.comp ((hu.comp_measurable (measurable_snd.add measurable_fst)).sub
      (hu.comp_measurable measurable_fst)).enorm).indicator
      (measurableSet_Ioo.preimage (measurable_snd.add measurable_fst))
  have eq (t : ℝ) : (∫⁻ s, forward d u φ t s ∂timeMeasure T) =
      ∫⁻ h in Ioo 0 d, G t h := by
    have hm := shiftCell 0 d t
    rw [zero_add] at hm
    unfold forward timeMeasure
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_comm, ← Measure.restrict_restrict (show MeasurableSet (timeInterval T) from measurableSet_Ioo),
      ← lintegral_indicator (show MeasurableSet (timeInterval T) from measurableSet_Ioo)]
    exact (hm.lintegral_comp_emb (MeasurableEquiv.addRight t).measurableEmbedding _).symm
  simp_rw [eq]
  rw [lintegral_lintegral_swap hg.aemeasurable]
  calc
    _ ≤ ∫⁻ _ in Ioo (0:ℝ) d, C := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
      apply le_trans _ (hc h hh)
      have eq' : translationInterval T h = timeInterval T ∩ Ioo 0 (T.val-h) := by
        exact (inter_eq_right.mpr (Ioo_subset_Ioo le_rfl (sub_le_self _ hh.1.le))).symm
      rw [eq',inter_comm, ← Measure.restrict_restrict measurableSet_Ioo,
        ← lintegral_indicator measurableSet_Ioo]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (show MeasurableSet (timeInterval T) from measurableSet_Ioo)]
        with t ht
      have e : h+t ∈ timeInterval T ↔ t ∈ Ioo 0 (T.val-h) := by
        have ht0 := ht.1
        have hh0 := hh.1
        simp only [timeInterval,mem_Ioo]
        constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
      by_cases hy : h+t ∈ timeInterval T
      · simp [G,e.mp hy,add_comm h t,show t+h ∈ timeInterval T by rwa [add_comm]]
      · rw [show G t h = 0 from indicator_of_notMem hy _]; exact bot_le
    _ = _ := by simp [Real.volume_Ioo]


-- Integrate both orientations of a pair. The diagonal contributes zero.
omit [Fact (1 ≤ p)] in
private lemma pairBound {N : ℕ} {d : ℝ} (hd : 0 < d) (he : N*d = T.val)
    (u v : Lp Z p (timeMeasure T))
    (hv : ∀ i : Fin N, ∀ᵐ t ∂volume.restrict (cell d i),
        v t = d⁻¹ • ∫ s in cell d i, u s)
    {φ : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable φ) (hz : φ 0 = 0) {C : ℝ≥0∞}
    (hc : ∀ h ∈ Ioo 0 d, (∫⁻ t in translationInterval T h,
      φ ‖u (t+h) - u t‖ₑ) ≤ C)
    (hj : ∀ (i : Fin N) (x : Z), φ ‖x - d⁻¹ • ∫ s in cell d i, u s‖ₑ * ENNReal.ofReal d ≤
      ∫⁻ s in cell d i, φ ‖x - u s‖ₑ) :
    (∫⁻ t, φ ‖u t - v t‖ₑ ∂timeMeasure T) ≤ 2*C := by
  let K := forward d u φ
  have hk : Measurable (Function.uncurry K) := forwardMeas (Lp.stronglyMeasurable u) hf d
  have hk' : Measurable (Function.uncurry (fun t s => K s t)) := hk.comp measurable_swap
  have H := forwardBound (Lp.stronglyMeasurable u) hf hc
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hd).ne'
    ENNReal.ofReal_ne_top).mp
  erw [← lintegral_mul_const _ (hf.comp ((Lp.stronglyMeasurable u).sub
    (Lp.stronglyMeasurable v)).enorm)]
  calc
    _ ≤ ∫⁻ t, ∫⁻ s, K t s + K s t ∂timeMeasure T ∂timeMeasure T := by
      apply lintegral_mono_ae
      apply (ae_restrict_iff' (show MeasurableSet (timeInterval T) from measurableSet_Ioo)).mpr
      have hv' : ∀ᵐ t ∂volume, ∀ i : Fin N, t ∈ cell d i →
          v t = d⁻¹ • ∫ s in cell d i, u s :=
        ae_all_iff.mpr fun i => (ae_restrict_iff' measurableSet_Ioo).mp (hv i)
      have hn : ∀ᵐ t ∂volume, ∀ i : Fin N, t ≠ i.val*d :=
        ae_all_iff.mpr fun i => by simp [ae_iff]
      filter_upwards [hv',hn] with t ht hn' htT
      have ht0 := htT.1
      have h0 : 0 ≤ t/d := by positivity
      let i : Fin N := ⟨⌊t/d⌋₊, (Nat.floor_lt h0).mpr ((div_lt_iff₀ hd).mpr
        (he.symm ▸ htT.2))⟩
      have hti : t ∈ cell d i := by
        refine ⟨lt_of_le_of_ne ((le_div_iff₀ hd).mp (Nat.floor_le h0)) (hn' i).symm,?_⟩
        simpa [i,add_mul] using (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (t/d))
      simp only [Function.comp_apply,Pi.sub_apply]
      rw [ht i hti]
      apply (hj i (u t)).trans
      apply le_trans _ (lintegral_mono_set (show cell d i ⊆ timeInterval T from
        Ioo_subset_Ioo (by positivity) (cellEnd hd he i)))
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (show MeasurableSet (cell d i) from measurableSet_Ioo)]
        with s hs
      rcases lt_trichotomy t s with h|rfl|h
      · have h1 := hti.1
        have h2 := hs.2
        apply le_add_right
        unfold K forward
        rw [indicator_of_mem (show s ∈ Ioo t (d+t) from ⟨h,by linarith⟩),enorm_sub_rev]
      · simp [hz]
      · have h1 := hs.1
        have h2 := hti.2
        apply le_add_left
        unfold K forward
        rw [indicator_of_mem (show t ∈ Ioo s (d+s) from ⟨h,by linarith⟩)]
    _ ≤ _ := by
      have hm (t : ℝ) : Measurable (K t) := hk.comp (measurable_const.prodMk measurable_id)
      simp_rw [lintegral_add_left (hm _)]
      rw [lintegral_add_left hk.lintegral_prod_right, lintegral_lintegral_swap hk'.aemeasurable,
        two_mul,add_mul]
      exact add_le_add H H


private lemma averageBound {N : ℕ} {d : ℝ} (hd : 0 < d) (he : N*d = T.val)
    (u : Lp Z p (timeMeasure T)) (i : Fin N) (x : Z) :
    ‖x - d⁻¹ • ∫ s in cell d i, u s‖ₑ * ENNReal.ofReal d ≤
      ∫⁻ s in cell d i, ‖x - u s‖ₑ := by
  have h := intCell (a := i.val*d) u (by positivity) (cellEnd hd he i)
  have hc : Integrable (fun _ : ℝ => x) (volume.restrict (cell d i)) := by
    unfold cell
    exact integrable_const _
  have H := enorm_integral_le_lintegral_enorm (μ := volume.restrict (cell d i))
    (fun s => x - u s)
  have hv : volume.real (cell d i) = d := by
    rw [cell,Real.volume_real_Ioo,add_sub_cancel_left,max_eq_left hd.le]
  rw [integral_sub hc h, setIntegral_const,hv] at H
  rw [mul_comm, ← Real.enorm_of_nonneg hd.le, ← enorm_smul, smul_sub,
    smul_inv_smul₀ hd.ne']
  exact H

-- Hölder on one cell gives Jensen for the power of the norm.
private lemma powerBound {N : ℕ} {d : ℝ} (hd : 0 < d) (he : N*d = T.val)
    (hp : p ≠ ∞) (u : Lp Z p (timeMeasure T)) (i : Fin N) (x : Z) :
    ‖x - d⁻¹ • ∫ s in cell d i, u s‖ₑ ^ p.toReal * ENNReal.ofReal d ≤
      ∫⁻ s in cell d i, ‖x - u s‖ₑ ^ p.toReal := by
  have h0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq := ENNReal.toReal_pos h0 hp
  have hm : AEStronglyMeasurable (fun s => x - u s) (volume.restrict (cell d i)) :=
    (stronglyMeasurable_const.sub (Lp.stronglyMeasurable u)).aestronglyMeasurable
  have H := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ p) hm
  rw [eLpNorm_one_eq_lintegral_enorm hm,eLpNorm_eq_lintegral_rpow_enorm_toReal h0 hp hm,
    Measure.restrict_apply_univ,show volume (cell d i) = ENNReal.ofReal d by
      rw [cell,Real.volume_Ioo,add_sub_cancel_left], ENNReal.toReal_one,div_one] at H
  have hD := (ENNReal.ofReal_pos.mpr hd).ne'
  have hD' := ENNReal.ofReal_ne_top (r := d)
  apply (ENNReal.rpow_le_rpow_iff (show 0 < 1 / p.toReal by positivity)).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one]
  apply (ENNReal.mul_le_mul_iff_left
    (ENNReal.rpow_pos (p := 1 - 1/p.toReal) (ENNReal.ofReal_pos.mpr hd) hD').ne'
    (ENNReal.rpow_ne_top_of_nonneg (by
      have h1 := ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
      rw [ENNReal.toReal_one] at h1
      exact sub_nonneg.mpr (div_le_self zero_le_one h1)) hD')).mp
  rw [mul_assoc, ← ENNReal.rpow_add _ _ hD hD',add_sub_cancel,ENNReal.rpow_one]
  exact (averageBound hd he u i x).trans H

-- At infinity apply the pair estimate to the excess over the modulus.
private lemma excessBound {N : ℕ} {d : ℝ} (hd : 0 < d) (he : N*d = T.val)
    (u : Lp Z p (timeMeasure T)) (M : ℝ≥0∞) (i : Fin N) (x : Z) :
    (‖x - d⁻¹ • ∫ s in cell d i, u s‖ₑ - M) * ENNReal.ofReal d ≤
      ∫⁻ s in cell d i, ‖x - u s‖ₑ - M := by
  rw [ENNReal.sub_mul (by intros; exact ENNReal.ofReal_ne_top),tsub_le_iff_right]
  apply (averageBound hd he u i x).trans
  have h : (∫⁻ _ in cell d i, M) = M * ENNReal.ofReal d := by
    simp [cell,Real.volume_Ioo]
  rw [← h, ← lintegral_add_right _ measurable_const]
  exact lintegral_mono fun _ => le_tsub_add


private lemma modBound {d h : ℝ} (hd : d < T.val) (hh : h ∈ Ioo 0 d)
    {u : Lp Z p (timeMeasure T)} (hu : u ∈ F) :
    translationNorm T p u h ≤ translationModulus T p F d := by
  unfold translationModulus supTranslationNorm
  exact le_iSup_of_le h (le_iSup_of_le (show h ∈ Ioc 0 d from ⟨hh.1,hh.2.le⟩)
    (le_iSup_of_le hd (le_iSup_of_le u (le_iSup_of_le hu le_rfl))))

private lemma partitionError {N : ℕ} {d : ℝ} (hd : 0 < d) (hdT : d < T.val)
    (he : N*d = T.val) (u v : Lp Z p (timeMeasure T)) (hu : u ∈ F)
    (hv : ∀ i : Fin N, ∀ᵐ t ∂volume.restrict (cell d i),
        v t = d⁻¹ • ∫ s in cell d i, u s) :
    edist u v ≤ (2 : ℝ≥0∞) ^ (1 / p.toReal) * translationModulus T p F d := by
  rw [Lp.edist_def]
  have hm := ((Lp.stronglyMeasurable u).sub (Lp.stronglyMeasurable v))
  have hm' (h : ℝ) : StronglyMeasurable (translationDifference u h) :=
    ((Lp.stronglyMeasurable u).comp_measurable
      (measurable_id.add measurable_const)).sub (Lp.stronglyMeasurable u)
  by_cases hp : p = ∞
  · subst p
    let M := translationModulus T ∞ F d
    have hc (h : ℝ) (hh : h ∈ Ioo 0 d) :
        (∫⁻ t in translationInterval T h, ‖u (t+h) - u t‖ₑ - M) ≤ 0 := by
      have H : eLpNorm (translationDifference u h) ∞
          (volume.restrict (translationInterval T h)) ≤ M := modBound hdT hh hu
      rw [eLpNorm_exponent_top (hm' h).aestronglyMeasurable] at H
      apply le_of_eq
      apply (lintegral_eq_zero_iff ((hm' h).enorm.sub_const M)).mpr
      filter_upwards [ae_le_eLpNormEssSup (f := translationDifference u h)] with t ht
      exact tsub_eq_zero_of_le (ht.trans H)
    have H := pairBound hd he u v hv (φ := fun x => x - M)
      (measurable_id.sub_const M) (by simp) hc (excessBound hd he u M)
    rw [mul_zero,nonpos_iff_eq_zero] at H
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable, ENNReal.toReal_top, div_zero,
      ENNReal.rpow_zero,one_mul]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards [(lintegral_eq_zero_iff (hm.enorm.sub_const M)).mp H] with t ht
    exact tsub_eq_zero_iff_le.mp ht
  · have h0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    have hq := ENNReal.toReal_pos h0 hp
    let M := translationModulus T p F d
    have hc (h : ℝ) (hh : h ∈ Ioo 0 d) :
        (∫⁻ t in translationInterval T h, ‖u (t+h) - u t‖ₑ ^ p.toReal) ≤ M ^ p.toReal := by
      have H : eLpNorm (translationDifference u h) p
          (volume.restrict (translationInterval T h)) ≤ M := modBound hdT hh hu
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 hp (hm' h).aestronglyMeasurable] at H
      have H' := ENNReal.rpow_le_rpow H hq.le
      rw [← ENNReal.rpow_mul,one_div_mul_cancel hq.ne', ENNReal.rpow_one] at H'
      exact H'
    have H := pairBound hd he u v hv (φ := fun x => x ^ p.toReal)
      (measurable_id.pow_const _) (ENNReal.zero_rpow_of_pos hq) hc (powerBound hd he hp u)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 hp hm.aestronglyMeasurable]
    have H' := ENNReal.rpow_le_rpow H (show 0 ≤ 1 / p.toReal by positivity)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq.ne', ENNReal.rpow_one] at H'
    exact H'

theorem intervalPartition : partitionType.{u} := by
  intro T p hp Z _ _ _ F hi hs N hn
  let d := T.val / N
  have hN : (1:ℝ) < N := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := zero_lt_one.trans hN
  have hd : 0 < d := div_pos T.property hN'
  have hdT : d < T.val := div_lt_self T.property hN
  have he : N*d = T.val := mul_div_cancel₀ _ hN'.ne'
  obtain ⟨P,hP,hb⟩ := stepFamily hi hs hd hdT he
  exact ⟨P,fun u _ => hP u,hb,fun u hu => partitionError hd hdT he u (P u) hu (hP u)⟩

theorem intervalCompact : compactType.{u} := by
  intro T p hp Z _ _ _ F hi hs
  exact compact_of_partitions hs (intervalPartition T p F hi hs)

end FourVolumes.EQ01

