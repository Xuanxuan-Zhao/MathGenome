import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.CubeVector
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D02_01
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Weighted.QuantitativeMaximal
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Weighted.RubioExtrapolation
import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.CubeGeometry

noncomputable section
open MeasureTheory ProbabilityTheory Filter AN06.Geometry AN06.Weighted
open scoped ENNReal NNReal Topology
open P102.Specs.U3 (Euclidean)
open Specs.JointAnalysis.AN11.Diagonal Specs.JointAnalysis.AN11.CubeVector
open Specs.FourierAN06.Weighted
namespace JointAnalysis.AN11.CubeVector

variable {d : ℕ} {w : Euclidean d → ℝ} {p : ℝ}

private lemma box_ae (Q : Cube d) :
    box 1 Q.1 (Q.2.val / 2) =ᵐ[volume] cubeSet Q := by
  have he : box 1 Q.1 (Q.2.val / 2) = interior (cubeSet Q) := by
    rw [interior_cubeSet]
    ext y
    simp only [box, sides, Pi.one_apply, Real.rpow_one, interval, ← Real.ball_eq_Ioo,
      Metric.mem_ball, Real.dist_eq, openCubeSet, Set.mem_ofPred_eq]
  rw [he]
  have h := volume_frontier_cubeSet Q
  rw [frontier, (isCompact_cubeSet Q).isClosed.closure_eq] at h
  exact EventuallyLE.antisymm (Eventually.of_forall fun _ => @interior_subset _ _ (cubeSet Q) _) (ae_le_set.mpr h)

private lemma avg (Q : Cube d) (g : Euclidean d → ℝ≥0∞) :
    (∫⁻ y, g y ∂cond volume (box 1 Q.1 (Q.2.val / 2))) =
    (∫⁻ y in cubeSet Q, g y) / volume (cubeSet Q) := by
  rw [ProbabilityTheory.cond, measure_congr (box_ae Q), Measure.restrict_congr_set (box_ae Q),
    lintegral_smul_measure, ENNReal.div_eq_inv_mul, smul_eq_mul]

private lemma ap [NeZero d] (hw : Ah 1 p w) : IsAp p w := by
  have hp := sub_pos.mpr hw.1
  have hw' := hw.2.1
  have hfin : apCharacteristic p w < ⊤ := by
    rw [apCharacteristic, ite_eq_right hw.1.ne']
    refine lt_of_le_of_lt (iSup_le fun Q => ?_) hw.2.2
    refine le_iSup_of_le Q.1 (le_iSup_of_le (Q.2.val / 2)
      (le_iSup_of_le (half_pos Q.2.property) ?_))
    unfold characteristic eLpNorm'
    simp only [ENNReal.rpow_one, one_div, inv_one, inv_inv]
    rw [avg, avg]
    apply le_of_eq
    congr 1
    · unfold weightAverage
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae hw'.2] with x hx
      exact (Real.enorm_eq_ofReal hx.le).symm
    · unfold weightAverage
      congr 2
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae hw'.2] with x hx
      simp only [dualWeight, one_div, Real.rpow_neg hx.le, Real.enorm_eq_ofReal
        (inv_nonneg.mpr hx.le), ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hx.le)
          (inv_nonneg.mpr hp.le), Real.inv_rpow hx.le]
  refine ⟨hw.1.le, ⟨NeZero.pos _, ?_, hw'.2⟩, hfin⟩
  intro x
  let Q : Cube d := (x, ⟨2, by norm_num⟩)
  have hn : cubeSet Q ∈ 𝓝 x := by
    rw [← mem_interior_iff_mem_nhds, interior_cubeSet]
    intro i
    simp [Q]
  refine ⟨cubeSet Q, hn, hw'.1.aestronglyMeasurable.restrict, ?_⟩
  rw [apCharacteristic, ite_eq_right hw.1.ne', iSup_lt_iff] at hfin
  have hd : weightAverage (dualWeight p w) Q ≠ 0 := by
    have hm : AEMeasurable (dualWeight p w) volume := hw'.1.pow_const _
    have hac := withDensity_absolutelyContinuous' hm.ennreal_ofReal
      (hw'.2.mono fun y hy => (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hy _)).ne')
    rw [weightAverage_eq_measure_div]
    exact (ENNReal.div_pos_iff.mpr ⟨fun h => (Measure.measure_pos_of_mem_nhds volume hn).ne'
      (hac h), (isCompact_cubeSet Q).measure_lt_top.ne⟩).ne'
  obtain ⟨b,hb,h⟩ := hfin
  have hf := (h Q).trans_lt hb
  have ha : weightAverage w Q < ⊤ := by
    rcases ENNReal.mul_lt_top_iff.mp hf with h|h|h
    · exact h.1
    · simp [h]
    · exact False.elim ((ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hd) hp.le).ne' h)
  change (∫⁻ y in cubeSet Q, ‖w y‖ₑ) < ⊤
  have he : (∫⁻ y in cubeSet Q, ‖w y‖ₑ) = ∫⁻ y in cubeSet Q, ENNReal.ofReal (w y) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hw'.2] with y hy
    exact Real.enorm_eq_ofReal hy.le
  rw [he]
  by_contra! ht
  rw [weightAverage, top_unique ht, ENNReal.top_div_of_ne_top
    (isCompact_cubeSet Q).measure_lt_top.ne] at ha
  exact lt_irrefl _ ha

private def centered (x : Euclidean d) (r : ℝ) (hr : 0 < r) : Cube d :=
  (x, ⟨2*r, by positivity⟩)

private lemma max_eq (f : Euclidean d → ℂ) (x : Euclidean d) :
    maximal 1 f x = ⨆ r : ℝ, ⨆ hr : 0 < r, absAverage f (centered x r hr) := by
  unfold maximal
  refine iSup_congr fun r => iSup_congr fun hr => ?_
  simpa only [absAverage, centered, mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using
    avg (centered x r hr) (fun y => ‖f y‖ₑ)

private lemma dom (f : Euclidean d → ℂ) (x : Euclidean d) :
    maximal 1 f x ≤ cubeMaximal f x := by
  rw [max_eq]
  refine iSup₂_le fun r hr => le_iSup₂_of_le (centered x r hr) ?_ le_rfl
  intro i
  simp [centered, hr.le]

private lemma meas (f : Euclidean d → ℂ) : Measurable (maximal 1 f) := by
  suffices LowerSemicontinuous (maximal 1 f) from this.measurable
  intro x b hb
  change b < maximal 1 f x at hb
  rw [max_eq, lt_iSup_iff] at hb
  obtain ⟨r,hr⟩ := hb
  obtain ⟨hr,hb⟩ := lt_iSup_iff.mp hr
  let R := fun z => r + ‖z-x‖
  have hR (z) : 0 < R z := add_pos_of_pos_of_nonneg hr (norm_nonneg _)
  let Q := fun z => centered z (R z) (hR z)
  have hx : Q x = centered x r hr := by simp [Q, R, centered]
  rw [← hx, absAverage] at hb
  have hn (z) : volume (cubeSet (Q z)) ≠ 0 := by
    rw [volume_cubeSet]
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr (Q z).2.property).ne'
  have ht (z) : volume (cubeSet (Q z)) ≠ ⊤ := (isCompact_cubeSet (Q z)).measure_lt_top.ne
  have hc : Continuous (fun z => volume (cubeSet (Q z))) := by
    simp only [volume_cubeSet, Q, centered, R]
    exact (ENNReal.continuous_pow d).comp (ENNReal.continuous_ofReal.comp (show Continuous (fun z => 2 * (r + ‖z-x‖)) by fun_prop))
  have hl := ENNReal.Tendsto.const_mul (a := b) (hc.tendsto x) (.inl (hn x))
  filter_upwards [hl.eventually (gt_mem_nhds
    ((ENNReal.lt_div_iff_mul_lt (.inl (hn x)) (.inl (ht x))).mp hb))] with z hz
  rw [max_eq]
  refine lt_of_lt_of_le ?_ (le_iSup₂ (R z) (hR z))
  change b < absAverage f (Q z)
  rw [absAverage, ENNReal.lt_div_iff_mul_lt (.inl (hn z)) (.inl (ht z))]
  refine hz.trans_le (lintegral_mono_set ?_)
  rw [hx]
  intro y hy i
  have h := hy i
  have h' : |z i - x i| ≤ ‖z - x‖ := PiLp.norm_apply_le (z-x) i
  simp only [Q, centered, R] at h ⊢
  rw [abs_le] at h h' ⊢
  constructor <;> linarith

private lemma scalarAux [NeZero d] (hp : 1 < p) (B : ℝ≥0) (hB : 1 ≤ B) :
    ∃ C : ℝ≥0, ∀ w : Euclidean d → ℝ, IsAp p w → apCharacteristic p w ≤ B →
    ∀ f : Euclidean d → ℂ, MemLp f (.ofReal p) (weighted w) →
    MemLp (maximal 1 f) (.ofReal p) (weighted w) ∧
    eLpNorm (maximal 1 f) (.ofReal p) (weighted w) ≤ C * eLpNorm f (.ofReal p) (weighted w) := by
  obtain ⟨C, -, hC⟩ := cubeMaximal_quantitative_bound (NeZero.pos d) hp B hB
  refine ⟨C, fun w hw hb f hf => ?_⟩
  have h := (eLpNorm_mono_enorm (μ := weighted w) (p := ENNReal.ofReal p)
    (f := maximal 1 f) (g := cubeMaximal f) (meas f).aestronglyMeasurable (fun x => by simpa using dom f x)).trans
    (hC w hw hb f hf)
  exact ⟨h.trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top), h⟩

private lemma cap (hw : IsAp p w) :
    apCharacteristic p w ≤ ((max 1 (apCharacteristic p w).toNNReal : ℝ≥0) : ℝ≥0∞) := by
  exact (ENNReal.coe_toNNReal hw.2.2.ne).symm.le.trans (ENNReal.coe_le_coe.mpr (le_max_right _ _))

theorem scalar : scalarType := by
  intro d hd h w hw
  obtain ⟨C,hC⟩ := scalarAux (d := d) hw.1 _ (le_max_left 1 (apCharacteristic h w).toNNReal)
  exact ⟨C, hC w (ap hw) (cap (ap hw))⟩

private lemma control [NeZero d] (hp : 1 < p) :
    ∃ Φ : ℝ≥0 → ℝ≥0, Monotone Φ ∧ ∀ w : Euclidean d → ℝ, IsAp p w →
    ∀ f : Euclidean d → ℂ, MemLp f (.ofReal p) (weighted w) →
    eLpNorm (maximal 1 f) (.ofReal p) (weighted w) ^ p ≤
      (Φ (apCharacteristic p w).toNNReal : ℝ≥0∞) * eLpNorm f (.ofReal p) (weighted w) ^ p := by
  choose C hC using fun n : ℕ => scalarAux (d := d) hp (n+1) (by simp)
  let Φ := fun t : ℝ≥0 => (Finset.range (⌈t⌉₊+1)).sup (fun n => C n ^ p)
  refine ⟨Φ, fun a b hab => Finset.sup_mono (Finset.range_mono
    (Nat.add_le_add_right (Nat.ceil_mono hab) 1)), ?_⟩
  intro w hw f hf
  let t := (apCharacteristic p w).toNNReal
  have hb : apCharacteristic p w ≤ ((↑⌈t⌉₊ + 1 : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.coe_toNNReal hw.2.2.ne).symm.le.trans (ENNReal.coe_le_coe.mpr
      ((Nat.le_ceil t).trans (le_add_of_nonneg_right zero_le_one)))
  have hp' := (zero_lt_one.trans hp).le
  have h := ENNReal.rpow_le_rpow (hC _ w hw hb f hf).2 hp'
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp', ← ENNReal.coe_rpow_of_nonneg _ hp'] at h
  exact h.trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun n => C n ^ p) (Finset.mem_range.mpr (Nat.lt_succ_self ⌈t⌉₊)))) _)

variable {ι : Type} [Countable ι] {u : ℝ≥0∞}

private lemma seqMeas {v : ι → Euclidean d → ℝ≥0∞}
    (hv : ∀ i, AEMeasurable (v i) volume) :
    AEMeasurable (fun x => seqNorm u (fun i => v i x)) volume := by
  by_cases h : u = ∞
  · simp only [seqNorm, h, ↓reduceIte]
    exact AEMeasurable.iSup hv
  simp only [seqNorm, h, ↓reduceIte]
  exact (AEMeasurable.tsum (fun i => (hv i).pow_const u.toReal)).pow_const _

private lemma moment {E : Type} [TopologicalSpace E] [ContinuousENorm E]
    (hu : u ≠ ∞) (hp : 0 < u.toReal) (w : Euclidean d → ℝ)
    (v : ι → Euclidean d → E) (hv : ∀ i, AEStronglyMeasurable (v i) volume) :
    weightedMoment u.toReal w (fun x => seqNorm u (fun i => ‖v i x‖ₑ)) =
    ∑' i, eLpNorm (v i) (.ofReal u.toReal) (weighted w) ^ u.toReal := by
  have hm (i) := (hv i).mono_ac (show weighted w ≪ volume from withDensity_absolutelyContinuous _ _)
  unfold weightedMoment
  simp only [seqNorm, hu, ↓reduceIte, one_div, ENNReal.rpow_inv_rpow hp.ne']
  change (∫⁻ x, ∑' i, ‖v i x‖ₑ ^ u.toReal ∂weighted w) = _
  rw [lintegral_tsum (fun i => (hm i).enorm.pow_const u.toReal)]
  refine tsum_congr fun i => ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top (hm i), ENNReal.toReal_ofReal hp.le, one_div,
    ENNReal.rpow_inv_rpow hp.ne']

private lemma finiteVector [NeZero d] (hw : Ah 1 p w) (hu : u ≠ ∞) (hu' : 1 < u.toReal) :
    ∃ C : ℝ≥0, ∀ {ι : Type} [Countable ι] (f : ι → Euclidean d → ℂ),
    (∀ i, AEStronglyMeasurable (f i) volume) →
    let G := fun x => seqNorm u (fun i => ‖f i x‖ₑ)
    let F := fun x => seqNorm u (fun i => maximal 1 (f i) x)
    MemLp G (.ofReal p) (weighted w) →
    MemLp F (.ofReal p) (weighted w) ∧
    eLpNorm F (.ofReal p) (weighted w) ≤ C * eLpNorm G (.ofReal p) (weighted w) := by
  have hp := zero_lt_one.trans hu'
  obtain ⟨Φ,hΦ,hbase⟩ := control (d := d) hu'
  obtain ⟨C,-,hC⟩ := FourierAN06.Weighted.rubioExtrapolation (NeZero.pos d)
    hu' hw.1 Φ hΦ _ (le_max_left 1 (apCharacteristic p w).toNNReal)
  refine ⟨C, ?_⟩
  intro ι hι f hf G F hG
  refine hC {(F,G)} ?_ w (ap hw) (cap (ap hw)) (Set.mem_singleton _) hG
  rintro F' G' h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h : (F', G') = (F,G))
  refine ⟨seqMeas (v := fun i => maximal 1 (f i)) (fun i => (meas _).aemeasurable),
    seqMeas (v := fun i x => ‖f i x‖ₑ) (fun i => (hf i).enorm), ?_⟩
  intro W hW hfin
  have hout := moment hu hp W (fun i => maximal 1 (f i))
    (fun i => (meas _).aestronglyMeasurable)
  simp only [enorm_eq_self] at hout
  unfold F G at *
  rw [moment hu hp W f hf] at hfin
  rw [hout, moment hu hp W f hf, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => hbase W hW (f i) ?_
  exact (ENNReal.rpow_lt_top_iff_of_pos hp).mp ((ENNReal.le_tsum (f := fun j => eLpNorm (f j) (.ofReal u.toReal) (weighted W) ^ u.toReal) i).trans_lt hfin)

theorem vector : vectorType := by
  intro d hd p w hw u hu
  by_cases ht : u = ∞
  · subst u
    obtain ⟨C,hC⟩ := scalar hw
    refine ⟨C, ?_⟩
    intro ι hι f hf G F hG
    have hp := zero_lt_one.trans hw.1
    have hGm := hG.aestronglyMeasurable
    have hfinite : ∀ᵐ x ∂weighted w, G x < ∞ := by
      have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
        (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hG.eLpNorm_lt_top
      simp only [enorm_eq_self, ENNReal.toReal_ofReal hp.le] at h
      filter_upwards [ae_lt_top' (hGm.aemeasurable.pow_const p) h.ne] with x hx
      exact (ENNReal.rpow_lt_top_iff_of_pos hp).mp hx
    let g := fun x => ((G x).toReal : ℂ)
    have hgm : AEStronglyMeasurable g (weighted w) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        hGm.aemeasurable.ennreal_toReal.aestronglyMeasurable)
    have he : ∀ᵐ x ∂weighted w, ‖g x‖ₑ = G x := by
      filter_upwards [hfinite] with x hx
      rw [← ofReal_norm, show ‖g x‖ = ‖(G x).toReal‖ from Complex.norm_real _,
        Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
    have heq : eLpNorm g (.ofReal p) (weighted w) = eLpNorm G (.ofReal p) (weighted w) :=
      eLpNorm_congr_enorm_ae hgm hGm (by simpa only [enorm_eq_self] using he)
    have hg : MemLp g (.ofReal p) (weighted w) := heq.trans_lt hG.eLpNorm_lt_top
    obtain ⟨hm,hb⟩ := hC g hg
    change ∀ᵐ x ∂weightMeasure w, ‖g x‖ₑ = G x at he
    rw [(ap hw).2.1.ae_weightMeasure_eq] at he
    have hFm : AEStronglyMeasurable F (weighted w) :=
      (seqMeas (u := ∞) (v := fun i => maximal 1 (f i))
        (fun i => (meas _).aemeasurable)).aestronglyMeasurable.mono_ac
          (withDensity_absolutelyContinuous _ _)
    have hle : eLpNorm F (.ofReal p) (weighted w) ≤
        eLpNorm (maximal 1 g) (.ofReal p) (weighted w) := by
      apply eLpNorm_mono_enorm hFm
      intro x
      simp only [enorm_eq_self, F, seqNorm, ↓reduceIte]
      refine iSup_le fun i => ?_
      rw [max_eq, max_eq]
      refine iSup₂_mono fun r hr => ?_
      unfold absAverage
      apply ENNReal.div_le_div_right
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae he] with y hy
      rw [hy]
      simp only [G, seqNorm, ↓reduceIte]
      exact le_iSup (fun j => ‖f j y‖ₑ) i
    rw [heq] at hb
    exact ⟨hle.trans_lt hm.eLpNorm_lt_top, hle.trans hb⟩
  · apply finiteVector hw ht
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ht).mpr hu

end JointAnalysis.AN11.CubeVector
