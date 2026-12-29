import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.WeightPortmanteau
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.VariationDensity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.LocalizedGoodCenters
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D03_DENSITY_TRANSFER

noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace A056.Varifold

variable {N m : ℕ} {U : Set (E N)} (v : ℕ → Varifold U m) (V : Varifold U m)

private def bound (m : ℕ) (b A s : ℝ) :=
  ENNReal.ofReal b * ENNReal.ofReal (Real.exp (-(A*s))) * ω m * ENNReal.ofReal s ^ m

private lemma bound_cont (m : ℕ) (b A : ℝ) : Continuous (bound m b A) := by
  have hw : ω m ≠ ∞ := measure_ball_lt_top.ne
  unfold bound
  apply Continuous.ennreal_mul
  · apply Continuous.ennreal_mul
    · apply Continuous.ennreal_mul
      · exact continuous_const
      · exact ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun x : ℝ => Real.exp (-(A*x)))
      · exact fun _ => .inr ENNReal.ofReal_ne_top
      · exact fun _ => .inr ENNReal.ofReal_ne_top
    · exact continuous_const
    · exact fun _ => .inr hw
    · exact fun _ => .inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  · exact (ENNReal.continuous_pow m).comp ENNReal.continuous_ofReal
  · exact fun _ => .inr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  · exact fun _ => .inr (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hw)

private lemma lower_of_bound (x : U) (b A R : ℝ) (hr : 0 < R)
    (h : ∀ t ∈ Ioo 0 R, bound m b A t ≤ V.ballMass x.val t) :
    ENNReal.ofReal b ≤ V.lowerTheta x.val := by
  let f := fun t : ℝ => ENNReal.ofReal b * ENNReal.ofReal (Real.exp (-(A*t)))
  have hf : Continuous f := by
    apply Continuous.ennreal_mul continuous_const (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun x : ℝ => Real.exp (-(A*x))))
      (fun _ => .inr ENNReal.ofReal_ne_top) (fun _ => .inr ENNReal.ofReal_ne_top)
  have hl : Tendsto f (𝓝[>] 0) (𝓝 (ENNReal.ofReal b)) := by
    simpa [f] using (hf.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  unfold lowerTheta
  refine hl.liminf_eq.symm.le.trans (liminf_le_liminf ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)]
    with t ht ht'
  have hw : ω m ≠ 0 := (measure_ball_pos (euclideanVolume m) (0 : E m) one_pos).ne'
  unfold densityRatio
  rw [ENNReal.le_div_iff_mul_le (.inl (mul_ne_zero hw
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr ht).ne'))) (.inl (ENNReal.mul_ne_top
      measure_ball_lt_top.ne (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))), ← mul_assoc]
  exact h t ⟨ht,ht'⟩

private lemma compact_preimage {K : Set (E N)} (hk : IsCompact K) (hu : K ⊆ U) :
    IsCompact ((Subtype.val : U → E N) ⁻¹' K) := by
  rw [IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
  · exact hk
  · rw [Subtype.range_val]; exact hu

-- A good center arbitrarily close to x along arbitrarily late indices suffices
-- for the upper bound on a fixed intermediate compact ball.
private lemma cluster_lower
    (upper : ∀ K : Set U, IsCompact K →
      limsup (fun i => (v i).weight K) atTop ≤ V.weight K)
    (G : ℕ → Set U) (b A R : ℝ) (hr : 0 < R)
    (hg : ∀ i, ∀ y ∈ G i, ∀ s ∈ Ioo 0 R, bound m b A s ≤ (v i).ballMass y.val s)
    (x : U) (hu : ball x.val R ⊆ U)
    (hx : ∀ δ : ℝ, 0 < δ → ∃ᶠ i in atTop, ∃ y ∈ ball x δ, y ∈ G i) :
    ENNReal.ofReal b ≤ V.lowerTheta x.val := by
  apply lower_of_bound V x b A R hr
  intro t ht
  apply le_of_tendsto ((bound_cont m b A).continuousWithinAt
    (x := t) (s := Iio t)).tendsto
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1)]
    with s hst hs
  change s < t at hst
  obtain ⟨r, hsr, hrt⟩ := exists_between hst
  let K : Set U := Subtype.val ⁻¹' closedBall x.val r
  have hk : IsCompact K := compact_preimage (isCompact_closedBall _ _)
    ((closedBall_subset_ball (hrt.trans ht.2)).trans hu)
  unfold ballMass ambientWeight
  rw [Measure.map_apply measurable_subtype_coe measurableSet_ball]
  refine le_trans ?_ ((upper K hk).trans (measure_mono
    (preimage_mono (closedBall_subset_ball hrt))))
  refine le_limsup_of_frequently_le ?_
  apply (hx (r-s) (sub_pos.mpr hsr)).mono
  rintro i ⟨y, hy, hyg⟩
  apply (hg i y hyg s ⟨hs,hst.trans ht.2⟩).trans
  unfold ballMass ambientWeight
  rw [Measure.map_apply measurable_subtype_coe measurableSet_ball]
  apply measure_mono
  intro z hz
  change dist z.val x.val ≤ r
  have hzy : dist z.val y.val < s := hz
  have hyx : dist y.val x.val < r-s := hy
  exact (dist_triangle _ y.val _).trans (by linarith)

-- Each open W n misses all good centers from index n onward. Their increasing
-- union covers the bad points, so the open-set inequality controls the loss.
private lemma tail_estimate {X : Type} [MetricSpace X] [MeasurableSpace X]
    (μ : ℕ → Measure X) (μ₀ : Measure X)
    (lower : ∀ O : Set X, IsOpen O → μ₀ O ≤ liminf (fun i => μ i O) atTop)
    (O B : Set X) (ho : IsOpen O) (G : ℕ → Set X)
    (hc : ∀ x ∈ O, (∀ δ : ℝ, 0 < δ → ∃ᶠ i in atTop, ∃ y ∈ ball x δ, y ∈ G i) → x ∉ B)
    (c : ℝ≥0∞) (e : ℕ → ℝ≥0∞) (he : Tendsto e atTop (𝓝 0))
    (hd : ∀ i, μ i (O \ G i) ≤ c + e i) :
    μ₀ (O ∩ B) ≤ c := by
  let W := fun n : ℕ => O ∩ interior {x | ∀ i ≥ n, x ∉ G i}
  have hm : Monotone W := by
    intro n k hnk
    exact inter_subset_inter_right _ (interior_mono fun x hx i hi => hx i (hnk.trans hi))
  have hs : O ∩ B ⊆ ⋃ n, W n := by
    rintro x ⟨xo,xb⟩
    have h := mt (hc x xo) (not_not.mpr xb)
    simp only [not_forall, exists_prop, not_frequently, eventually_atTop] at h
    obtain ⟨δ,hδ,n,hn⟩ := h
    refine mem_iUnion.mpr ⟨n,xo,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact mem_of_superset (ball_mem_nhds x hδ) fun y hy i hi hyi => hn i hi ⟨y,hy,hyi⟩
  apply (measure_mono hs).trans
  rw [hm.measure_iUnion]
  apply iSup_le
  intro n
  apply (lower _ (ho.inter isOpen_interior)).trans
  have hl : Tendsto (fun i => c + e i) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).add he
  refine le_trans (liminf_le_liminf ?_) hl.liminf_eq.le
  filter_upwards [eventually_ge_atTop n] with i hi
  refine le_trans (measure_mono ?_) (hd i)
  exact fun x hx => ⟨hx.1, interior_subset hx.2 i hi⟩

private lemma local_transfer (hm : 1 ≤ m) (hv : WeaklyConverges atTop v V)
    (ν : ℕ → Measure U) (hν : ∀ i, (v i).HasFirstVariationNorm (ν i))
    (hbd : ∀ K : Set U, IsCompact K → (⨆ i, ν i K) < ∞)
    (b : ℝ) (hb : 0 < b) (D : ℕ → Set U)
    (he : ∀ K : Set U, IsCompact K →
      Tendsto (fun i => (v i).weight (D i ∩ K)) atTop (𝓝 0))
    (hd : ∀ i (x : U), x ∉ D i → ENNReal.ofReal b ≤ (v i).lowerTheta x.val)
    (O W : Set (E N)) (ho : IsOpen O) (hoc : IsCompact (closure O))
    (how : closure O ⊆ W) (hw : IsOpen W) (hwc : IsCompact (closure W))
    (hu : closure W ⊆ U) (R : ℝ) (hr : 0 < R) (hr1 : R ≤ 1)
    (hball : ∀ x ∈ closure O, ball x R ⊆ W) :
    V.weight (Subtype.val ⁻¹' O ∩ {x : U | ¬ ENNReal.ofReal b ≤ V.lowerTheta x.val}) = 0 := by
  obtain ⟨C,hC⟩ := localizedGoodCenters N
  obtain ⟨_,lower,upper,_⟩ := WeightPortmanteau.fixed v V hv
  let K : Set U := Subtype.val ⁻¹' closure W
  have hk : IsCompact K := compact_preimage hwc hu
  let M := (C : ℝ≥0∞) * (⨆ i, ν i K)
  have hM : M ≠ ∞ := ENNReal.mul_ne_top (by simp) (hbd K hk).ne
  have hl : Tendsto (fun A : ℝ => M / ENNReal.ofReal A) atTop (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_div (a := M) ENNReal.tendsto_ofReal_atTop (.inr hM))
  apply le_zero_iff.mp
  apply ge_of_tendsto hl
  filter_upwards [eventually_gt_atTop 0] with A ha
  choose F hmeas hsub hmass hgood using fun i =>
    hC (v i) hm (ν i) (hν i) O W ho hoc how hw hwc hu R A b hr hr1 hball ha hb
  let G : ℕ → Set U := fun i => (Subtype.val ⁻¹' (O \ F i)) \ D i
  have hg : ∀ i, ∀ y ∈ G i, ∀ s ∈ Ioo 0 R, bound m b A s ≤ (v i).ballMass y.val s :=
    fun i y hy => hgood i y.val hy.1 (hd i y hy.2)
  refine tail_estimate (fun i => (v i).weight) V.weight lower _ _
    (ho.preimage continuous_subtype_val) G ?_ _ _ (he K hk) ?_
  · intro x hx hacc hbad
    exact hbad (cluster_lower v V upper G b A R hr hg x
      ((hball x.val (subset_closure hx)).trans (subset_closure.trans hu)) hacc)
  · intro i
    have hF : (v i).weight (Subtype.val ⁻¹' F i) ≤ M / ENNReal.ofReal A := by
      rw [← Measure.map_apply measurable_subtype_coe (hmeas i)]
      apply (hmass i).trans
      apply ENNReal.div_le_div_right
      exact mul_le_mul_right ((measure_mono (preimage_mono subset_closure)).trans
        (le_iSup (fun j => ν j K) i)) _
    refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add hF le_rfl))
    intro x hx
    by_cases hf : x.val ∈ F i
    · exact Or.inl hf
    · exact Or.inr ⟨Classical.byContradiction fun h => hx.2 ⟨⟨hx.1,hf⟩,h⟩, subset_closure (how (subset_closure hx.1))⟩

theorem density_transfer : DensityTransferSpec.transfer := by
  intro N m U v V hm hv ν hν _ hbd b hb D he hd
  let B := {x : U | ¬ ENNReal.ofReal b ≤ V.lowerTheta x.val}
  have hz : V.weight.restrict B = 0 := by
    apply Measure.support_eq_empty_iff.mp
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨r,hr,hu⟩ := nhds_basis_closedBall.mem_iff.mp (V.property.1.mem_nhds x.property)
    let R := min (r/3) 1
    have hR : 0 < R := lt_min (by linarith) one_pos
    have hRr : R ≤ r/3 := min_le_left _ _
    have hbll : ∀ y ∈ closure (ball x.val R), ball y R ⊆ ball x.val r := by
      intro y hy z hz
      have hy' := mem_closedBall.mp (closure_ball_subset_closedBall hy)
      exact mem_ball.mpr ((dist_triangle z y x.val).trans_lt (by
        have := mem_ball.mp hz
        linarith))
    have hc (t : ℝ) : IsCompact (closure (ball x.val t)) :=
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
    have hl := local_transfer v V hm hv ν hν hbd b hb D he hd (ball x.val R) (ball x.val r)
      isOpen_ball (hc R) (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith)))
      isOpen_ball (hc r) (closure_ball_subset_closedBall.trans hu) R hR (min_le_right _ _) hbll
    have hp := (Measure.mem_support_iff_forall x).mp hx (Subtype.val ⁻¹' ball x.val R)
      ((isOpen_ball.preimage continuous_subtype_val).mem_nhds (mem_ball_self hR))
    rw [Measure.restrict_apply (measurable_subtype_coe measurableSet_ball)] at hp
    exact hp.ne' hl
  rw [ae_iff]
  change V.weight B = 0
  rw [← Measure.restrict_apply_univ, hz, Measure.coe_zero, Pi.zero_apply]

theorem finite_density_ae : DensityTransferSpec.finiteDensity := ae_finite_density

end A056.Varifold
