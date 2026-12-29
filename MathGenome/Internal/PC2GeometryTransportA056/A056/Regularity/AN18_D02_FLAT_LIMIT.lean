import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D02_FLAT_LIMIT
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PlaneLimit
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OpenBallVolumes
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Metric Set Topology
open scoped ENNReal
namespace A056
open Varifold PlaneLimit
namespace Flat
variable {N m : ℕ} {P Q : G N m} {V : Varifold (disk N) m} {F : ↥(disk N) → E N} {a : ℝ}

open private WeightPortmanteau.upper WeightPortmanteau.outerBall
  WeightPortmanteau.bundleCompact WeightPortmanteau.buffer from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.WeightPortmanteau

lemma gap_nonneg (P Q : G N m) : 0 ≤ projectionGapSq P Q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

def err (Q P : G N m) (a : ℝ) :=
  2*a + 2*projectionGapSq Q P * ((ω m).toReal + a)

lemma replacePlane (h : V.UnitScale Q F a) : V.UnitScale P F (err Q P a) := by
  have ha := h.2.2.1
  have hg := gap_nonneg Q P
  have hl : a ≤ err Q P a := by
    unfold err
    exact le_add_of_le_of_nonneg (by linarith) (by positivity)
  have he := ENNReal.ofReal_le_ofReal hl
  refine ⟨h.1,h.2.1,ha.trans hl,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1.trans (add_le_add le_rfl he),h.2.2.2.2.2.2.2.1.trans he,?_⟩
  have ht := h.2.2.2.2.2.2.2.2
  rw [tilt,(show {y : GrassmannBundle (ball (0 : E N) 1) m | y.1.val ∈ ball 0 1} = univ from eq_univ_of_forall (fun y : GrassmannBundle (disk N) m => y.1.property)),
    Measure.restrict_univ,ENNReal.ofReal_one,one_pow,div_one] at ht ⊢
  have hm := wt h
  rw [weight,Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at hm
  have hf : Measurable (fun z : GrassmannBundle (disk N) m =>
      ENNReal.ofReal (projectionGapSq z.2 Q)) :=
    ((continuous_projectionGapSq Q).measurable.comp measurable_snd).ennreal_ofReal
  refine (lintegral_mono (g := fun z : GrassmannBundle (disk N) m =>
    ENNReal.ofReal 2 * ENNReal.ofReal (projectionGapSq z.2 Q) +
      ENNReal.ofReal (2 * projectionGapSq Q P)) ?_).trans ?_
  · intro z
    dsimp only
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add
      (mul_nonneg (by norm_num) (gap_nonneg _ _)) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold projectionGapSq
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simp only [sub_apply]
    generalize EuclideanSpace.basisFun (Fin N) ℝ i = x
    nlinarith [norm_sub_le_norm_sub_add_norm_sub (z.2.val x) (Q.val x) (P.val x),
      norm_nonneg (z.2.val x - P.val x),
      sq_nonneg (‖z.2.val x - Q.val x‖ - ‖Q.val x - P.val x‖)]
  have hmeas : Measurable (fun z : GrassmannBundle (disk N) m => ENNReal.ofReal 2 * ENNReal.ofReal (projectionGapSq z.2 Q)) := measurable_const.mul hf
  rw [lintegral_add_left hmeas]
  rw [lintegral_const_mul _ hf,
    lintegral_const,err,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (q := a) (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * projectionGapSq Q P),
    ENNReal.ofReal_add ENNReal.toReal_nonneg ha,ENNReal.ofReal_toReal (ω_lt_top m).ne]
  exact add_le_add (mul_le_mul_right ht _) (mul_le_mul_right hm _)

lemma localData (h : V.UnitScale P F a) (x : E N) (r : ℝ) :
    ∃ lam, V.HasNegativeFirstVariation lam ∧ CurvatureSpec.localRepresentation V x r lam F := by
  obtain ⟨_,ν,hν,hF⟩ := h.2.2.2.2.2.1.1
  let lam : LocalVectorMeasure (disk N) (E N) := ⟨fun W => -ν.val W,
    fun W => by simpa [VectorMeasure.variation_neg] using ν.property.1 W,
    fun W Z hw => by rw [VectorMeasure.restrict_neg, ν.property.2 W Z hw]⟩
  refine ⟨lam,?_,?_⟩
  · intro X W hs
    simp [lam, VectorMeasure.integral_neg_vectorMeasure,hν X W hs]
  · intro W s hs _ hw
    simp [lam,hF W s hs,inter_eq_left.mpr hw]

lemma inside {x : E N} {r : ℝ} (h : dist x 0 + r < 1) : closedBall x r ⊆ disk N := by
  intro y hy
  exact mem_ball.mpr (by linarith [mem_closedBall.mp hy,dist_triangle y x 0])

lemma propagate (h : V.UnitScale P F a) {x : E N} (hx : x ∈ ball 0 (1/4))
    {s : ℝ} (hs : 0 < s) (hs' : s < 1/2) {c : ℝ≥0∞}
    (hc : c * ENNReal.ofReal s ^ m ≤ V.ballMass x s) :
    ENNReal.ofReal (Real.exp (-(a*(1/2)))) * c * ENNReal.ofReal (1/2) ^ m ≤
      V.ballMass x (1/2) := by
  obtain ⟨lam,hn,hl⟩ := localData h x (5/8)
  have hm := (curvature_bounded V x (5/8)
    ⟨h.1,ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1) hx,by norm_num,
      inside (by linarith [mem_ball.mp hx])⟩ lam hn F hl a
    h.2.2.2.2.2.1.1.1.aestronglyMeasurable.restrict (ae_restrict_of_ae (bound h))).1
    (show s ∈ Ioo 0 (5/8 : ℝ) from ⟨hs,by linarith⟩)
    (show (1/2:ℝ) ∈ Ioo 0 (5/8 : ℝ) by constructor <;> norm_num) hs'.le
  have hf : V.massRatio x s ≠ ∞ := (ENNReal.div_lt_top
    (show V.ballMass x s ≠ ∞ by
      rw [ballMass,ambientWeight,Measure.map_apply measurable_subtype_coe measurableSet_ball]
      exact ((measure_mono (subset_univ _)).trans_lt ((wt h).trans_lt
        (ENNReal.add_lt_top.mpr ⟨ω_lt_top _,ENNReal.ofReal_lt_top⟩))).ne)
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hs).ne')).ne
  have hu : c ≤ ENNReal.ofReal (Real.exp (a*(1/2)) * (V.massRatio x (1/2)).toReal) := by
    refine ((ENNReal.le_div_iff_mul_le (.inl (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hs).ne'))
      (.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))).mpr hc).trans ?_
    change V.massRatio x s ≤ _
    rw [← ENNReal.ofReal_toReal hf]
    apply ENNReal.ofReal_le_ofReal
    exact (le_mul_of_one_le_left ENNReal.toReal_nonneg
      (Real.one_le_exp_iff.mpr (mul_nonneg h.2.2.1 hs.le))).trans hm
  have he := mul_le_mul_right hu (ENNReal.ofReal (Real.exp (-(a*(1/2)))))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul] at he
  exact (ENNReal.le_div_iff_mul_le
    (.inl (pow_ne_zero m (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ)<1/2)).ne'))
    (.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))).mp (he.trans ENNReal.ofReal_toReal_le)


variable {v : ℕ → Varifold (disk N) m} {e : ℕ → ℝ}

lemma moving (hv : WeaklyConverges atTop v V) (he : Tendsto e atTop (𝓝 0))
    {x : ↥(disk N)} {y : ℕ → ↥(disk N)} (hy : Tendsto y atTop (𝓝 x))
    {r : ℝ} (hr : closedBall x.val r ⊆ disk N) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hl : ∀ i, ENNReal.ofReal (Real.exp (-(e i*r))) * c * ENNReal.ofReal r ^ m ≤
      (v i).ballMass (y i).val r) :
    c * ENNReal.ofReal r ^ m ≤ V.weight (closedBall x r) := by
  have := plane_compact N m
  have := V.property.1.locallyCompactSpace
  have := V.property.2.2.2.1
  obtain ⟨R,hR,hk⟩ := WeightPortmanteau.buffer V.property.1 x r hr
  have hb := WeightPortmanteau.bundleCompact (m := m) (hk.of_isClosed_subset isClosed_closedBall
    (closedBall_subset_closedBall hR.le))
  have hu := WeightPortmanteau.upper (v := fun i => (v i).val)
    (fun K hK => Eventually.of_forall fun i => by
      have := (v i).property.2.2.2.1
      exact hK.measure_lt_top) hv hb _ (WeightPortmanteau.outerBall V.property.1 x y r hy hr)
  have ht := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal r ^ m)
    (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
      (Real.continuous_exp.continuousAt.tendsto.comp (he.mul_const r).neg)) (.inr hc))
    (.inr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  simp only [Function.comp_def,zero_mul,neg_zero,Real.exp_zero,ENNReal.ofReal_one,one_mul] at ht
  rw [weight,Measure.map_apply measurable_fst isClosed_closedBall.measurableSet]
  refine le_trans ?_ hu
  rw [← ht.limsup_eq]
  refine limsup_le_limsup (Eventually.of_forall fun i => ?_)
  have hi := hl i
  rw [ballMass,ambientWeight,Measure.map_apply measurable_subtype_coe measurableSet_ball,
    weight,Measure.map_apply measurable_fst (measurable_subtype_coe measurableSet_ball)] at hi
  exact hi

lemma planeClosed (P : G N m) (x : ↥(disk N)) {r : ℝ} (hr : 0 ≤ r) :
    (unitPlaneVarifold (disk N) 0 P).map Prod.fst (closedBall x r) ≤
      ω m * ENNReal.ofReal r ^ m := by
  obtain ⟨B⟩ := plane_frame P
  let L := (planeSubspace P).subtypeₗᵢ.comp B.repr.symm.toLinearIsometry
  let u := (planeSubspace P).orthogonalProjectionOnto x.val
  have hm := (MeasurableEmbedding.subtype_coe
    (show MeasurableSet (disk N) from measurableSet_ball))
  rw [Measure.map_apply measurable_fst isClosed_closedBall.measurableSet,unitPlaneVarifold,
    Measure.map_apply (show Measurable (fun z : disk N => (z,P)) from measurable_id.prodMk measurable_const)
      (measurable_fst isClosed_closedBall.measurableSet), hm.comap_apply,
    (show (fun z : disk N => (z,P)) ⁻¹' Prod.fst ⁻¹' closedBall x r = closedBall x r from rfl),
    Measure.restrict_apply (hm.measurableSet_image' (show MeasurableSet (closedBall x r) from isClosed_closedBall.measurableSet)),
    ← lebesgueVolume_closedBall (B.repr u) hr, ← H_affineIsometry_image L.toAffineIsometry]
  apply measure_mono
  rintro z ⟨⟨y,hy,rfl⟩,hp⟩
  change y.val - 0 ∈ planeSubspace P at hp
  rw [sub_zero] at hp
  let w : planeSubspace P := ⟨y.val,hp⟩
  refine ⟨B.repr w,mem_closedBall.mpr ?_,?_⟩
  · rw [B.repr.isometry.dist_eq]
    change dist y.val ((planeSubspace P).starProjection x.val) ≤ r
    rw [dist_eq_norm]
    have hd := (planeSubspace P).norm_starProjection_apply_le (y.val - x.val)
    rw [map_sub,Submodule.starProjection_eq_self_iff.mpr hp,← dist_eq_norm] at hd
    exact hd.trans (show dist y.val x.val ≤ r from hy)
  · change (B.repr.symm (B.repr w)).val = y.val
    rw [B.repr.symm_apply_apply]


lemma centers {r : ℝ} (hr : r < 1) {p : ℕ → E N → Prop}
    (h : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (x : ↥(disk N)) (y : ℕ → ↥(disk N)),
      x.val ∈ closedBall 0 r → Tendsto y atTop (𝓝 x) →
      (∀ i, (y i).val ∈ ball 0 r ∧ ¬ p (φ i) (y i).val) → False) :
    ∀ᶠ i in atTop, ∀ x ∈ ball (0 : E N) r, p i x := by
  by_contra hn
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push Not at hbad
  choose z hz hb using hbad
  obtain ⟨x,hx,ψ,hψ,ht⟩ := (isCompact_closedBall (0 : E N) r).tendsto_subseq
    (x := z) (fun i => ball_subset_closedBall (hz i))
  exact h (φ ∘ ψ) (hφ.comp hψ) ⟨x,closedBall_subset_ball hr hx⟩
    (fun i => ⟨z (ψ i),ball_subset_ball hr.le (hz _)⟩) hx
    (tendsto_subtype_rng.mpr ht) (fun i => ⟨hz _,hb _⟩)

variable {q : ℕ → G N m} {f : ℕ → ↥(disk N) → E N} {b : ℝ}

lemma height (hb : 0 < b) (he : Tendsto e atTop (𝓝 0))
    (hq : Tendsto q atTop (𝓝 P)) (h : ∀ i, (v i).UnitScale (q i) (f i) (e i))
    (hv : WeaklyConverges atTop v V) (hp : V.M ⊆ {x | x.val - 0 ∈ planeSubspace P}) :
    ∀ᶠ i in atTop, ∀ x ∈ ball (0 : E N) (1/2),
      x ∈ (v i).relativeSupport → ‖x - (q i).val x‖ < b := by
  apply centers (by norm_num)
  intro φ hφ x y hx hy bad
  have hsub : x ∈ V.M := by
    by_contra hn
    obtain ⟨U,hU,hu⟩ := Measure.notMem_support_iff_exists.mp hn
    obtain ⟨t,ht,hsub⟩ := Metric.mem_nhds_iff.mp hU
    let r := min (t/2) (1/4)
    have hr : 0 < r := by unfold r; positivity
    have hr' : r ≤ 1/4 := min_le_right _ _
    have hl := moving (v := v ∘ φ) (V := V) (fun g => (hv g).comp hφ.tendsto_atTop)
      (he.comp hφ.tendsto_atTop) hy (r := r)
      (inside (by linarith [mem_closedBall.mp hx])) (ω_lt_top m).ne (fun i => by
        have hi := h (φ i)
        have hs : (y i) ∈ (v (φ i)).M := by
          obtain ⟨w,hw,heq⟩ := (not_imp.mp (bad i).2).1
          exact (Subtype.ext heq : w = y i) ▸ hw
        obtain ⟨lam,hn,hl⟩ := localData hi (y i).val r
        exact ballMass_lower_of_integral _ hi.1 hi.2.2.2.1 _ hs r _ hr
          (ball_subset_closedBall.trans (inside (by linarith [mem_ball.mp (bad i).1])))
          lam hn _ hl hi.2.2.2.2.2.1.1.1.aestronglyMeasurable.restrict
          (ae_restrict_of_ae (bound hi)))
    rw [measure_mono_null ((closedBall_subset_ball
      (show r < t from lt_of_le_of_lt (min_le_left _ _) (by linarith))).trans hsub) hu] at hl
    exact (mul_ne_zero (ω_pos m).ne' (pow_ne_zero m (ENNReal.ofReal_pos.mpr hr).ne')) (le_bot_iff.mp hl)
  have hfix : P.val x.val = x.val := by
    rw [plane_projection,Submodule.starProjection_eq_self_iff]
    simpa using (show x.val - 0 ∈ planeSubspace P from hp hsub)
  have ht := (show Continuous (fun z : G N m × E N => ‖z.2 - z.1.val z.2‖) from
    (continuous_snd.sub (plane_eval N m)).norm).continuousAt.tendsto.comp
      ((hq.comp hφ.tendsto_atTop).prodMk_nhds (tendsto_subtype_rng.mp hy))
  have hu : b ≤ ‖x.val - P.val x.val‖ := ge_of_tendsto ht (Eventually.of_forall fun i =>
    le_of_not_gt (not_imp.mp (bad i).2).2)
  simp [hfix, hb.not_ge] at hu

lemma masses (hb : 0 < b) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ i, (v i).UnitScale (q i) (f i) (e i))
    (hv : WeaklyConverges atTop v V) (hp : V.val = unitPlaneVarifold (disk N) 0 P) :
    ∀ᶠ i in atTop, ∀ x ∈ ball (0 : E N) (1/4), ∀ s : ℝ, 0 < s → s < 1/2 →
      (v i).ballMass x s ≤ (ω m + ENNReal.ofReal b) * ENNReal.ofReal s ^ m := by
  apply centers (by norm_num)
  intro φ hφ x y hx hy bad
  have hl := moving (v := v ∘ φ) (V := V) (fun g => (hv g).comp hφ.tendsto_atTop)
    (he.comp hφ.tendsto_atTop) hy (r := 1/2)
    (inside (by linarith [mem_closedBall.mp hx]))
    (ENNReal.add_lt_top.mpr ⟨ω_lt_top m,ENNReal.ofReal_lt_top (r := b)⟩).ne (fun i => by
      have hi := (bad i).2
      push Not at hi
      obtain ⟨s,hs,hs',hg⟩ := hi
      exact propagate (h (φ i)) (bad i).1 hs hs' hg.le)
  rw [weight,hp] at hl
  have hu := (ENNReal.mul_le_mul_iff_left (pow_ne_zero m
    (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ)<1/2)).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).mp
      (hl.trans (planeClosed P x (by norm_num)))
  exact (ENNReal.add_lt_add_left (ω_lt_top m).ne (ENNReal.ofReal_pos.mpr hb)).not_ge
    (by simpa using hu)


end Flat
open Flat

theorem flatLimit : FlatLimitSpec.flatLimit := by
  intro N m b hb _
  by_contra hn
  obtain ⟨e,_,hepos,he⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  simp only [not_exists,not_and,not_forall] at hn
  choose q v f h bad using fun i => hn (e i) (hepos i)
  have := plane_compact N m
  obtain ⟨P,_,φ,hφ,hq⟩ := isCompact_univ.tendsto_subseq (x := q) (fun _ => mem_univ _)
  obtain ⟨C,hC⟩ := he.bddAbove_range
  obtain ⟨ψ,V,hψ,hv,_⟩ := Varifold.weakCompactness (h 0).1 (h 0).2.1.le isOpen_ball
    (v ∘ φ) (by
      intro K _
      refine lt_of_le_of_lt (b := ω m + ENNReal.ofReal C) (iSup_le fun i =>
        (measure_mono (subset_univ K)).trans ((wt (h (φ i))).trans
          (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (hC (mem_range_self _)))))) ?_
      exact ENNReal.add_lt_top.mpr ⟨ω_lt_top _,ENNReal.ofReal_lt_top⟩)
  let σ := φ ∘ ψ
  have he' := he.comp (hφ.comp hψ).tendsto_atTop
  have hq' := hq.comp hψ.tendsto_atTop
  have he'' : Tendsto (fun i => err (q (σ i)) P (e (σ i))) atTop (𝓝 0) := by
    have ht := (he'.const_mul 2).add
      ((((continuous_projectionGapSq P).tendsto P).comp hq').const_mul 2 |>.mul
        (he'.const_add (ω m).toReal))
    have hz : projectionGapSq P P = 0 := by simp [projectionGapSq]
    rw [hz] at ht
    simp only [mul_zero,zero_mul,zero_add] at ht
    exact ht
  have h' : ∀ i, (v (σ i)).UnitScale P (f (σ i)) (err (q (σ i)) P (e (σ i))) :=
    fun i => replacePlane (h (σ i))
  have hp := onPlane he'' h' hv
  have hi := identify he'' h' hv
  have hh := height hb he' hq' (fun i => h (σ i)) hv hp
  have hm := masses hb he' (fun i => h (σ i)) hv hi
  obtain ⟨i,hs,hu⟩ := (hh.and hm).exists
  obtain ⟨x,hx,s,hs₀,hs₁,hbad⟩ := bad (σ i) (fun x hx => hs x hx.2 hx.1)
  exact hbad (hu x hx s hs₀ hs₁)

end A056

