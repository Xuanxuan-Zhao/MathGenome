import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.DampedLimit
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.DampedCutoff
import Batteries.Tactic.OpenPrivate

noncomputable section
open ExpandedFA.Unbounded RealNonnegativeSpectralCalculus Set Filter MeasureTheory
open scoped NNReal Topology Matrix.Norms.Operator
namespace FourVolumes.EQ01.DampedLimit
open DampedData DampedCutoff
open private chi bchi bc test test_pivot test_form from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.DampedCutoff
open private pair_increments from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Primitive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (C : Calculus (H := H))

theorem strong (x : H) : Tendsto (fun N => P C N x) atTop (𝓝 x) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro a ha
  have h := C.strong_convergence (fun _ => 1) (fun n => chi (a n))
    ⟨measurable_const, 1, by simp⟩ (fun n => bchi _) ⟨1, by
      intro n s
      by_cases hs : s ≤ a n <;> simp [chi,hs]⟩ (by
        intro y
        filter_upwards with s
        apply tendsto_const_nhds.congr'
        filter_upwards [ha.eventually (eventually_ge_atTop s)] with n hn
        simp [chi,hn]) x
  simp only [C.bounded_one, ← P_eq] at h
  exact h

theorem strongV (x : V C) :
    Tendsto (fun N => liftP C N (inclusion C x)) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (tendsto_iff_norm_sub_tendsto_zero.mp (strong C (inclusion C x))).add
    (tendsto_iff_norm_sub_tendsto_zero.mp (strong C (gradient C x)))
  simp only [zero_add, grad_cut] at h
  simp only [graph_norm, map_sub]
  exact h

private lemma mode (ε t : ℝ) (j : Fin 2) :
    Continuous (fun s : ℝ≥0 =>
      NormedSpace.exp ((t/ε) • dampedGenerator (ε * (s:ℝ))) 0 j) := by
  have hg : Continuous (fun s : ℝ≥0 => dampedGenerator (ε * (s:ℝ))) := by
    apply continuous_matrix
    intro i k
    fin_cases i <;> fin_cases k <;> simp [dampedGenerator] <;> fun_prop
  have he := (NormedSpace.exp_continuous (𝔸 := Matrix (Fin 2) (Fin 2) ℝ)).comp
    (hg.const_smul (t/ε))
  exact (Matrix.entryLinearMap ℝ ℝ 0 j).toContinuousLinearMap.continuous.comp he

private def U (ε t : ℝ) := C.bounded (fun s => dampedF₀ (ε * s) (t/ε))
private def W (ε t : ℝ) := C.bounded (fun s => dampedF₁ (ε * s) (t/ε))

private lemma bounds {ε t : ℝ} (he : 0 < ε) (ht : 0 ≤ t) (N : ℝ≥0) (x y : H) :
    ‖U C ε t‖ ≤ 1 ∧ ‖W C ε t‖ ≤ 16 ∧
    C.bounded ((Iic N).indicator (fun s => dampedF₀ (ε * s) (t/ε))) x +
      ε • C.bounded ((Iic N).indicator (fun s => dampedF₁ (ε * s) (t/ε))) y =
    U C ε t (P C N x) + ε • W C ε t (P C N y) := by
  have h (s : ℝ≥0) := dampedBounds (ε * s) (t/ε) (by positivity) (by positivity)
  have a : IsBoundedMeasurable (fun s : ℝ≥0 => dampedF₀ (ε * s) (t/ε)) :=
    ⟨by simpa [dampedF₀,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using (mode ε t 0).measurable,
      1, fun s => (h s).2.2.1⟩
  have b : IsBoundedMeasurable (fun s : ℝ≥0 => dampedF₁ (ε * s) (t/ε)) :=
    ⟨by simpa [dampedF₁,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using (mode ε t 1).measurable,
      16, fun s => (h s).2.1⟩
  have eq (f) (hf : IsBoundedMeasurable f) (z : H) :
      C.bounded ((Iic N).indicator f) z = C.bounded f (P C N z) := by
    rw [P_eq]
    change _ = (C.bounded f * C.bounded (chi N)) z
    rw [← C.bounded_mul _ _ hf (bchi N)]
    congr 2
    ext s
    by_cases hs : s ≤ N <;> simp [chi,hs]
  exact ⟨C.bounded_bound _ _ a zero_le_one (fun s => (h s).2.2.1),
    C.bounded_bound _ _ b (by norm_num) (fun s => (h s).2.1), by rw [eq _ a, eq _ b]; rfl⟩

private lemma uniformLimit {X : Type*} [MetricSpace X] [CompleteSpace X]
    {F : ℝ≥0 → ℝ → X} (h : UniformCauchySeqOn F atTop (Ici 0)) :
    ∃ f, TendstoUniformlyOn F f atTop (Ici 0) := by
  classical
  have e (t : ℝ) : ∃ x, t ∈ Ici (0:ℝ) → Tendsto (fun n => F n t) atTop (𝓝 x) := by
    by_cases ht : t ∈ Ici (0:ℝ)
    · obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq ht)
      exact ⟨x,fun _ => hx⟩
    · exact ⟨F 0 t,fun h' => (ht h').elim⟩
  choose f hf using e
  exact ⟨f,h.tendstoUniformlyOn_of_tendsto hf⟩

private lemma tails (x : H) :
    Tendsto (fun p : ℝ≥0 × ℝ≥0 => ‖P C p.1 x - P C p.2 x‖) atTop (𝓝 0) := by
  rw [← prod_atTop_atTop_eq]
  simpa only [Function.comp_def,sub_self,norm_zero] using
    (((strong C x).comp (tendsto_fst (g := (atTop : Filter ℝ≥0)))).sub
      ((strong C x).comp tendsto_snd)).norm

private lemma convergence {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 1) (x : V C) (y : H)
    (q : ℝ≥0 → ℝ → H × H)
    (hq : ∀ N, Classical C N ε (inclusion C x) y (q N))
    (hm : ∀ N, ∀ t ∈ Ici (0:ℝ), (q N t).1 =
      U C ε t (P C N (inclusion C x)) + ε • W C ε t (P C N y)) :
    UniformCauchySeqOn (fun N t => liftP C N (q N t).1) atTop (Ici 0) ∧
    UniformCauchySeqOn (fun N t => (q N t).2) atTop (Ici 0) := by
  have hp := he.1
  have h (δ : ℝ) (hd : 0 < δ) :
      ∃ K, ∀ m ≥ K, ∀ n ≥ K, ∀ t ∈ Ici (0:ℝ),
        dist (liftP C m (q m t).1) (liftP C n (q n t).1) < δ ∧
        dist (q m t).2 (q n t).2 < δ := by
    have ha := (tails C (inclusion C x)).add ((tails C y).const_mul (ε * 16))
    have hb := (( (tails C y).pow 2).const_mul ε).add ((tails C (gradient C x)).pow 2)
    simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero,
      add_zero] at ha hb
    obtain ⟨k,hk⟩ := eventually_atTop.mp ((ha.eventually (gt_mem_nhds (half_pos hd))).and
      (hb.eventually (gt_mem_nhds (show (0:ℝ) < ε * (δ/2)^2 by positivity))))
    refine ⟨max k.1 k.2, fun m hkm n hkn t ht => ?_⟩
    obtain ⟨a,b⟩ := hk (m,n) ⟨(le_max_left _ _).trans hkm,(le_max_right _ _).trans hkn⟩
    change ‖P C m (inclusion C x) - P C n (inclusion C x)‖ +
      ε * 16 * ‖P C m y - P C n y‖ < δ/2 at a
    change ε * ‖P C m y - P C n y‖^2 +
      ‖P C m (gradient C x) - P C n (gradient C x)‖^2 < _ at b
    rw [grad_cut,grad_cut] at b
    have d := (decay C m n ε he _ _ _ _ _ _ (hq m) (hq n)).2
      (show (0:ℝ) ∈ Ici 0 from le_refl (0:ℝ)) ht ht
    simp only [(hq m).1,(hq n).1] at d
    have rp (N) : R C N (P C N (inclusion C x)) = R C N (inclusion C x) := by
      have l := grad_cut C N (liftP C N (inclusion C x))
      change P C N (R C N (inclusion C x)) = R C N (P C N (inclusion C x)) at l
      rw [← l,← grad_cut,pp]
    rw [rp,rp] at d
    have e := d.trans_lt b
    have hv : ‖(q m t).2 - (q n t).2‖ < δ := by
      have l := (le_add_of_nonneg_right (sq_nonneg _)).trans_lt e
      have := lt_of_mul_lt_mul_left l hp.le
      nlinarith
    have hg : ‖R C m (q m t).1 - R C n (q n t).1‖ < δ/2 := by
      have l := (le_add_of_nonneg_left (mul_nonneg hp.le (sq_nonneg _))).trans_lt e
      nlinarith [mul_le_of_le_one_left (sq_nonneg (δ/2)) he.2]
    obtain ⟨hu,hw,_⟩ := bounds C hp ht m (inclusion C x) y
    have hi : ‖(q m t).1 - (q n t).1‖ < δ/2 := by
      rw [hm m t ht,hm n t ht,add_sub_add_comm,← smul_sub,← map_sub,← map_sub]
      refine (norm_add_le _ _).trans_lt (lt_of_le_of_lt ?_ a)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,mul_assoc]
      apply add_le_add
      · exact ((U C ε t).le_opNorm _).trans ((mul_le_mul_of_nonneg_right hu
          (norm_nonneg _)).trans_eq (one_mul _))
      · exact mul_le_mul_of_nonneg_left (((W C ε t).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hw (norm_nonneg _))) hp.le
    rw [dist_eq_norm,dist_eq_norm,graph_norm,map_sub,map_sub]
    change ‖P C m (q m t).1 - P C n (q n t).1‖ +
      ‖R C m (q m t).1 - R C n (q n t).1‖ < δ ∧ _
    rw [((hq m).2 t ht).1,((hq n).2 t ht).1]
    exact ⟨by linarith,hv⟩
  constructor <;> apply Metric.uniformCauchySeqOn_iff.mpr <;> intro δ hd <;>
    obtain ⟨k,hk⟩ := h δ hd
  · exact ⟨k,fun m hm n hn t ht => (hk m hm n hn t ht).1⟩
  · exact ⟨k,fun m hm n hn t ht => (hk m hm n hn t ht).2⟩

private lemma separate {a b : H} (h : ∀ N, P C N a = P C N b) : a = b :=
  tendsto_nhds_unique ((strong C a).congr' (Eventually.of_forall h)) (strong C b)

private lemma separateDual {a b : V C →L[ℝ] ℝ} (h : ∀ N, test C N a = test C N b) : a = b := by
  ext x
  have e (N : ℝ≥0) : a (liftP C N (inclusion C x)) = b (liftP C N (inclusion C x)) := by
    have l := congrArg (fun z => inner ℝ z (inclusion C x)) (h N)
    simp only [test,ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, InnerProductSpace.toDual_symm_apply] at l
    exact l
  exact tendsto_nhds_unique ((a.continuous.continuousAt.tendsto.comp
    (strongV C x)).congr' (Eventually.of_forall e))
    (b.continuous.continuousAt.tendsto.comp (strongV C x))

private lemma recover {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (L : ℝ≥0 → X →L[ℝ] H) (sep : ∀ {a b}, (∀ N, L N a = L N b) → a = b)
    {f g : ℝ → X} (hg : ContinuousOn g (Ici 0))
    (hd : ∀ N, ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt (fun s => L N (f s)) (L N (g t)) (Ici 0) t)
    (t : ℝ) (ht : t ∈ Ici (0:ℝ)) : HasDerivWithinAt f (g t) (Ici 0) t := by
  let G := fun r : ℝ => g (max 0 r)
  have hc : Continuous G := hg.comp_continuous (continuous_const.max continuous_id)
    (fun r => le_max_left (0:ℝ) r)
  have eq (s : ℝ) (hs : 0 ≤ s) : f s = f 0 + ∫ r in (0:ℝ)..s, G r := by
    apply sep
    intro N
    rw [map_add,← (L N).intervalIntegral_comp_comm (hc.intervalIntegrable 0 s),
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := fun r => L N (f r)) (f' := fun r => L N (G r)) hs
        (fun r hr => (hd N r hr.1).continuousWithinAt.mono Icc_subset_Ici_self) _
        (((L N).continuous.comp hc).intervalIntegrable 0 s), add_sub_cancel]
    intro r hr
    rw [show G r = g r by simp [G,max_eq_right hr.1.le]]
    exact (hd N r hr.1.le).mono (fun _ h => hr.1.le.trans (le_of_lt h))
  have d := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurable.stronglyMeasurableAtFilter) hc.continuousAt).const_add (f 0)
  rw [show g t = G t by simp [G,max_eq_right (show 0 ≤ t from ht)]]
  exact d.hasDerivWithinAt.congr eq (eq t ht)

private lemma weak {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {f g : ℝ → X} (hg : ContinuousOn g (Ici 0))
    (hd : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt f (g t) (Ici 0) t)
    (T : {t : ℝ // 0 < t}) : Time.HasTimeDeriv T f g := by
  have hf : ContinuousOn f (Ici 0) := fun t ht => (hd t ht).continuousWithinAt
  have sub : Icc 0 T.val ⊆ Ici 0 := Icc_subset_Ici_self
  have ig := (hg.mono sub).integrableOn_Icc (μ := volume)
  refine ⟨(((hf.mono sub).integrableOn_Icc (μ := volume)).mono_set
    Ioo_subset_Icc_self).locallyIntegrableOn,
    (ig.mono_set Ioo_subset_Icc_self).locallyIntegrableOn, fun p hp => ?_⟩
  have dp := (contDiff_infty_iff_deriv.mp hp.1).2.continuous
  have e := (pair_increments (ContinuousLinearMap.lsmul ℝ ℝ (E := X))
    T.property.le (dp.intervalIntegrable 0 T.val).1 (ig.mono_set Ioc_subset_Icc_self)
    (u := p) (v := f) (by
      intro a _ b _ hab
      rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_deriv_eq_sub
        (fun z _ => hp.1.differentiable (by simp) z) (dp.intervalIntegrable _ _)])
    (by
      intro a ha b _ hab
      rw [← intervalIntegral.integral_of_le hab]
      symm
      apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
      · exact hf.mono (fun z hz => ha.1.trans hz.1)
      · exact fun z hz => (hd z (ha.1.trans hz.1.le)).mono
          (fun _ h => ha.1.trans (hz.1.le.trans (le_of_lt h)))
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hab]
        exact hg.mono (fun z hz => ha.1.trans hz.1))).2.2
  have h0 : p 0 = 0 := by
    by_contra h
    exact lt_irrefl _ (hp.2.2 (subset_tsupport p h)).1
  have ht : p T.val = 0 := by
    by_contra h
    exact lt_irrefl _ (hp.2.2 (subset_tsupport p h)).2
  simp only [ContinuousLinearMap.lsmul_apply,h0,ht,zero_smul,sub_zero] at e
  unfold Time.timeMeasure Time.timeInterval
  rw [restrict_Ioo_eq_restrict_Ioc]
  exact neg_eq_of_add_eq_zero_right e.symm

private lemma nested {N M : ℝ≥0} (hm : N ≤ M) {ε : ℝ} {x y : H} {w : ℝ → H × H}
    (h : Classical C M ε x y w) :
    Classical C N ε x y (fun t => (P C N (w t).1, P C N (w t).2)) := by
  have e (z : H) : P C N (P C M z) = P C N z := by
    change (C.E (Iic N) * C.E (Iic M)) z = _
    rw [C.E.inter _ _ measurableSet_Iic measurableSet_Iic,
      inter_eq_left.mpr (Iic_subset_Iic.mpr hm)]
    rfl
  have d (z : H) : P C N (B C M z) = B C N z := by
    rw [P_eq]
    change (C.bounded (chi N) * B C M) z = _
    unfold B
    rw [← C.bounded_mul _ _ (bchi N) (bc M)]
    congr 2
    ext s
    by_cases hs : s ≤ N
    · simp [chi,hs,hs.trans hm]
    · simp [chi,hs]
  refine ⟨by simp [h.1,e], fun t ht => ⟨pp C N _, pp C N _, ?_⟩⟩
  have a := ((P C N).comp (ContinuousLinearMap.fst ℝ H H)).hasFDerivAt.comp_hasDerivWithinAt t
    (h.2 t ht).2.2
  have b := ((P C N).comp (ContinuousLinearMap.snd ℝ H H)).hasFDerivAt.comp_hasDerivWithinAt t
    (h.2 t ht).2.2
  change HasDerivWithinAt _ (P C N ((-ε⁻¹) • ((w t).2 + B C M (w t).1))) _ _ at b
  rw [map_smul,map_add,d,← bp C N (w t).1] at b
  exact a.prodMk b

private lemma solution {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 1) {x : V C} {y : H}
    {u : ℝ → V C} {v : ℝ → H} (hu : ContinuousOn u (Ici 0)) (hv : ContinuousOn v (Ici 0))
    (hx : u 0 = x) (hy : v 0 = y)
    (h : ∀ N, Classical C N ε (inclusion C x) y
      (fun s => (P C N (inclusion C (u s)),P C N (v s)))) :
    EnergySolution C ε x y u v := by
  refine ⟨he,hu,hv,recover (P C) (separate C) hv ?_,hx,hy,?_⟩
  · intro N t ht
    exact (ContinuousLinearMap.fst ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t
      ((h N).2 t ht).2.2
  · have ha : ContinuousOn (fun t => acceleration C ε (u t) (v t)) (Ici 0) :=
      (((pivot C).continuous.comp_continuousOn hv).add
       ((form C).continuous.comp_continuousOn hu)).const_smul (-ε⁻¹)
    refine weak ha (recover (test C) (separateDual C) ha ?_)
    intro N t ht
    simp only [DampedData.Expected.accelerationValue,map_smul,map_add,test_pivot,test_form]
    rw [← bp C N (inclusion C (u t))]
    exact (ContinuousLinearMap.snd ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t
      ((h N).2 t ht).2.2

private lemma inj : Function.Injective (inclusion C) := by
  intro x y h
  exact tendsto_nhds_unique ((strongV C x).congr (fun N => congrArg (liftP C N) h))
    (strongV C y)

set_option maxHeartbeats 800000 in
theorem limit : Expected.limit := by
  intro H _ _ _ C ε he x y
  let := graph_complete C
  let q := fun N => orbit C N ε (inclusion C x) y
  let w := fun N t => liftP C N (q N t).1
  have sol (N) := solve C N ε he (inclusion C x) y
  have hq (N) : Classical C N ε (inclusion C x) y (q N) := (sol N).1
  have hm (N) (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
      (q N t).1 = U C ε t (P C N (inclusion C x)) + ε • W C ε t (P C N y) :=
    ((sol N).2.2 t ht).trans (bounds C he.1 ht N (inclusion C x) y).2.2
  have hw (N) (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
      inclusion C (w N t) = (q N t).1 := ((hq N).2 t ht).1
  have cq (N) : ContinuousOn (q N) (Ici 0) :=
    fun t ht => ((hq N).2 t ht).2.2.continuousWithinAt
  have cw (N) : ContinuousOn (w N) (Ici 0) :=
    (liftP C N).continuous.comp_continuousOn (cq N).fst
  have h0 : (0:ℝ) ∈ Ici 0 := le_refl (0:ℝ)
  have wx : Tendsto (fun N => w N 0) atTop (𝓝 x) := by
    apply (strongV C x).congr
    intro N
    apply inj C
    rw [hw N 0 h0,(hq N).1]
    rfl
  obtain ⟨a,b⟩ := convergence C he x y q hq hm
  obtain ⟨u,hu⟩ := uniformLimit a
  obtain ⟨v,hv⟩ := uniformLimit b
  have cu : ContinuousOn u (Ici 0) :=
    hu.continuousOn (Eventually.of_forall cw).frequently
  have cv : ContinuousOn v (Ici 0) :=
    hv.continuousOn (Eventually.of_forall (fun N => (cq N).snd)).frequently
  have ux := tendsto_nhds_unique (hu.tendsto_at h0) wx
  have vy : v 0 = y := tendsto_nhds_unique (hv.tendsto_at h0)
    ((strong C y).congr (fun N => by rw [(hq N).1]))
  have uq (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
      Tendsto (fun N => (q N t).1) atTop (𝓝 (inclusion C (u t))) :=
    ((inclusion C).continuous.continuousAt.tendsto.comp (hu.tendsto_at ht)).congr
      (fun N => hw N t ht)
  have eq (N) (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
      (P C N (inclusion C (u t)),P C N (v t)) = q N t := by
    have d := ((P C N).continuous.continuousAt.tendsto.comp (uq t ht)).prodMk_nhds
      ((P C N).continuous.continuousAt.tendsto.comp (hv.tendsto_at ht))
    apply tendsto_nhds_unique d
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with M hM
    exact ((sol N).2.1 _ (nested C hM (hq M)) ht).symm
  have hp (N) : Classical C N ε (inclusion C x) y
      (fun s => (P C N (inclusion C (u s)),P C N (v s))) := by
    refine ⟨(eq N 0 h0).trans (hq N).1,fun t ht => ?_⟩
    refine ⟨pp C N _,pp C N _,?_⟩
    change HasDerivWithinAt _ (block C N ε (P C N (inclusion C (u t)),P C N (v t))) _ _
    rw [eq N t ht]
    exact ((hq N).2 t ht).2.2.congr (eq N) (eq N t ht)
  refine ⟨u,v,w,solution C he cu cv ux vy hp,?_,?_,?_,?_,wx,strong C y,
    fun _ _ => ⟨hu.mono Icc_subset_Ici_self,hv.mono Icc_subset_Ici_self⟩⟩
  · intro f g h
    have e (N) (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
        (P C N (inclusion C (f t)),P C N (g t)) =
        (P C N (inclusion C (u t)),P C N (v t)) :=
      ((sol N).2.1 _ (project C N ε x y f g h) ht).trans (eq N t ht).symm
    exact ⟨fun t ht => inj C (separate C (fun N => congrArg Prod.fst (e N t ht))),
      fun t ht => separate C (fun N => congrArg Prod.snd (e N t ht))⟩
  · intro t ht
    have d := ((U C ε t).continuous.continuousAt.tendsto.comp
      (strong C (inclusion C x))).add
      (((W C ε t).continuous.continuousAt.tendsto.comp (strong C y)).const_smul ε)
    exact tendsto_nhds_unique ((uq t ht).congr (fun N => hm N t ht)) d
  · intro N
    refine ⟨cw N,fun t ht => ⟨hw N t ht,?_⟩⟩
    have d : HasDerivWithinAt (fun s => (q N s).1) (q N t).2 (Ici 0) t :=
      (ContinuousLinearMap.fst ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t
        ((hq N).2 t ht).2.2
    exact d.congr (hw N) (hw N t ht)
  · intro N
    exact (hw N 0 h0).trans (congrArg Prod.fst (hq N).1)

end FourVolumes.EQ01.DampedLimit
