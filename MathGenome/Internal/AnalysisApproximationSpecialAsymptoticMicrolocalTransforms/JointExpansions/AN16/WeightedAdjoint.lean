import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.WeightedAdjoint
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.Backprojection
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
open MeasureTheory JointExpansions.AN19 Metric Filter Set
open scoped ComplexConjugate Topology InnerProductSpace
namespace JointExpansions.AN16.WeightedAdjoint
variable {n : ℕ}

open private C05_01.splitNorm from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_01

private abbrev D (n : ℕ) := Direction n × ℝ
private abbrev μ (n : ℕ) := (surfaceMeasure n).prod (volume : Measure ℝ)
private abbrev ν (n : ℕ) := (surfaceMeasure n).prod (volume : Measure (E n))

private def rot (c v : Direction n) : E n ≃ₗᵢ[ℝ] E n :=
  (Submodule.span ℝ {v.val + c.val}).reflection

private lemma rot_dir (c v : Direction n) : rot c v c.val = v.val := by
  have h := Submodule.reflection_sub (v := v.val) (w := -c.val)
    (by rw [norm_neg, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere])
  rw [sub_neg_eq_add, Submodule.reflection_orthogonal_apply, neg_inj] at h
  exact (Submodule.reflection_involutive _).eq_iff.mpr h.symm

private def frame (c v : Direction n) : perp c ≃ₗᵢ[ℝ] perp v :=
  ((rot c v).submoduleMap (perp c)).trans (LinearIsometryEquiv.ofEq _ _ (by
    change (perp c).map (rot c v).toLinearEquiv.toLinearMap = perp v
    unfold perp
    rw [Submodule.map_orthogonal_equiv, Submodule.map_span, Set.image_singleton]
    change (Submodule.span ℝ {rot c v c.val}).orthogonal = _
    rw [rot_dir]))

private def pt (c : Direction n) (d : D n) (y : perp c) :=
  d.2 • d.1.val + (frame c d.1 y).val

private lemma pt_meas (c : Direction n) : Measurable (Function.uncurry (pt c)) := by
  change Measurable (fun p : D n × perp c => p.1.2 • p.1.1.val + rot c p.1.1 p.2.val)
  simp only [rot, Submodule.reflection_singleton_apply, RCLike.ofReal_real_eq_id, id_eq, two_smul]
  fun_prop

private def inc (p : Direction n × E n) : D n := (p.1, dot p.2 p.1.val)
private def coords (c : Direction n) (p : D n × perp c) := (p.1.1, pt c p.1 p.2)

private lemma inc_coords (c : Direction n) (p : D n × perp c) :
    inc (coords c p) = p.1 := by
  change (p.1.1, dot (pt c p.1 p.2) p.1.1.val) = p.1
  unfold pt dot
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere,real_inner_comm p.1.1.val,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (frame c p.1.1 p.2).property]
  simp

variable [IsFiniteMeasure (surfaceMeasure n)]

private lemma preserve (c : Direction n) :
    MeasurePreserving (coords c) ((μ n).prod volume) (ν n) := by
  let g := fun (v : Direction n) (p : ℝ × perp c) => pt c (v,p.1) p.2
  have hm : Measurable (Function.uncurry g) :=
    (pt_meas c).comp (show Measurable (fun p : Direction n × ℝ × perp c =>
      ((p.1,p.2.1),p.2.2)) by fun_prop)
  have hf (v : Direction n) : MeasurePreserving (frame c v) volume volume := FiberVolume.fiberIsometry (frame c v).toIsometryEquiv
  have h (v : Direction n) : MeasurePreserving (g v) (volume.prod volume) volume :=
    (FiberVolume.directionSplit v).1.comp ((MeasurePreserving.id volume).prod
      (hf v))
  exact ((MeasurePreserving.id (surfaceMeasure n)).skew_product hm
    (Eventually.of_forall fun v => (h v).map_eq)).comp
    (measurePreserving_prodAssoc _ _ _)

private lemma weight_cont (w : RadonWeight n) :
    Continuous (fun p : D n × E n => w.val p.1.1 p.1.2 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨U,W,ho,hp,hs,he⟩ := w.property.2.1 p.1.1 p.1.2 p.2
  have hc : ContinuousAt (fun q : D n × E n => (q.1.1.val,q.1.2,q.2)) p := by fun_prop
  apply ((hs.continuousOn.continuousAt (ho.mem_nhds hp)).comp (f := fun q : D n × E n => (q.1.1.val,q.1.2,q.2)) hc).congr
  filter_upwards [hc (ho.mem_nhds hp)] with q hq
  exact he _ _ _ hq

private lemma bounds (w : RadonWeight n) :
    ∃ R M : ℝ, 0 ≤ M ∧ (∀ v s x, ‖w.val v s x‖ ≤ M) ∧
      ∀ v s x, R < ‖x‖ → w.val v s x = 0 := by
  obtain ⟨K,hK,h⟩ := w.property.2.2
  obtain ⟨R,hR⟩ := (hK.image continuous_snd).isBounded.subset_closedBall (0 : E n)
  obtain ⟨M,hM⟩ := (isCompact_univ.prod hK).exists_bound_of_continuousOn
    ((weight_cont w).comp (f := fun p : Direction n × ℝ × E n =>
      ((p.1,p.2.1),p.2.2)) (by fun_prop)).continuousOn
  refine ⟨R,max M 0,le_max_right _ _,fun v s x => ?_,fun v s x hx => h v s x fun hk => ?_⟩
  · by_cases hk : (s,x) ∈ K
    · exact (hM (v,s,x) ⟨mem_univ _,hk⟩).trans (le_max_left _ _)
    · rw [h v s x hk,norm_zero]; exact le_max_right _ _
  · exact hx.not_ge (mem_closedBall_zero_iff.mp (hR (mem_image_of_mem Prod.snd hk)))


private lemma average {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {a : Measure A} [SFinite a] {b : Measure B} [IsFiniteMeasure b] {F : A × B → ℂ}
    (h : MemLp F 2 (a.prod b)) : MemLp (fun x => ∫ y, F (x,y) ∂b) 2 a := by
  have hm := h.aestronglyMeasurable
  have hi := (memLp_two_iff_integrable_sq_norm hm).mp h
  have ha := hm.integral_prod_right'
  apply (memLp_two_iff_integrable_sq_norm ha).mpr
  apply (hi.integral_prod_left.mul_const (b.real univ)).mono' (ha.norm.pow 2)
  filter_upwards [hm.prodMk_left, hi.prod_right_ae] with x hx hix
  have hx' : MemLp (fun y => F (x,y)) 2 b :=
    (memLp_two_iff_integrable_sq_norm hx).mpr hix
  have hc := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using hx' : MemLp (fun y => F (x,y)) (ENNReal.ofReal 2) b)
    (memLp_const (1 : ℂ))
  simp only [norm_one,mul_one,Real.rpow_two,one_pow,integral_const,smul_eq_mul,
    ← Real.sqrt_eq_rpow] at hc
  rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm _).trans hc) 2).trans ?_
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (measureReal_nonneg)]

private lemma inc_qmp (c : Direction n) :
    Measure.QuasiMeasurePreserving inc (ν n) (μ n) := by
  have hi : Measurable (@inc n) := by unfold inc dot; fun_prop
  refine ⟨hi, ?_⟩
  rw [← (preserve c).map_eq, Measure.map_map hi (preserve c).measurable,
    show inc ∘ coords c = Prod.fst from funext (inc_coords c)]
  exact Measure.quasiMeasurePreserving_fst.absolutelyContinuous

private def wt (w : RadonWeight n) (p : Direction n × E n) :=
  w.val p.1 (inc p).2 p.2

private lemma wt_meas (w : RadonWeight n) : Measurable (wt w) :=
  (weight_cont w).measurable.comp (f := fun p : Direction n × E n => (inc p,p.2))
    (by unfold inc dot; fun_prop)

private lemma ball_zero (w : RadonWeight n) {R : ℝ}
    (h : ∀ v s x, R < ‖x‖ → w.val v s x = 0)
    (c : Direction n) (d : D n) (y : perp c) (hy : y ∉ closedBall (0 : perp c) R) :
    w.val d.1 d.2 (pt c d y) = 0 := by
  apply h
  rw [mem_closedBall_zero_iff,not_le] at hy
  have hb := (le_max_right _ _).trans (C05_01.splitNorm d.1 d.2 (frame c d.1 y))
  rw [LinearIsometryEquiv.norm_map] at hb
  exact hy.trans_le hb

private def fw (w : RadonWeight n) (f : E n → ℂ) (c : Direction n) (p : D n × perp c) :=
  w.val p.1.1 p.1.2 (pt c p.1 p.2) * f (pt c p.1 p.2)

private lemma fw_eq (w : RadonWeight n) (f : E n → ℂ) (c : Direction n) (d : D n) :
    weightedRadon w f d.1 d.2 = ∫ y, fw w f c (d,y) :=
  ((OrthogonalCoordinates.integrals d.1 (frame c d.1)).1
    (fun z => w.val d.1 d.2 (d.2 • d.1.val + z.val) * f (d.2 • d.1.val + z.val))).symm

private lemma finiteBall (c : Direction n) (R : ℝ) :
    IsFiniteMeasure (volume.restrict (closedBall (0 : perp c) R)) :=
  isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne

private lemma forwardLp (w : RadonWeight n) (c : Direction n) {f : E n → ℂ}
    (hf : MemLp f 2 volume) :
    MemLp (Function.uncurry (weightedRadon w f)) 2 (μ n) := by
  obtain ⟨R,M,_,hm,hr⟩ := bounds w
  let S := closedBall (0 : perp c) R
  have := finiteBall c R
  have h := (hf.comp_snd (surfaceMeasure n)).comp_measurePreserving (preserve c)
  have hw : Measurable (fun p : D n × perp c => w.val p.1.1 p.1.2 (pt c p.1 p.2)) :=
    (weight_cont w).measurable.comp (measurable_fst.prodMk (pt_meas c))
  have hF : MemLp (fw w f c) 2 ((μ n).prod volume) := by
    apply h.of_le_mul (c := M) (hw.aestronglyMeasurable.mul h.aestronglyMeasurable)
    exact Eventually.of_forall fun p => by
      rw [Pi.mul_apply]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hm _ _ _) (norm_nonneg _)
  have hs : MemLp (fw w f c) 2 ((μ n).prod (volume.restrict S)) := by
    simpa only [← Measure.prod_restrict, Measure.restrict_univ] using hF.restrict (univ ×ˢ S)
  apply (average hs).ae_eq
  refine Eventually.of_forall fun d => ?_
  change (∫ y in S, fw w f c (d,y)) = weightedRadon w f d.1 d.2
  rw [fw_eq w f c d]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  simp only [fw,ball_zero w hr c d y hy,zero_mul]

private def bw (w : RadonWeight n) (g : D n → ℂ) (p : Direction n × E n) :=
  conj (wt w p) * g (inc p)

private lemma liftLp (w : RadonWeight n) (c : Direction n) {g : D n → ℂ}
    (hg : MemLp g 2 (μ n)) : MemLp (bw w g) 2 (ν n) := by
  obtain ⟨R,M,hm0,hm,hr⟩ := bounds w
  have hme : AEStronglyMeasurable (bw w g) (ν n) :=
    (wt_meas w).aestronglyMeasurable.star.mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving (inc_qmp c))
  rw [← (preserve c).map_eq] at hme ⊢
  apply (memLp_map_measure_iff hme (preserve c).measurable.aemeasurable).mpr
  let S := closedBall (0 : perp c) R
  have := finiteBall c R
  have hi : MemLp (Set.indicator (univ ×ˢ S) (fun p : D n × perp c => g p.1)) 2
      ((μ n).prod volume) := by
    apply (memLp_indicator_iff_restrict
      (MeasurableSet.prod MeasurableSet.univ measurableSet_closedBall).nullMeasurableSet).mpr
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    exact hg.comp_fst _
  apply hi.of_le_mul (c := M) (hme.comp_aemeasurable (preserve c).measurable.aemeasurable)
  refine Eventually.of_forall fun p => ?_
  simp only [Function.comp_apply,bw,wt,inc_coords]
  by_cases hy : p.2 ∈ S
  · rw [Set.indicator_of_mem (show p ∈ univ ×ˢ S from ⟨mem_univ _,hy⟩),
      norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hm _ _ _) (norm_nonneg _)
  · change ‖conj (w.val p.1.1 p.1.2 (pt c p.1 p.2)) * g p.1‖ ≤ _
    rw [ball_zero w hr c p.1 p.2 hy,map_zero,zero_mul,norm_zero]
    exact mul_nonneg hm0 (norm_nonneg _)

private lemma backLp (w : RadonWeight n) (c : Direction n) {g : D n → ℂ}
    (hg : MemLp g 2 (μ n)) : MemLp (back w g) 2 volume :=
  average (F := fun p : E n × Direction n => bw w g p.swap) ((liftLp w c hg).comp_measurePreserving (Measure.measurePreserving_swap))

private lemma pair (w : RadonWeight n) (c : Direction n) {f : E n → ℂ}
    {g : D n → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 (μ n)) :
    (∫ d, conj (weightedRadon w f d.1 d.2) * g d ∂μ n) =
      ∫ x, conj (f x) * back w g x := by
  let H := fun p : Direction n × E n => conj (f p.2) * bw w g p
  have hi : Integrable H (ν n) :=
    (hf.comp_snd (surfaceMeasure n)).star.integrable_mul (liftLp w c hg)
  have hp := preserve c
  have he : (∫ p, H (coords c p) ∂(μ n).prod volume) = ∫ p, H p ∂ν n := by
    have hm := hi.aestronglyMeasurable
    rw [← hp.map_eq] at hm ⊢
    exact (integral_map hp.measurable.aemeasurable hm).symm
  have hc := hp.integrable_comp_of_integrable hi
  simp only [Function.comp_def] at hc
  rw [integral_prod _ hc,integral_prod_symm _ hi] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    refine Eventually.of_forall fun d => ?_
    dsimp only
    rw [fw_eq w f c d, ← integral_conj, ← integral_mul_const]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    simp only [H,bw,wt,inc_coords,fw,map_mul]
    unfold coords
    dsimp
    ring
  · apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only
    unfold back
    rw [← integral_const_mul]
    rfl

private lemma boundedPair {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [InnerProductSpace ℂ X] [InnerProductSpace ℂ Y] [CompleteSpace X] [CompleteSpace Y]
    (A : X → Y) (B : Y → X)
    (h : ∀ x y, inner ℂ (A x) y = inner ℂ x (B y)) :
    ∃ T : X →L[ℂ] Y, ∀ x, T x = A x := by
  let L : X →ₗ[ℂ] Y := {
    toFun := A
    map_add' := fun x z => ext_inner_right ℂ fun y => by
      rw [h, inner_add_left, inner_add_left, h, h]
    map_smul' := fun a x => ext_inner_right ℂ fun y => by
      simp only [RingHom.id_apply,h, inner_smul_left] }
  have hc : Continuous L := by
    apply L.continuous_of_seq_closed_graph
    intro u x y hu hy
    apply ext_inner_right ℂ
    intro z
    change inner ℂ y z = inner ℂ (A x) z
    rw [h]
    have ht : Tendsto (fun i => inner ℂ (A (u i)) z) atTop (𝓝 (inner ℂ y z)) :=
      hy.inner tendsto_const_nhds
    simp_rw [h] at ht
    exact tendsto_nhds_unique ht (hu.inner tendsto_const_nhds)
  exact ⟨⟨L,hc⟩,fun _ => rfl⟩

private lemma innerLp {X : Type} [MeasurableSpace X] {m : Measure X}
    {f g : X → ℂ} (hf : MemLp f 2 m) (hg : MemLp g 2 m) :
    inner ℂ (hf.toLp f) (hg.toLp g) = ∫ x, conj (f x) * g x ∂m := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy,RCLike.inner_apply']

private lemma realize (w : RadonWeight n) (c : Direction n) :
    ∃ T : Obj n →L[ℂ] Data n, realizes w T := by
  let A := fun f : Obj n => (forwardLp w c (Lp.memLp f)).toLp _
  let B := fun g : Data n => (backLp w c (Lp.memLp g)).toLp _
  have H (f : E n → ℂ) (hf : MemLp f 2 volume) (g : D n → ℂ) (hg : MemLp g 2 (μ n)) :
      inner ℂ ((forwardLp w c hf).toLp _) (hg.toLp g) =
      inner ℂ (hf.toLp f) ((backLp w c hg).toLp _) := by
    rw [innerLp,innerLp]
    exact pair w c hf hg
  have H' (f : Obj n) (g : Data n) : inner ℂ (A f) g = inner ℂ f (B g) := by
    have h := H f (Lp.memLp f) g (Lp.memLp g)
    erw [Lp.toLp_coeFn,Lp.toLp_coeFn] at h
    exact h
  obtain ⟨T,hT⟩ := boundedPair A B H'
  refine ⟨T,?_,?_⟩
  · intro f hf
    have he : T (hf.toLp f) = (forwardLp w c hf).toLp _ := by
      apply ext_inner_right ℂ
      intro g
      erw [hT,H']
      have h := H f hf g (Lp.memLp g)
      erw [Lp.toLp_coeFn] at h
      exact h.symm
    erw [he]
    exact MemLp.coeFn_toLp _
  · intro g hg
    have he : T.adjoint (hg.toLp g) = (backLp w c hg).toLp _ := by
      apply ext_inner_left ℂ
      intro f
      erw [ContinuousLinearMap.adjoint_inner_right,hT]
      have h := H f (Lp.memLp f) g hg
      erw [Lp.toLp_coeFn] at h
      exact h
    erw [he]
    exact MemLp.coeFn_toLp _

private abbrev Triple (c : Direction n) := E n × Direction n × perp c

private def zpt (c : Direction n) (p : Triple c) :=
  pt c (inc (p.2.1,p.1)) p.2.2

private def density (w : RadonWeight n) (c : Direction n) (φ : C(E n × E n, ℂ))
    (p : Triple c) :=
  conj (wt w (p.2.1,p.1)) *
    (w.val p.2.1 (dot p.1 p.2.1.val) (zpt c p) * φ (p.1,zpt c p))

private lemma density_meas (w : RadonWeight n) (c : Direction n) (φ : C(E n × E n, ℂ)) :
    Measurable (density w c φ) := by
  have hi : Measurable (fun p : Triple c => inc (p.2.1,p.1)) := by unfold inc dot; fun_prop
  have hz : Measurable (zpt c) := (pt_meas c).comp (hi.prodMk (by fun_prop : Measurable
    (fun p : Triple c => p.2.2)))
  have hw := (weight_cont w).measurable.comp (hi.prodMk hz)
  have ht := (wt_meas w).comp (by fun_prop : Measurable (fun p : Triple c => (p.2.1,p.1)))
  exact (Complex.continuous_conj.measurable.comp ht).mul
    (hw.mul (φ.continuous.measurable.comp (measurable_fst.prodMk hz)))

private abbrev tripleMeasure (c : Direction n) : Measure (Triple c) :=
  volume.prod ((surfaceMeasure n).prod volume)

private lemma kernel_slice (w : RadonWeight n) (c : Direction n)
    (φ : C(E n × E n, ℂ)) (hi : Integrable (density w c φ) (tripleMeasure c)) :
    Integrable (slice w φ) volume ∧
    (∫ p, density w c φ p ∂tripleMeasure c) = ∫ x, slice w φ x := by
  have h : (fun x => ∫ p, density w c φ (x,p) ∂(surfaceMeasure n).prod volume)
      =ᵐ[volume] slice w φ := by
    filter_upwards [hi.prod_right_ae] with x hx
    rw [integral_prod _ hx]
    apply integral_congr_ae
    refine Eventually.of_forall fun v => ?_
    change (∫ y, density w c φ (x,v,y)) = conj (wt w (v,x)) *
      weightedRadon w (fun z => φ (x,z)) (inc (v,x)).1 (inc (v,x)).2
    rw [fw_eq w _ c (inc (v,x)), ← integral_const_mul]
    rfl
  exact ⟨hi.integral_prod_left.congr h,(integral_prod _ hi).trans (integral_congr_ae h)⟩

private lemma kernel_control (w : RadonWeight n) (c : Direction n) :
    ∃ (K : Set (E n)) (N : ℝ), IsCompact K ∧ 0 ≤ N ∧
      (∀ φ, Integrable (density w c φ) (tripleMeasure c)) ∧
      ∀ (φ : C(E n × E n, ℂ)) (B : ℝ), 0 ≤ B →
        (∀ x ∈ K, ∀ z ∈ K, ‖φ (x,z)‖ ≤ B) →
        ‖∫ p, density w c φ p ∂tripleMeasure c‖ ≤ N * B := by
  obtain ⟨R,M,hM,hm,hr⟩ := bounds w
  let K := closedBall (0 : E n) R
  let S : Set (Triple c) := K ×ˢ univ ×ˢ closedBall (0 : perp c) R
  have hk : IsCompact K := isCompact_closedBall _ _
  have hs : IsCompact S := hk.prod (isCompact_univ.prod (isCompact_closedBall _ _))
  have ht : tripleMeasure c S < ⊤ := hs.measure_lt_top
  have supp (φ : C(E n × E n, ℂ)) (p : Triple c) (hp : p ∉ S) :
      density w c φ p = 0 := by
    by_cases hx : p.1 ∈ K
    · have hy : p.2.2 ∉ closedBall (0 : perp c) R :=
        fun hy => hp ⟨hx,mem_univ _,hy⟩
      have hz : w.val p.2.1 (dot p.1 p.2.1.val) (zpt c p) = 0 :=
        ball_zero w hr c (inc (p.2.1,p.1)) p.2.2 hy
      simp [density,hz]
    · have hx' : R < ‖p.1‖ := lt_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h))
      have hz : wt w (p.2.1,p.1) = 0 := hr _ _ _ hx'
      simp [density,hz]
  have bound (φ : C(E n × E n, ℂ)) (B : ℝ) (hb : 0 ≤ B)
      (hφ : ∀ x ∈ K, ∀ z ∈ K, ‖φ (x,z)‖ ≤ B) (p : Triple c) (hp : p ∈ S) :
      ‖density w c φ p‖ ≤ M * (M * B) := by
    by_cases hz : zpt c p ∈ K
    · rw [density,norm_mul,norm_mul,Complex.norm_conj]
      exact mul_le_mul (hm _ _ _) (mul_le_mul (hm _ _ _) (hφ _ hp.1 _ hz)
        (norm_nonneg _) hM) (by positivity) hM
    · have h : R < ‖zpt c p‖ := lt_of_not_ge (fun h => hz (mem_closedBall_zero_iff.mpr h))
      simp only [density,hr _ _ _ h,zero_mul,mul_zero,norm_zero]
      positivity
  refine ⟨K,M * M * (tripleMeasure c).real S,hk,by positivity,?_,?_⟩
  · intro φ
    obtain ⟨B,hB⟩ := (hk.prod hk).exists_bound_of_continuousOn φ.continuous.continuousOn
    apply (integrableOn_iff_integrable_of_support_subset
      (show Function.support (density w c φ) ⊆ S from fun p hp =>
        Classical.byContradiction fun hn => hp (supp φ p hn))).mp
    apply (integrableOn_const (C := M * (M * max B 0)) ht.ne).mono'
      (density_meas w c φ).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hs.measurableSet] with p hp
    exact bound φ _ (le_max_right B 0)
      (fun x hx z hz => (hB (x,z) ⟨hx,hz⟩).trans (le_max_left _ _)) p hp
  · intro φ B hb hφ
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (supp φ)]
    exact (norm_setIntegral_le_of_norm_le_const ht (bound φ B hb hφ)).trans_eq (by ring)

private lemma tensor (w : RadonWeight n) (f h : C(E n, ℂ)) (x : E n) :
    slice w (fun p => h p.1 * f p.2) x =
      h x * back w (Function.uncurry (weightedRadon w f)) x := by
  unfold slice back
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  dsimp only [Function.uncurry,weightedRadon,R]
  rw [mul_left_comm (h x)]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => mul_left_comm _ _ _

private lemma kernel (w : RadonWeight n) (c : Direction n) (T : Obj n →L[ℂ] Data n)
    (ht : realizes w T) : normal w T := by
  obtain ⟨K,N,hk,hn,hi,hb⟩ := kernel_control w c
  let L : C(E n × E n, ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun φ => ∫ p, density w c φ p ∂tripleMeasure c
    map_add' := by
      intro φ ψ
      rw [← integral_add (hi φ) (hi ψ)]
      apply integral_congr_ae
      exact Eventually.of_forall fun p => by simp [density,mul_add]
    map_smul' := by
      intro a φ
      rw [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun p => by simp [density,smul_eq_mul]; ring }
  refine ⟨K,N,L,hk,hn,fun φ => kernel_slice w c φ (hi φ),hb,?_⟩
  intro f h hf
  let φ : C(E n × E n, ℂ) := ⟨fun p => h p.1 * f p.2,by fun_prop⟩
  have he : L φ = ∫ x, slice w φ x := (kernel_slice w c φ (hi φ)).2
  refine he.trans (integral_congr_ae ?_)
  have hg : MemLp (Function.uncurry (weightedRadon w f)) 2 (weightedDataMeasure n) :=
    forwardLp w c hf
  have eq : T (hf.toLp f) = hg.toLp _ :=
    Lp.ext ((ht.1 f hf).trans hg.coeFn_toLp.symm)
  rw [eq]
  filter_upwards [ht.2 _ hg] with x hx
  exact (tensor w f h x).trans (congrArg (h x * ·) hx.symm)

theorem result : Expected.result := by
  intro n w
  have hn := w.property.1
  have : NeZero n := ⟨by omega⟩
  have := (PolarVolume.sphere n).1
  obtain ⟨c,_⟩ := nonempty_of_measure_ne_zero
    (ne_of_gt (PolarVolume.sphere n).2.2)
  obtain ⟨T,ht⟩ := realize w c
  exact ⟨T,ht,kernel w c T ht⟩

end JointExpansions.AN16.WeightedAdjoint
