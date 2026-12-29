import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.LocalBVCompact
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ConstantDistribution
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BVFromMeasure
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
open MeasureTheory Filter Topology Metric Set
open scoped ContDiff ENNReal
namespace A056.Smoothing
variable {n : ℕ} {Ω U K : Set (E n)}

private abbrev axis (i : Fin n) : E n := EuclideanSpace.single i 1

private lemma var_bound {f : E n → ℝ} (hf : ContDiff ℝ 1 f)
    (_hu : IsOpen U) (hk : IsCompact (closure U)) :
    bvVariation f U ≤ ENNReal.ofReal (∑ i : Fin n, ∫ x in U, ‖fderiv ℝ f x (axis i)‖) := by
  refine iSup_le fun X => iSup_le fun h => iSup_le fun b => ENNReal.ofReal_le_ofReal ?_
  let g := fun (i : Fin n) => (EuclideanSpace.proj i : E n →L[ℝ] ℝ) ∘ X
  have hg (i) : ContDiff ℝ 1 (g i) := (EuclideanSpace.proj i).contDiff.comp h.1
  have sz (i) : tsupport (g i) ⊆ tsupport X := by
    apply closure_mono
    intro x hx he
    exact hx (by simp [g,he])
  have cg (i) : HasCompactSupport (g i) := h.2.1.of_isClosed_subset (isClosed_tsupport _) (sz i)
  have eq (x) : divergence X x = ∑ i, fderiv ℝ (g i) x (axis i) := by
    rw [divergence,LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis,
      Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply]
    unfold g
    rw [fderiv_comp x (EuclideanSpace.proj i).differentiableAt (h.1.differentiable one_ne_zero x),
      ContinuousLinearMap.fderiv]
    rfl
  have cf (i) : Continuous (fun x => fderiv ℝ f x (axis i)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ig (i) : Integrable (fun x => f x * fderiv ℝ (g i) x (axis i)) :=
    (hf.continuous.mul (((hg i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ).integrable_of_hasCompactSupport (HasCompactSupport.mul_left (by
        refine ((cg i).fderiv ℝ).of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
        intro x hx he
        exact hx (by simp [he])))
  simp_rw [eq, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => (ig i).integrableOn)]
  apply Finset.sum_le_sum
  intro i _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    have e : fderiv ℝ (g i) x = 0 := not_not.mp fun a =>
      hx (h.2.2 (sz i (support_fderiv_subset ℝ a)))
    simp [e]), integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (((cf i).mul (hg i).continuous).integrable_of_hasCompactSupport (cg i).mul_left)
      (ig i) ((hf.continuous.mul (hg i).continuous).integrable_of_hasCompactSupport (cg i).mul_left)
      (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => (hg i).differentiable one_ne_zero x),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (f := g i) (fun hh => hx (h.2.2 (sz i hh))), mul_zero])]
  refine (neg_le_abs _).trans ?_
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (((cf i).norm.continuousOn.integrableOn_compact hk).mono_set subset_closure)
  exact Eventually.of_forall fun x => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((PiLp.norm_apply_le (X x) i).trans (b x))

private lemma eventually_inside (ho : IsOpen Ω) (hk : IsCompact K) (hs : K ⊆ Ω) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), K ⊆ inside Ω t := by
  obtain ⟨r, hr, hro⟩ := hk.exists_cthickening_subset_open ho hs
  filter_upwards [(eventually_lt_nhds hr).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))] with t htr
  exact fun x hx => (closedBall_subset_closedBall htr.le).trans
    ((closedBall_subset_cthickening hx r).trans hro)

private lemma mass_bound (ho : IsOpen Ω) (hu : IsOpen U) (hk : IsCompact (closure U))
    (hs : closure U ⊆ Ω) (μ : LocalVectorMeasure Ω ℝ) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), (∫ x in U, ‖smooth (byVector μ) t x‖) ≤ C := by
  let := ho.locallyCompactSpace
  obtain ⟨W,ow,kw,sw,cw⟩ := exists_open_between_and_isCompact_closure hk ho hs
  obtain ⟨η,he,be,se,oe⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) ow hk.isClosed kw
  have et : tsupport η = closure W := congrArg closure se
  have ke : HasCompactSupport η := show IsCompact (tsupport η) from et.symm ▸ cw
  have es : tsupport η ⊆ Ω := et.symm ▸ sw
  obtain ⟨reg,vag,_⟩ := measureSmooth Ω μ.variation ho μ.variation_radon.2.1
  refine ⟨byMeasure μ.variation η + 1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_inside ho ke es,
    (vag η he.continuous ke es).eventually (gt_mem_nhds (lt_add_one _))] with t ht hi hb
  let g := smooth (byMeasure μ.variation) t
  have pos (x) : 0 ≤ η x • g x := mul_nonneg (be (mem_range_self x)).1
    (integral_nonneg fun _ => (scaledMollifier_properties n t ht).2.2.1 _)
  have int : Integrable (fun x => η x • g x) := by
    apply (integrableOn_iff_integrable_of_support_subset (s := tsupport η)
      (fun x hx => subset_tsupport η (fun e => hx (by simp [e])))).mp
    exact (he.continuous.continuousOn.smul ((reg t ht).1.continuousOn.mono hi)).integrableOn_compact ke
  have su : U ⊆ tsupport η := subset_closure.trans (kw.trans (et.symm ▸ subset_closure))
  refine le_trans ?_ (le_of_lt hb)
  unfold byFunction
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (mt (@es x) hx),zero_smul])]
  refine le_trans ?_ (setIntegral_le_integral (s := U) int (Eventually.of_forall pos))
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) int.integrableOn
  filter_upwards [ae_restrict_mem hu.measurableSet] with x hx
  rw [(oe x).mp (subset_closure hx),one_smul]
  exact (vectorSmooth Ω μ ho).2.2.2 t ht x (hi (su hx))
open private A056.BV.exhaustion from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.LocalBVCompact

private lemma approximants (ho : IsOpen Ω) (μ : LocalVectorMeasure Ω ℝ) :
    ∃ (t : ℕ → ℝ) (v : ℕ → E n → ℝ), Tendsto t atTop (𝓝[>] 0) ∧
      (∀ j, ContDiff ℝ 1 (v j)) ∧ ∀ K, IsCompact K → K ⊆ Ω →
        ∀ᶠ j in atTop, EqOn (v j) (smooth (byVector μ) (t j)) K := by
  obtain ⟨S,hm,hk,he,cover⟩ := A056.BV.exhaustion ho
  have sub (i) : S i ⊆ Ω := he ▸ subset_iUnion S i
  obtain ⟨a,_,pa,ta⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0 : ℝ)
  choose r pr sr using fun j => (hk j).exists_cthickening_subset_open ho (sub j)
  let t := fun j => min (r j) (a j)
  have pt (j) : 0 < t j := lt_min (pr j) (pa j)
  have tt : Tendsto t atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨squeeze_zero (fun j => (pt j).le) (fun j => min_le_right _ _) (tendsto_nhdsWithin_iff.mp ta).1,
      Eventually.of_forall pt⟩
  have aux (j) : ∃ f : E n → ℝ, ContDiff ℝ 1 f ∧ EqOn f (smooth (byVector μ) (t j)) (S j) := by
    obtain ⟨U,hU⟩ := enclose ho (hk j).cthickening (sr j)
    have := μ.property.1 U
    obtain ⟨hs,_,_,_,_,hc,_⟩ := scaledMollifier_properties n (t j) (pt j)
    let L := vectorAction (μ.val U)
    refine ⟨L ∘ shift hs.continuous hc,
      (L.contDiff.comp (shift_contDiff hs hc)).of_le (by simp), ?_⟩
    intro x hx
    exact (vector_eq μ _ U (hU _ ((kernel_support (pt j) x).trans
      ((closedBall_subset_closedBall (min_le_left _ _)).trans
        (closedBall_subset_cthickening hx _))))).symm
  choose v hv eq using aux
  refine ⟨t,v,tt,hv,fun K ck sk => ?_⟩
  obtain ⟨i,hi⟩ := cover K ck sk
  exact (eventually_ge_atTop i).mono fun j hj => (eq j).mono (hi.trans (hm hj))

private lemma sequence_bound {f : ℕ → E n → ℝ} {t : ℕ → ℝ}
    (ho : IsOpen Ω) (hu : IsOpen U) (hk : IsCompact (closure U)) (hs : closure U ⊆ Ω)
    (μ : LocalVectorMeasure Ω ℝ) (ht : Tendsto t atTop (𝓝[>] 0))
    (he : ∀ᶠ j in atTop, EqOn (f j) (smooth (byVector μ) (t j)) U) :
    ∃ C : ℝ, ∀ j, (∫ x in U, ‖f j x‖) ≤ C := by
  obtain ⟨C,hC⟩ := mass_bound ho hu hk hs μ
  have b : IsBoundedUnder (· ≤ ·) atTop (fun j => ∫ x in U, ‖f j x‖) := by
    refine ⟨C, ?_⟩
    change ∀ᶠ j in atTop, (∫ x in U, ‖f j x‖) ≤ C
    filter_upwards [he,ht.eventually hC] with j hj bj
    exact le_trans (le_of_eq (setIntegral_congr_fun hu.measurableSet
      (fun x hx => congrArg norm (hj hx)))) bj
  obtain ⟨B,hB⟩ := b.bddAbove_range
  exact ⟨B,fun j => hB (mem_range_self j)⟩

private lemma test_limit {v : ℕ → E n → ℝ} {u : E n → ℝ}
    (hv : TendstoL1Loc Ω v u) (φ : E n → ℝ) (hf : Continuous φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    Tendsto (fun j => byFunction Ω (v j) φ) atTop (𝓝 (byFunction Ω u φ)) := by
  let K := tsupport φ
  have eq (w : E n → ℝ) : byFunction Ω w φ = ∫ x in K, φ x * w x := by
    unfold byFunction
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx),zero_smul]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (f := φ) hx,zero_mul])]
    rfl
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf
  have hi {w : E n → ℝ} (hw : L1Loc Ω w) : IntegrableOn (fun x => φ x * w x) K :=
    (hw K hc hs).bdd_mul hf.aestronglyMeasurable (Eventually.of_forall hC)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
    (show Tendsto _ _ (𝓝 (0 : ℝ)) from mul_zero C ▸ (hv.2.2 K hc hs).const_mul C)
  rw [eq,eq,← integral_sub (hi (hv.1 j)) (hi hv.2.1),← integral_const_mul]
  refine norm_integral_le_of_norm_le (((hv.1 j K hc hs).sub (hv.2.1 K hc hs)).norm.const_mul C)
    (Eventually.of_forall fun x => ?_)
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem bvFromMeasure : Spec.bvFromMeasure := by
  intro n Ω ho μ D hD
  obtain ⟨t,v,ht,hv,eq⟩ := approximants ho μ
  obtain ⟨_,reg,vag,_⟩ := vectorSmooth Ω μ ho
  have loc (j) : L1Loc Ω (v j) := fun _ hk _ =>
    (hv j).continuous.continuousOn.integrableOn_compact hk
  have bounds (U : Set (E n)) (hu : IsOpen U) (hk : IsCompact (closure U)) (hs : closure U ⊆ Ω) :
      ∃ C : ℝ, ∀ j, (∫ x in U, ‖v j x‖) ≤ C ∧ bvVariation (v j) U ≤ ENNReal.ofReal C := by
    have he := (eq _ hk hs).mono fun j hj => hj.mono (subset_closure (s := U))
    obtain ⟨A,hA⟩ := sequence_bound ho hu hk hs μ ht he
    have de (i : Fin n) : ∀ᶠ j in atTop, EqOn (fun x => fderiv ℝ (v j) x (axis i))
        (smooth (byVector (D i)) (t j)) U := by
      filter_upwards [he,ht.eventually (eventually_inside ho hk hs),
        ht.eventually self_mem_nhdsWithin] with j hj hi hp
      intro x hx
      have e : v j =ᶠ[𝓝 x] smooth (byVector μ) (t j) :=
        Filter.Eventually.mono (hu.mem_nhds hx) fun y hy => hj hy
      dsimp only
      rw [e.fderiv_eq (𝕜 := ℝ)]
      exact commute Ω _ _ _ ho reg (hD i) _ hp (hi (subset_closure hx))
    choose B hB using fun i => sequence_bound
      (f := fun j x => fderiv ℝ (v j) x (axis i)) ho hu hk hs (D i) ht (de i)
    exact ⟨max A (∑ i, B i),fun j => ⟨(hA j).trans (le_max_left _ _),
      (var_bound (hv j) hu hk).trans (ENNReal.ofReal_le_ofReal
        ((Finset.sum_le_sum fun i _ => hB i j).trans (le_max_right _ _)))⟩⟩
  obtain ⟨s,u,ms,lim⟩ := BV.compactness ho v loc bounds
  have rep (φ : E n → ℝ) (hf : Continuous φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
      byVector μ φ = byFunction Ω u φ := by
    refine tendsto_nhds_unique ?_ (test_limit lim φ hf hc hs)
    apply ((vag φ hf hc hs).comp (ht.comp ms.tendsto_atTop)).congr'
    filter_upwards [ms.tendsto_atTop.eventually (eq _ hc hs)] with j hj
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ tsupport φ
    · exact congrArg (φ x • ·) (hj hx).symm
    · simp [image_eq_zero_of_notMem_tsupport hx]
  refine ⟨u,⟨lim.2.1,?_⟩,rep,?_⟩
  · intro U hu hk hs
    obtain ⟨C,hC⟩ := bounds U hu hk hs
    refine (BV.lsc lim (subset_closure.trans hs)).trans_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C)))
    exact liminf_le_of_le (h := fun b hb => by
      obtain ⟨j,hj⟩ := hb.exists
      exact hj.trans (hC (s j)).2)
  · intro i φ hf hc hs
    rw [hD i φ hf hc hs]
    have sub : tsupport (fun y => ((-1 : ℝ) ^ [axis i].length) * diff [axis i] φ y) ⊆ tsupport φ :=
      tsupport_mul_subset_right.trans (diff_support [axis i] φ)
    exact rep _ (continuous_const.mul (diff_smooth _ hf).continuous)
      (hc.of_isClosed_subset (isClosed_tsupport _) sub) (sub.trans hs)

end A056.Smoothing

