import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.EnergyTrace
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.TimeSmoothing
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C06_02
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace FourVolumes.EQ01.EnergyTrace
open MeasureTheory Triple.Spec Forms.Spec Set Filter
open scoped Topology ContDiff
variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  (i : HilbertTriple 𝕜 V H) (T : {t : ℝ // 0 < t})
local notation "μ" => Time.timeMeasure T
local notation "I" => Icc (0 : ℝ) T.val

private lemma normPair {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (x : Lp E 2 μ) (y : Lp F 2 μ) {u : ℝ → E} {v : ℝ → F}
    (hx : x =ᵐ[μ] u) (hy : y =ᵐ[μ] v) :
    (∫ t, ‖u t‖ * ‖v t‖ ∂μ) =
      inner ℝ ((Lp.memLp x).norm.toLp _) ((Lp.memLp y).norm.toLp _) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx, hy, (Lp.memLp x).norm.coeFn_toLp, (Lp.memLp y).norm.coeFn_toLp]
    with t a b c d
  simp [c, d, a, b, mul_comm]

private lemma normAbs {E : Type*} [NormedAddCommGroup E] (x : Lp E 2 μ) :
    ‖(Lp.memLp x).norm.toLp _‖ = ‖x‖ := by
  rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
  exact Lp.aestronglyMeasurable x

private lemma timeEq : μ = volume.restrict I := restrict_Ioo_eq_restrict_Icc

private lemma mem {E : Type*} [NormedAddCommGroup E] {u : ℝ → E} (h : Continuous u) :
    MemLp u 2 μ := by
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image (h.norm.continuousOn (s := I))
  apply MemLp.of_bound h.aestronglyMeasurable C
  rw [timeEq]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hC (mem_image_of_mem _ ht)

private def bound (x : Lp V 2 μ) (d : Lp (Antidual 𝕜 V) 2 μ) :=
  T.val⁻¹ * ‖i.val.compLp x‖ ^ 2 + 2 * ‖d‖ * ‖x‖

section
variable [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
private lemma smoothBound {u : ℝ → V} (hu : ContDiff ℝ ∞ u)
    (x : Lp V 2 μ) (d : Lp (Antidual 𝕜 V) 2 μ)
    (hx : x =ᵐ[μ] u) (hd : d =ᵐ[μ] J i ∘ deriv u) (t : ℝ) (ht : t ∈ I) :
    ‖i.val (u t)‖ ^ 2 ≤ bound i T x d := by
  let := InnerProductSpace.rclikeToReal 𝕜 H
  let f := i.val ∘ u
  let g := J i ∘ deriv u
  let D := fun s => 2 * inner ℝ (f s) (i.val (deriv u s))
  have cf : Continuous f := i.val.continuous.comp hu.continuous
  have cd := hu.continuous_deriv (by simp)
  have cD : Continuous D := continuous_const.mul (cf.inner (i.val.continuous.comp cd))
  have cg : Continuous g := (J i).continuous.comp cd
  have step (s : ℝ) (hs : s ∈ I) :
      ‖f t‖ ^ 2 - 2 * ‖d‖ * ‖x‖ ≤ ‖f s‖ ^ 2 := by
    rw [sub_le_comm]
    have hder (r : ℝ) : HasDerivAt (fun a => ‖f a‖ ^ 2) (D r) r :=
      ((i.val.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r
        ((hu.differentiable (by simp) r).hasDerivAt)).norm_sq
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := t)
      (fun r _ => hder r) (cD.intervalIntegrable _ _)
    rw [← eq]
    calc
      _ ≤ ‖∫ r in s..t, D r‖ := le_abs_self _
      _ ≤ ∫ r in uIoc s t, ‖D r‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ r, ‖D r‖ ∂μ := by
        rw [timeEq]
        apply setIntegral_mono_set (cD.norm.integrableOn_Icc) (Eventually.of_forall fun r => norm_nonneg _)
        exact Eventually.of_forall fun r hr =>
          ⟨(le_min hs.1 ht.1).trans hr.1.le, hr.2.trans (max_le hs.2 ht.2)⟩
      _ ≤ ∫ r, 2 * (‖g r‖ * ‖u r‖) ∂μ := by
        rw [timeEq]
        refine integral_mono cD.norm.integrableOn_Icc
          (continuous_const.mul (cg.norm.mul hu.continuous.norm)).integrableOn_Icc ?_
        intro r
        change ‖2 * RCLike.re (g r (u r))‖ ≤ _
        rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((RCLike.abs_re_le_norm _).trans
          ((g r).le_opNorm _)) (by norm_num)
      _ ≤ _ := by
        rw [integral_const_mul, normPair T d x hd hx, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa only [normAbs] using real_inner_le_norm ((Lp.memLp d).norm.toLp _)
          ((Lp.memLp x).norm.toLp _)
  have av := integral_mono_ae (integrable_const («μ» := μ) (‖f t‖ ^ 2 - 2 * ‖d‖ * ‖x‖))
    (show Integrable (fun s => ‖f s‖ * ‖f s‖) μ by
      rw [timeEq]; exact (cf.norm.mul cf.norm).integrableOn_Icc)
    (by
      filter_upwards [show ∀ᵐ s ∂μ, s ∈ I by rw [timeEq]; exact ae_restrict_mem measurableSet_Icc] with s hs
      simpa only [sq] using step s hs)
  have hf : i.val.compLp x =ᵐ[μ] f := by
    filter_upwards [i.val.coeFn_compLp x, hx] with s a b
    exact a.trans (congrArg i.val b)
  have mass : (μ).real univ = T.val := by
    rw [timeEq, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal T.property.le]
  rw [integral_const, normPair T _ _ hf hf, real_inner_self_eq_norm_sq, normAbs,
    smul_eq_mul, mass] at av
  unfold bound
  rw [← sub_le_iff_le_add, le_inv_mul_iff₀ T.property]
  exact av
end

private lemma tendBound {α : Type*} {l : Filter α} {x : α → Lp V 2 μ}
    {d : α → Lp (Antidual 𝕜 V) 2 μ} {a b}
    (hx : Tendsto x l (𝓝 a)) (hd : Tendsto d l (𝓝 b)) :
    Tendsto (fun n => bound i T (x n) (d n)) l (𝓝 (bound i T a b)) := by
  have h := ((i.val.compLpL 2 μ).continuous.tendsto a).comp hx
  exact (tendsto_const_nhds.mul (h.norm.pow 2)).add ((tendsto_const_nhds.mul hd.norm).mul hx.norm)

private lemma lpConv {E : Type*} [NormedAddCommGroup E] {u : ℕ → ℝ → E}
    (hu : ∀ n, MemLp (u n) 2 μ) (x : Lp E 2 μ)
    (h : Tendsto (fun n => eLpNorm (u n - (x : ℝ → E)) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => (hu n).toLp _) atTop (𝓝 x) := by
  have a := (Lp.tendsto_Lp_iff_tendsto_eLpNorm (fun n => (hu n).toLp _) x (Lp.memLp x)
    (fi := atTop)).2
  rw [Lp.toLp_coeFn] at a
  apply a
  apply h.congr
  exact fun n => eLpNorm_congr_ae ((hu n).coeFn_toLp.symm.sub (EventuallyEq.rfl))

private lemma existsRep (p : energySpace i T) :
    ∃ r, IsRepresentative i T p.val.ofLp.1 r ∧
      ∀ t ∈ I, ‖r t‖ ^ 2 ≤ bound i T p.val.ofLp.1 p.val.ofLp.2 := by
  let := NormedSpace.restrictScalars ℝ 𝕜 V
  let : IsScalarTower ℝ 𝕜 V := IsScalarTower.restrictScalars ℝ 𝕜 V
  let a := p.val.ofLp.1
  let b := p.val.ofLp.2
  obtain ⟨u,hu,hx,hd⟩ := timeSmoothing T ((J i).restrictScalars ℝ) a b
    (Lp.memLp a) (Lp.memLp b) p.property
  have mx n := mem T (hu n).continuous
  have md n := mem T ((J i).continuous.comp ((hu n).continuous_deriv (by simp)))
  let x := fun n => (mx n).toLp _
  let d := fun n => (md n).toLp _
  have tx : Tendsto x atTop (𝓝 a) := lpConv T mx a hx
  have td : Tendsto d atTop (𝓝 b) := lpConv T md b hd
  let F := fun n => i.val ∘ u n
  have est (m n : ℕ) (t : ℝ) (ht : t ∈ I) :
      dist (F m t) (F n t) ^ 2 ≤ bound i T (x m - x n) (d m - d n) := by
    rw [dist_eq_norm_sub]
    change ‖i.val (u m t) - i.val (u n t)‖ ^ 2 ≤ _
    rw [← map_sub]
    apply smoothBound i T ((hu m).sub (hu n)) _ _ _ _ t ht
    · exact (Lp.coeFn_sub _ _).trans ((mx m).coeFn_toLp.sub (mx n).coeFn_toLp)
    · filter_upwards [Lp.coeFn_sub (d m) (d n), (md m).coeFn_toLp, (md n).coeFn_toLp]
        with s h h₁ h₂
      rw [h, Pi.sub_apply]
      change d m s - d n s = J i (deriv (u m - u n) s)
      rw [deriv_sub ((hu m).differentiable (by simp) s) ((hu n).differentiable (by simp) s),
        map_sub]
      exact congrArg₂ (· - ·) h₁ h₂
  have cau : UniformCauchySeqOn F atTop I := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε he
    have h := tendBound i T ((tx.comp (tendsto_fst (g := atTop))).sub (tx.comp tendsto_snd))
      ((td.comp tendsto_fst).sub (td.comp tendsto_snd))
    rw [prod_atTop_atTop_eq, sub_self, sub_self] at h
    have z : bound i T 0 0 = 0 := by
      change T.val⁻¹ * ‖(i.val.compLpL 2 μ) 0‖ ^ 2 + _ = _
      simp
    rw [z] at h
    obtain ⟨⟨k,l⟩,hk⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (pow_pos he 2)))
    refine ⟨max k l, fun m hm n hn t ht => ?_⟩
    have hlt := (est m n t ht).trans_lt (hk (m,n)
      ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hn⟩)
    exact lt_of_pow_lt_pow_left₀ 2 he.le hlt
  let r := fun t => limUnder atTop (fun n => F n t)
  have hr (t) (ht : t ∈ I) : Tendsto (fun n => F n t) atTop (𝓝 (r t)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cau.cauchySeq ht))
  refine ⟨r, ⟨(cau.tendstoUniformlyOn_of_tendsto hr).continuousOn
    (Eventually.frequently (Eventually.of_forall fun n =>
      (i.val.continuous.comp (hu n).continuous).continuousOn)), ?_⟩, ?_⟩
  · obtain ⟨k,hk,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp tx).exists_seq_tendsto_ae
    filter_upwards [hlim, ae_all_iff.2 (fun n => (mx n).coeFn_toLp),
      show ∀ᵐ t ∂μ, t ∈ I by rw [timeEq]; exact ae_restrict_mem measurableSet_Icc]
      with t h e ht
    apply tendsto_nhds_unique ((hr t ht).comp hk.tendsto_atTop)
    exact ((i.val.continuous.tendsto _).comp h).congr
      (fun n => congrArg i.val (e (k n)))
  · intro t ht
    exact le_of_tendsto_of_tendsto ((hr t ht).norm.pow 2) (tendBound i T tx td)
      (Eventually.of_forall fun n => smoothBound i T (hu n) _ _ (mx n).coeFn_toLp
        (md n).coeFn_toLp t ht)

private lemma unique {x : ℝ → V} {r s : ℝ → H}
    (hr : IsRepresentative i T x r) (hs : IsRepresentative i T x s) :
    EqOn r s I := by
  apply Measure.eqOn_Icc_of_ae_eq volume T.property.ne _ hr.1 hs.1
  rw [← timeEq T]
  exact EventuallyEq.trans hr.2 (EventuallyEq.symm hs.2)

theorem energyTrace : statement := by
  intro 𝕜 V H _ _ _ _ _ _ _ i T
  choose r hr hb using existsRep i T
  refine ⟨r, fun p => ⟨hr p, fun s hs => unique i T hs (hr p), hb p⟩, ?_⟩
  intro p ε he
  have cv : Tendsto (fun q : energySpace i T => q.val.ofLp) (𝓝 p) (𝓝 p.val.ofLp) :=
    ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_subtype_val).tendsto p
  have h := tendBound i T (((continuous_fst.tendsto _).comp cv).sub_const p.val.ofLp.1)
    (((continuous_snd.tendsto _).comp cv).sub_const p.val.ofLp.2)
  rw [sub_self, sub_self] at h
  have z : bound i T 0 0 = 0 := by
    change T.val⁻¹ * ‖(i.val.compLpL 2 (Time.timeMeasure T)) 0‖ ^ 2 + _ = _
    simp
  rw [z] at h
  obtain ⟨δ,hδ,hsmall⟩ := Metric.eventually_nhds_iff.mp
    (h.eventually (gt_mem_nhds (pow_pos he 2)))
  refine ⟨δ,hδ,fun q hq t ht => ?_⟩
  have mg (u : energySpace i T) : u.val ∈ C06_02.graph i T := by
    change u.val ∈ (C06_02.graph i T : Set _)
    rw [C06_02.graph_eq]
    exact u.property
  let w : energySpace i T := ⟨q.val - p.val, by
    change q.val - p.val ∈ Triple.energySpace i T
    rw [← C06_02.graph_eq]
    exact (C06_02.graph i T).sub_mem (mg q) (mg p)⟩
  have hw : IsRepresentative i T w.val.ofLp.1 (r q - r p) := by
    refine ⟨(hr q).1.sub (hr p).1, ?_⟩
    filter_upwards [(hr q).2, (hr p).2, Lp.coeFn_sub q.val.ofLp.1 p.val.ofLp.1]
      with s a b c
    change r q s - r p s = i.val ((q.val.ofLp.1 - p.val.ofLp.1) s)
    rw [a, b, c, Pi.sub_apply, map_sub]
  rw [dist_eq_norm_sub, show r q t - r p t = r w t from unique i T hw (hr w) ht]
  exact lt_of_pow_lt_pow_left₀ 2 he.le ((hb w t ht).trans_lt (hsmall hq))

end FourVolumes.EQ01.EnergyTrace
