import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C06_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.CoerciveTime
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.EnergyControl
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace FourVolumes.EQ01.C06_06
open MeasureTheory Triple.Spec Forms.Spec Set Filter
open scoped Topology ContDiff
universe a b c
variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  (i : HilbertTriple 𝕜 V H) (T : {t : ℝ // 0 < t})
  {A : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜} {M α σ : ℝ}
local notation "μ" => Time.timeMeasure T
local notation "Y" => Lp (Antidual 𝕜 V) 2 μ
set_option maxHeartbeats 900000
private lemma agree {x : ℝ → V} {r s : ℝ → H}
    (hr : IsRepresentative i T x r) (hs : IsRepresentative i T x s) :
    EqOn r s (Icc 0 T.val) := by
  apply Measure.eqOn_Icc_of_ae_eq volume T.property.ne _ hr.1 hs.1
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact EventuallyEq.trans hr.2 (EventuallyEq.symm hs.2)

private def shift (A : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜) (σ : ℝ) (t : ℝ) :
    V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜 where
  toFun x := A t x + (σ : 𝕜) • (J i x).toLinearMap
  map_add' x y := by ext z; simp; ring
  map_smul' r x := by ext z; simp

private lemma shifted (ha : MeasurableFamily T A M) (hc : ShiftedCoercive i T A σ α) :
    MeasurableFamily T (shift i A σ) (M + |σ| * ‖J i‖) ∧
    ShiftedCoercive i T (shift i A σ) 0 α := by
  refine ⟨⟨fun x y => (ha.1 x y).add aestronglyMeasurable_const, ?_⟩, hc.1, ?_⟩
  · filter_upwards [ha.2] with t ht x y
    change ‖A t x y + (σ : 𝕜) * J i x y‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, RCLike.norm_ofReal, add_mul, add_mul]
    apply add_le_add (ht x y)
    rw [mul_assoc |σ| ‖J i‖, mul_assoc |σ|]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact ((J i x).le_opNorm y).trans (mul_le_mul_of_nonneg_right
      ((J i).le_opNorm x) (norm_nonneg _))
  · filter_upwards [hc.2] with t ht x
    change _ ≤ RCLike.re (A t x x + (σ : 𝕜) * inner 𝕜 (i.val x) (i.val x)) + _
    rw [map_add, RCLike.re_ofReal_mul, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, RCLike.ofReal_re, zero_mul, add_zero]
    exact ht x

private lemma weight {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (r : ℝ) (x : Lp E 2 μ) :
    ∃ y : Lp E 2 μ, ∀ᵐ t ∂μ, y t = (Real.exp (r*t) : 𝕜) • x t := by
  let a : ℝ → 𝕜 := fun t => (Real.exp (r*t) : 𝕜)
  have h : Continuous a := by unfold a; fun_prop
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image
    (h.norm.continuousOn : ContinuousOn _ (Icc 0 T.val))
  have hm : MemLp (fun t => a t • x t) 2 μ := by
    apply (Lp.memLp x).of_le_mul (c := C)
      (h.aestronglyMeasurable.smul (Lp.memLp x).aestronglyMeasurable)
    have htI : ∀ᵐ t ∂μ, t ∈ Ioo 0 T.val := ae_restrict_mem measurableSet_Ioo
    filter_upwards [htI] with t ht
    change ‖a t • x t‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC (mem_image_of_mem _ (Ioo_subset_Icc_self ht)))
      (norm_nonneg _)
  exact ⟨hm.toLp _, hm.coeFn_toLp⟩

section
variable [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
private lemma rescale (f F : Y) (g : H) (w u : Lp V 2 μ)
    (hf : ∀ᵐ t ∂μ, F t = (Real.exp (-σ*t) : 𝕜) • f t)
    (hu : ∀ᵐ t ∂μ, u t = (Real.exp (σ*t) : 𝕜) • w t)
    (hw : C02_06.scalarTests i T (shift i A σ) F g w) :
    C02_06.scalarTests i T A f g u := by
  intro η hη hz v
  let ξ := fun t => Real.exp (σ*t) * η t
  have hξ : ContDiff ℝ ∞ ξ := by unfold ξ; fun_prop
  have hzero : ξ =ᶠ[𝓝 T.val] 0 := by
    filter_upwards [hz] with t ht
    simp [ξ, ht]
  have e := hw ξ hξ hzero v
  have d (t : ℝ) : deriv ξ t =
      Real.exp (σ*t) * σ * η t + Real.exp (σ*t) * deriv η t := by
    simpa using ((((hasDerivAt_id' t).const_mul σ).exp).fun_mul
      (hη.differentiable (by simp) t).hasDerivAt).deriv
  unfold C02_06.identityAt at e ⊢
  refine Eq.trans ?_ (e.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hu] with t ht
    rw [ht,d]
    change _ = -J i (w t) (_ • v) +
      (A t (w t) (ξ t • v) + (σ : 𝕜) * J i (w t) (ξ t • v))
    simp only [ξ, RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, map_smulₛₗ,
      smul_apply, LinearMap.smul_apply, smul_eq_mul,
      RCLike.conj_ofReal, map_add, map_mul]
    ring
  · congr 1
    · apply integral_congr_ae
      filter_upwards [hf] with t ht
      rw [ht]
      simp only [ξ, RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smulₛₗ,
        smul_apply, smul_eq_mul, RCLike.conj_ofReal,
        neg_mul, Real.exp_neg, RCLike.ofReal_inv, map_mul]
      have hn : (Real.exp (σ*t) : 𝕜) ≠ 0 := by simp [Real.exp_ne_zero]
      field_simp
    · simp [ξ]
end

private lemma existence [TopologicalSpace.SeparableSpace V]
    (ha : MeasurableFamily T A M) (hc : ShiftedCoercive i T A σ α)
    (f : Y) (g : H) : ∃ p, IsEnergySolution i T (action A M) f g p := by
  let := NormedSpace.restrictScalars ℝ 𝕜 V
  obtain ⟨hb,hl⟩ := shifted i T ha hc
  obtain ⟨F,hF⟩ := weight T (𝕜 := 𝕜) (-σ) f
  obtain ⟨w,hw⟩ := (CoerciveTime.existence i T _ _ _ hb hl F g).2
  obtain ⟨u,hu⟩ := weight T (𝕜 := 𝕜) σ w
  have hs := (C02_06.recovery i T _ _ hb F g w).2.mpr hw
  obtain ⟨d,hd⟩ := (C02_06.recovery i T _ _ ha f g u).2.mp
    (rescale i T f F g w u hF hu hs)
  exact ⟨_,hd⟩

private lemma difference {f k : Y} {g h : H} {p q : EnergyPair 𝕜 V T}
    {u v : ℝ → H}
    (hp : IsEnergySolution i T (action A M) f g p)
    (hq : IsEnergySolution i T (action A M) k h q)
    (hu : IsRepresentative i T p.ofLp.1 u) (hv : IsRepresentative i T q.ofLp.1 v) :
    IsEnergySolution i T (action A M) (f-k : Y) (g-h) (p-q) ∧
    IsRepresentative i T (p-q).ofLp.1 (u-v) := by
  have hr : IsRepresentative i T (p-q).ofLp.1 (u-v) := by
    refine ⟨hu.1.sub hv.1, ?_⟩
    filter_upwards [hu.2,hv.2,Lp.coeFn_sub p.ofLp.1 q.ofLp.1] with t a b c
    change u t - v t = i.val ((p.ofLp.1 - q.ofLp.1) t)
    rw [a,b,c,Pi.sub_apply,map_sub]
  refine ⟨⟨?_,?_,u-v,hr,?_⟩,hr⟩
  · have a := hp.1
    have b := hq.1
    have eg : (C06_02.graph i T : Set _) = energySpace i T := C06_02.graph_eq i T
    rw [← eg] at a b ⊢
    exact (C06_02.graph i T).sub_mem a b
  · filter_upwards [hp.2.1,hq.2.1,Lp.coeFn_sub p.ofLp.1 q.ofLp.1,
      Lp.coeFn_sub p.ofLp.2 q.ofLp.2,Lp.coeFn_sub f k] with t a b c d e
    change (p.ofLp.2 - q.ofLp.2) t + action A M t ((p.ofLp.1 - q.ofLp.1) t) = _
    rw [d,c,e,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,map_sub,← a,← b]
    abel
  · obtain ⟨r,hr',r0⟩ := hp.2.2
    obtain ⟨s,hs',s0⟩ := hq.2.2
    have hz : (0 : ℝ) ∈ Icc 0 T.val := ⟨le_rfl,T.property.le⟩
    rw [Pi.sub_apply,agree i T hu hr' hz,agree i T hv hs' hz,r0,s0]

private lemma control {f : Y} {g : H} {p : EnergyPair 𝕜 V T}
    (ha : MeasurableFamily T A M)
    (hp : IsEnergySolution i T (action A M) f g p) :
    (∀ᵐ t ∂μ, p.ofLp.2 t (p.ofLp.1 t) + A t (p.ofLp.1 t) (p.ofLp.1 t) =
      f t (p.ofLp.1 t)) ∧
    (∀ᵐ t ∂μ, ‖p.ofLp.2 t‖ ≤ ‖f t‖ + M * ‖p.ofLp.1 t‖) := by
  constructor
  · filter_upwards [hp.2.1,Triple.action_ae ha] with t ht he
    rw [← ht,add_apply,he]
  · filter_upwards [hp.2.1,Triple.action_ae ha,ha.2] with t ht he hb
    let x := p.ofLp.1 t
    have hn : 0 ≤ M * ‖x‖ := by
      by_cases hx : x = 0
      · simp [hx]
      exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb x x)) (norm_pos_iff.mpr hx)
    have h : ‖action A M t x‖ ≤ M * ‖x‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ hn
      intro y
      rw [he]
      exact hb x y
    rw [eq_sub_of_add_eq ht]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl h)

private lemma vanish {C : ℝ} {p : EnergyPair 𝕜 V T} {u : ℝ → H}
    (hu : IsRepresentative i T p.ofLp.1 u) (hb : bound C T 0 0 p u) : p = 0 := by
  have hs := le_csSup (isCompact_Icc.bddAbove_image (hu.1.norm.pow 2))
    (mem_image_of_mem _ (show (0:ℝ) ∈ Icc 0 T.val from ⟨le_rfl,T.property.le⟩))
  unfold bound at hb
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, mul_zero] at hb
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 = 0
  change ‖u 0‖ ^ 2 ≤ sSup ((fun t => ‖u t‖ ^ 2) '' Icc 0 T.val) at hs
  nlinarith [sq_nonneg ‖u 0‖, sq_nonneg ‖p.ofLp.1‖, sq_nonneg ‖p.ofLp.2‖]

theorem lions : statement.{a,b,c} := by
  intro M α σ T hα
  obtain ⟨C,hC,hest⟩ := EnergyControl.estimate.{a,b,c} M α σ T hα
  refine ⟨C,hC,?_⟩
  intro 𝕜 V H _ _ _ _ _ _ _ _ i A ha hc f g
  have estimate (k : Lp (Antidual 𝕜 V) 2 (Time.timeMeasure T)) (h : H)
      (q : EnergyPair 𝕜 V T) (v : ℝ → H)
      (hq : IsEnergySolution i T (action A M) k h q)
      (hv : IsRepresentative i T q.ofLp.1 v) : bound C T k h q v := by
    obtain ⟨r,hr,r0⟩ := hq.2.2
    have e : v 0 = h := (agree i T hv hr ⟨le_rfl,T.property.le⟩).trans r0
    obtain ⟨he,hd⟩ := control i T ha hq
    exact hest i A ha hc k h ⟨q,hq.1⟩ v hv (by rw [e]) he hd
  constructor
  · obtain ⟨p,hp⟩ := existence i T ha hc f g
    refine ⟨p,hp,?_⟩
    intro q hq
    obtain ⟨u,hu,_⟩ := hp.2.2
    obtain ⟨v,hv,_⟩ := hq.2.2
    obtain ⟨hd,hr⟩ := difference i T hq hp hv hu
    have hb := estimate _ _ _ _ hd hr
    rw [sub_self,sub_self] at hb
    exact sub_eq_zero.mp (vanish i T hr hb)
  · intro p hp u hu
    refine ⟨estimate _ _ _ _ hp hu,?_⟩
    intro k h q hq v hv
    obtain ⟨hd,hr⟩ := difference i T hp hq hu hv
    exact estimate _ _ _ _ hd hr

end FourVolumes.EQ01.C06_06
