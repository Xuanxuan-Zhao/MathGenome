import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.CoerciveTime
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C02_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C07_10

noncomputable section
namespace FourVolumes.EQ01.CoerciveTime
open MeasureTheory Triple.Spec Forms.Spec Set Filter
universe a b c
variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  (i : HilbertTriple 𝕜 V H) (T : {t : ℝ // 0 < t})
local notation "μ" => Time.timeMeasure T
local notation "I" => Icc (0 : ℝ) T.val
local notation "X" => Lp V 2 μ
local notation "P" => WithLp 2 ((X) × H)
open private mem testGraph from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C02_06
open private evalB formula rate from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C06_03
variable [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
set_option maxHeartbeats 800000
open scoped ComplexConjugate
omit [IsScalarTower ℝ 𝕜 V] in
private lemma addRep {p q : P} {φ ψ : ℝ → V}
    (h : Represents i T p φ) (k : Represents i T q ψ) :
    Represents i T (p+q) (φ+ψ) := by
  refine ⟨h.1.add k.1, by simp [h.2.1,k.2.1], ?_, ?_⟩
  · exact (Lp.coeFn_add p.ofLp.1 q.ofLp.1).trans (h.2.2.1.add k.2.2.1)
  · change p.ofLp.2 + q.ofLp.2 = _
    rw [h.2.2.2,k.2.2.2,Pi.add_apply,map_add]

private lemma smulRep {p : P} {φ : ℝ → V} (c : 𝕜)
    (h : Represents i T p φ) : Represents i T (c • p) (c • φ) := by
  refine ⟨?_, by simp [h.2.1], ?_, ?_⟩
  · exact ((c • ContinuousLinearMap.id 𝕜 V).restrictScalars ℝ).contDiff.comp_contDiffOn h.1
  · exact (Lp.coeFn_smul c p.ofLp.1).trans (h.2.2.1.const_smul c)
  · change c • p.ofLp.2 = _
    rw [h.2.2.2,Pi.smul_apply,map_smul]

private def tests : Submodule 𝕜 (P) where
  carrier := {p | ∃ φ, Represents i T p φ}
  zero_mem' := ⟨fun _ => 0, contDiffOn_const, rfl, Lp.coeFn_zero _ _ _, (map_zero _).symm⟩
  add_mem' := by
    rintro p q ⟨φ,h⟩ ⟨ψ,k⟩
    exact ⟨_,addRep i T h k⟩
  smul_mem' := by
    rintro c p ⟨φ,h⟩
    exact ⟨_,smulRep i T c h⟩
local notation "W" => tests i T

omit [IsScalarTower ℝ 𝕜 V] in
private lemma agree {p q : P} {φ ψ : ℝ → V}
    (h : Represents i T p φ) (k : Represents i T q ψ)
    (e : p.ofLp.1 = q.ofLp.1) : EqOn φ ψ I := by
  apply Measure.eqOn_Icc_of_ae_eq volume T.property.ne _ h.1.continuousOn k.1.continuousOn
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact h.2.2.1.symm.trans (e.symm ▸ k.2.2.1 : p.ofLp.1 =ᵐ[μ] ψ)

private def incl : (W) →L[𝕜] (X) :=
  (WithLp.fstL 2 𝕜 (X) H).comp (W).subtypeL

private lemma inject : Function.Injective (incl i T) := by
  intro x y e
  obtain ⟨φ,h⟩ := x.property
  obtain ⟨ψ,k⟩ := y.property
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  exact Prod.ext e (h.2.2.2.trans ((congrArg i.val (agree i T h k e
    (left_mem_Icc.mpr T.property.le))).trans k.2.2.2.symm))

private lemma derivative :
    ∃ D : (W) →ₗ[𝕜] (X), ∀ (w : W) φ, Represents i T w.val φ →
      D w =ᵐ[μ] derivWithin φ I := by
  have ex (w : W) : ∃ x : X, ∀ φ, Represents i T w.val φ →
      x =ᵐ[μ] derivWithin φ I := by
    obtain ⟨ψ,h⟩ := w.property
    have m := mem T (h.1.continuousOn_derivWithin (uniqueDiffOn_Icc T.property) (by simp))
    refine ⟨m.toLp _,fun φ k => m.coeFn_toLp.trans ?_⟩
    have e := agree i T h k rfl
    unfold Time.timeMeasure Time.timeInterval
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact derivWithin_congr e (e (Ioo_subset_Icc_self ht))
  choose D hD using ex
  refine ⟨{ toFun := D, map_add' := ?_, map_smul' := ?_ },hD⟩
  · intro x y
    obtain ⟨φ,h⟩ := x.property
    obtain ⟨ψ,k⟩ := y.property
    apply Lp.ext
    refine (hD (x+y) _ (addRep i T h k)).trans (EventuallyEq.trans ?_
      ((Lp.coeFn_add _ _).trans ((hD x _ h).add (hD y _ k))).symm)
    unfold Time.timeMeasure Time.timeInterval
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' := Ioo_subset_Icc_self ht
    exact derivWithin_add (h.1.differentiableOn (by simp) t ht') (k.1.differentiableOn (by simp) t ht')
  · intro c x
    obtain ⟨φ,h⟩ := x.property
    change D (c • x) = c • D x
    apply Lp.ext
    refine (hD (c • x) _ (smulRep i T c h)).trans (EventuallyEq.trans ?_
      ((Lp.coeFn_smul c _).trans ((hD x _ h).const_smul c)).symm)
    unfold Time.timeMeasure Time.timeInterval
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact derivWithin_const_smul c (h.1.differentiableOn (by simp) t (Ioo_subset_Icc_self ht))

local notation "Y" => Lp (Antidual 𝕜 V) 2 μ
open private normPair normAbs from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.EnergyTrace
omit [CompleteSpace V] in
private lemma intPair (d : Y) (x : X) : Integrable (fun t => d t (x t)) μ := by
  let B := evalB 𝕜 V
  exact (memLp_one_iff_integrable.mp (Lp.memLp (B.holderL μ 2 2 1 d x))).congr
    (B.coeFn_holder (r := 1) d x)

private def pairing : (Y) →L[𝕜] (X) →L⋆[𝕜] 𝕜 := by
  let L : (Y) →ₗ[𝕜] (X) →ₗ⋆[𝕜] 𝕜 :=
    LinearMap.mk₂'ₛₗ (RingHom.id 𝕜) (starRingEnd 𝕜)
      (fun (d : Y) (x : X) => ∫ t, d t (x t) ∂μ)
      (by
        intro d b x
        rw [← integral_add (intPair T d x) (intPair T b x)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add d b] with t ht
        rw [ht]; rfl)
      (by
        intro c d x
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c d] with t ht
        rw [ht]; rfl)
      (by
        intro d x y
        rw [← integral_add (intPair T d x) (intPair T d y)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add x y] with t ht
        rw [ht,Pi.add_apply,map_add])
      (by
        intro c d x
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c x] with t ht
        rw [ht,Pi.smul_apply,map_smulₛₗ])
  refine L.mkContinuous₂ 1 ?_
  intro d x
  change ‖∫ t, d t (x t) ∂μ‖ ≤ _
  rw [one_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply le_trans (b := ∫ t, ‖d t‖ * ‖x t‖ ∂μ)
  · exact integral_mono (intPair T d x).norm
      ((Lp.memLp d).norm.integrable_mul (Lp.memLp x).norm) (fun t => (d t).le_opNorm _)
  · rw [normPair T d x EventuallyEq.rfl EventuallyEq.rfl]
    simpa only [normAbs] using real_inner_le_norm ((Lp.memLp d).norm.toLp _)
      ((Lp.memLp x).norm.toLp _)

private lemma boundary (x y : X) {φ : ℝ → V} (h : ContDiffOn ℝ 1 φ I)
    (hz : φ T.val = 0) (hx : x =ᵐ[μ] φ) (hy : y =ᵐ[μ] derivWithin φ I) :
    RCLike.re (pairing T ((J i).compLp x) y) = -(‖i.val (φ 0)‖ ^ 2) / 2 := by
  let d := (J i).compLp y
  have hd : d =ᵐ[μ] J i ∘ derivWithin φ I :=
    ((J i).coeFn_compLp' y).trans (hy.fun_comp (J i))
  let p : energySpace i T := ⟨WithLp.toLp 2 (x,d), testGraph i T h x d hx hd⟩
  have hr : IsRepresentative i T p.val.ofLp.1 (i.val ∘ φ) :=
    ⟨i.val.continuous.comp_continuousOn h.continuousOn,hx.symm.fun_comp i.val⟩
  have e := formula i T p p _ _ hr hr (s := 0) (t := T.val) le_rfl T.property.le le_rfl
  rw [Function.comp_apply, hz, map_zero, inner_zero_left, zero_sub, Function.comp_apply,
    intervalIntegral.integral_of_le T.property.le, ← restrict_Ioo_eq_restrict_Ioc] at e
  let z := (J i).compLp x
  have ec : (fun t => d t (x t)) =ᵐ[μ] fun t => conj (z t (y t)) := by
    filter_upwards [(J i).coeFn_compLp y,(J i).coeFn_compLp x] with t a b
    unfold d z
    rw [a,b]
    exact (inner_conj_symm _ _).symm
  have et : -inner 𝕜 (i.val (φ 0)) (i.val (φ 0)) =
      ∫ t, conj (z t (y t)) + z t (y t) ∂μ := by
    refine e.trans (integral_congr_ae ?_)
    filter_upwards [ec] with t ht
    change d t (x t) + conj (d t (x t)) = _
    rw [ht,starRingEnd_self_apply]
  rw [integral_add ((intPair T d x).congr ec) (intPair T z y), integral_conj] at et
  have er := congrArg RCLike.re et
  rw [map_neg,inner_self_eq_norm_sq,map_add,RCLike.conj_re] at er
  change RCLike.re (∫ t, z t (y t) ∂μ) = _
  linarith

variable {A : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜} {M α : ℝ}

private lemma lower (hc : ShiftedCoercive i T A 0 α) (x : X) (d : Y)
    (hd : ∀ᵐ t ∂μ, ∀ v, d t v = A t (x t) v) :
    α * ‖x‖ ^ 2 ≤ RCLike.re (pairing T d x) := by
  change _ ≤ RCLike.re (∫ t, d t (x t) ∂μ)
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) x, L2.inner_def,
    ← integral_re (L2.integrable_inner x x), ← integral_re (intPair T d x),
    ← integral_const_mul]
  apply integral_mono_ae ((L2.integrable_inner (𝕜 := 𝕜) x x).re.const_mul α) (intPair T d x).re
  filter_upwards [hc.2,hd] with t ht he
  rw [inner_self_eq_norm_sq, he]
  simpa only [zero_mul,add_zero] using ht (x t)

private theorem construct [TopologicalSpace.SeparableSpace V]
    (ha : MeasurableFamily T A M) (hc : ShiftedCoercive i T A 0 α)
    (f : Y) (g : H) :
    Construction i T A α f g ∧ ∃ u, C02_06.fullTests i T A f g u := by
  have ha' : MeasurableFamily T A |M| := by
    refine ⟨ha.1, ?_⟩
    filter_upwards [ha.2] with t ht x y
    exact (ht x y).trans (by gcongr; exact le_abs_self _)
  obtain ⟨B,_,hB⟩ := FormAction.boundedAction (abs_nonneg _) ha'
  have hb (x : X) : ∀ᵐ t ∂μ, ∀ v, B x t v = A t (x t) v := by
    filter_upwards [hB x, Triple.action_ae ha'] with t h k v
    rw [h,k]
  obtain ⟨D,hD⟩ := derivative i T
  let e := incl i T
  let R : (Y) →L[𝕜] (X) →L⋆[𝕜] 𝕜 := pairing T
  let C := (J i).compLpL 2 μ
  let E : (W) →ₗ⋆[𝕜] ((X) →L[𝕜] 𝕜) :=
    (R.comp B).flip.toLinearMap.comp e.toLinearMap -
      (R.comp C).flip.toLinearMap.comp D
  let l : Antidual 𝕜 (W) := (R f).comp e +
    ((innerSL 𝕜 (E := H)).flip g).comp ((WithLp.sndL 2 𝕜 (X) H).comp (W).subtypeL)
  have values (w : W) (φ : ℝ → V) (h : Represents i T w.val φ) :
      (∀ u, E w u = ∫ t, -(J i (u t) (derivWithin φ I t)) + A t (u t) (φ t) ∂μ) ∧
      l w = (∫ t, f t (φ t) ∂μ) + j i g (φ 0) := by
    have hw : e w =ᵐ[μ] φ := h.2.2.1
    constructor
    · intro u
      change (∫ t, B u t (e w t) ∂μ) - (∫ t, (J i).compLp u t (D w t) ∂μ) = _
      rw [← integral_sub (intPair T _ _) (intPair T _ _)]
      apply integral_congr_ae
      filter_upwards [hb u,hw,(J i).coeFn_compLp u,hD w φ h] with t a b c d
      rw [a,b,c,d,sub_eq_add_neg,add_comm]
    · change (∫ t, f t (e w t) ∂μ) + inner 𝕜 w.val.ofLp.2 g = _
      rw [h.2.2.2]
      refine congrArg (· + j i g (φ 0)) (integral_congr_ae ?_)
      filter_upwards [hw] with t ht
      rw [ht]
  have ns (w : W) : ‖w‖ ^ 2 = ‖e w‖ ^ 2 + ‖w.val.ofLp.2‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 w.val
  have ne (w : W) : ‖e w‖ ≤ ‖w‖ := WithLp.norm_fst_le _ w.val
  have diag (w : W) :
      α * ‖e w‖ ^ 2 + ‖w.val.ofLp.2‖ ^ 2 / 2 ≤ RCLike.re (E w (e w)) ∧
      min α (1/2) * ‖w‖ ^ 2 ≤ ‖E w (e w)‖ := by
    have b : α * ‖e w‖ ^ 2 + ‖w.val.ofLp.2‖ ^ 2 / 2 ≤ RCLike.re (E w (e w)) := by
      obtain ⟨φ,h⟩ := w.property
      change _ ≤ RCLike.re (R (B (e w)) (e w) - R ((J i).compLp (e w)) (D w))
      rw [map_sub,h.2.2.2]
      have bd := boundary i T (e w) (D w) h.1 h.2.1 h.2.2.1 (hD w φ h)
      unfold R
      rw [bd]
      linarith [lower i T hc (e w) _ (hb (e w))]
    refine ⟨b, le_trans ?_ (b.trans (RCLike.re_le_norm _))⟩
    rw [ns,mul_add]
    apply add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    rw [one_div,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  obtain ⟨u,hu,_⟩ := (C07_10.lions e.toLinearMap (inject i T) 1 (min α (1/2))
    one_pos (lt_min hc.1 (by norm_num)) (fun w => by simpa using ne w)
    E (fun w => (diag w).2) l).1
  refine ⟨⟨W,e.toLinearMap,E,l,fun _ => Iff.rfl,inject i T,
    fun w => ⟨rfl,ne w,ns w⟩,values,diag,u,hu⟩,u,?_⟩
  intro φ h hz
  have m := mem T h.continuousOn
  let p : P := WithLp.toLp 2 (m.toLp _,i.val (φ 0))
  have hp : Represents i T p φ := ⟨h,hz,m.coeFn_toLp,rfl⟩
  let w : W := ⟨p,φ,hp⟩
  exact ((values w φ hp).1 u).symm.trans ((hu w).trans (values w φ hp).2)

theorem existence : statement.{a,b,c} := by
  intro 𝕜 V H _ _ _ _ _ _ _ _ i T A M α ha hc f g
  let := NormedSpace.restrictScalars ℝ 𝕜 V
  let : IsScalarTower ℝ 𝕜 V := IsScalarTower.restrictScalars ℝ 𝕜 V
  obtain ⟨h,u,hu⟩ := construct i T ha hc f g
  exact ⟨h,u,(C02_06.recovery i T A M ha f g u).1.mp hu⟩

end FourVolumes.EQ01.CoerciveTime
