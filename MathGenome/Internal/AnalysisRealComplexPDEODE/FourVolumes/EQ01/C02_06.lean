import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C02_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.FormAction
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C06_03
import Mathlib.Analysis.Calculus.BumpFunction.Basic

noncomputable section
namespace FourVolumes.EQ01.C02_06
open MeasureTheory Triple.Spec Forms.Spec Set Filter
open scoped ContDiff Topology ComplexConjugate
open private evalB from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C06_03
variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  (i : HilbertTriple 𝕜 V H) (T : {t : ℝ // 0 < t})
local notation "μ" => Time.timeMeasure T
local notation "I" => Icc (0 : ℝ) T.val
variable [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
  {A : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜} {M : ℝ}
  {f d : Lp (Antidual 𝕜 V) 2 (Time.timeMeasure T)} {g : H}
  {u : Lp V 2 (Time.timeMeasure T)} {φ ψ : ℝ → V}

private lemma mem {E : Type*} [NormedAddCommGroup E] {x : ℝ → E}
    (h : ContinuousOn x I) : MemLp x 2 μ := by
  have e : μ = volume.restrict I := restrict_Ioo_eq_restrict_Icc
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image h.norm
  rw [e]
  apply MemLp.of_bound (h.aestronglyMeasurable measurableSet_Icc) C
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hC (mem_image_of_mem _ ht)

omit [CompleteSpace V] in
private lemma pairInt {x : ℝ → Antidual 𝕜 V} (hx : MemLp x 2 μ)
    (h : ContinuousOn φ I) : Integrable (fun t => x t (φ t)) μ := by
  let B := evalB 𝕜 V
  have hy := mem T h
  apply (memLp_one_iff_integrable.mp (Lp.memLp
    (B.holderL μ 2 2 1 (hx.toLp _) (hy.toLp _)))).congr
  filter_upwards [B.coeFn_holder (r := 1) (hx.toLp _) (hy.toLp _),
    hx.coeFn_toLp, hy.coeFn_toLp] with t ht a b
  exact ht.trans (congrArg₂ (fun z w => B z w) a b)

private lemma reduceTest (ha : MeasurableFamily T A M)
    (hd : ∀ᵐ t ∂μ, d t + action A M t (u t) = f t)
    (h : ContinuousOn φ I) (k : ContinuousOn ψ I) :
    identityAt i T A f g u φ ψ ↔
      (∫ t, d t (φ t) + J i (u t) (ψ t) ∂μ) = -j i g (φ 0) := by
  have h₁ := pairInt T (Lp.memLp f) h
  have h₂ := pairInt T (Lp.memLp d) h
  have h₃ : Integrable (fun t => J i (u t) (ψ t)) μ :=
    pairInt T ((J i).comp_memLp u) k
  have e : (fun t => -(J i (u t) (ψ t)) + A t (u t) (φ t)) =ᵐ[μ]
      fun t => f t (φ t) - (d t (φ t) + J i (u t) (ψ t)) := by
    filter_upwards [hd, Triple.action_ae ha] with t ht he
    rw [← ht, add_apply, he]
    abel
  have hsum : Integrable (fun t => d t (φ t) + J i (u t) (ψ t)) μ := h₂.add h₃
  unfold identityAt
  rw [integral_congr_ae e, integral_sub h₁ hsum, sub_eq_add_neg,
    add_right_inj, neg_eq_iff_eq_neg]

omit [IsScalarTower ℝ 𝕜 V] in
private lemma scalarOfFull (hf : fullTests i T A f g u) : scalarTests i T A f g u := by
  intro η hη hz v
  have he : derivWithin (fun t => η t • v) I =ᵐ[μ] (fun t => deriv η t • v) := by
    unfold Time.timeMeasure Time.timeInterval
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (((hη.differentiable (by simp) t).hasDerivAt.smul_const v).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc T.property t (Ioo_subset_Icc_self ht))
  have hh := hf (fun t => η t • v)
    (((hη.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).smul contDiff_const).contDiffOn)
    (by rw [show η T.val = 0 from hz.eq_of_nhds, zero_smul])
  refine Eq.trans (integral_congr_ae ?_) hh
  filter_upwards [he] with t ht
  rw [ht]

private lemma derive (ha : MeasurableFamily T A M)
    (hd : ∀ᵐ t ∂μ, d t + action A M t (u t) = f t)
    (hs : scalarTests i T A f g u) : HasEnergyDeriv i T u d := by
  apply (C06_02.fixedTests i T u d (Lp.memLp u) (Lp.memLp d)).mpr
  intro v η hη
  have hz : η =ᶠ[𝓝 T.val] 0 := notMem_tsupport_iff_eventuallyEq.mp
    (fun h => lt_irrefl _ (hη.2.2 h).2)
  have h0 : η 0 = 0 := by
    by_contra h
    exact lt_irrefl _ (hη.2.2 (subset_tsupport η h)).1
  have c : ContinuousOn (fun t => η t • v) I := (hη.1.continuous.smul continuous_const).continuousOn
  have k : ContinuousOn (fun t => deriv η t • v) I :=
    ((hη.1.continuous_deriv (by simp)).smul continuous_const).continuousOn
  have e := (reduceTest i T ha hd c k).mp (hs η hη.1 hz v)
  have hi : Integrable (fun t => J i (u t) (deriv η t • v)) μ :=
    pairInt T ((J i).comp_memLp u) k
  rw [integral_add (pairInt T (Lp.memLp d) c) hi, h0, zero_smul, map_zero, neg_zero] at e
  have sm (z : Antidual 𝕜 V) (r : ℝ) : z (r • v) = r • z v :=
    map_smul (evalB 𝕜 V z) r v
  simp only [sm] at e
  exact (eq_neg_of_add_eq_zero_left e).symm

private lemma testGraph (h : ContDiffOn ℝ 1 φ I)
    (x : Lp V 2 μ) (y : Lp (Antidual 𝕜 V) 2 μ)
    (hx : x =ᵐ[μ] φ) (hy : y =ᵐ[μ] J i ∘ derivWithin φ I) :
    HasEnergyDeriv i T x y := by
  have ⟨df,cf⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc T.property)).mp h
  have cg := (J i).continuous.comp_continuousOn cf
  have ex : (fun t => J i (x t)) =ᵐ[μ] J i ∘ φ := hx.fun_comp (J i)
  refine ⟨IntegrableOn.locallyIntegrableOn (((J i).comp_memLp x).integrable (by norm_num)),
    IntegrableOn.locallyIntegrableOn ((Lp.memLp y).integrable (by norm_num)), ?_⟩
  intro η hη
  have h0 : η 0 = 0 := by
    by_contra hn
    exact lt_irrefl _ (hη.2.2 (subset_tsupport η hn)).1
  have ht : η T.val = 0 := by
    by_contra hn
    exact lt_irrefl _ (hη.2.2 (subset_tsupport η hn)).2
  have e := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
    (a := 0) (b := T.val) (u := η) (u' := deriv η) (v := J i ∘ φ)
    (v' := J i ∘ derivWithin φ I)
    (fun t _ => (hη.1.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt)
    (by
      rw [uIcc_of_le T.property.le]
      exact fun t ht => ((J i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (df t ht).hasDerivWithinAt)
    ((hη.1.continuous_deriv (by simp)).intervalIntegrable _ _)
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le T.property.le]))
  erw [intervalIntegral.integral_of_le T.property.le, intervalIntegral.integral_of_le T.property.le,
    ht, h0, zero_smul ℝ (J i (φ T.val)), zero_smul ℝ (J i (φ 0)), sub_zero, zero_sub] at e
  rw [integral_congr_ae ((EventuallyEq.rfl (f := deriv η)).smul ex),
      integral_congr_ae ((EventuallyEq.rfl (f := η)).smul hy)]
  unfold Time.timeMeasure Time.timeInterval
  rw [restrict_Ioo_eq_restrict_Ioc]
  exact e.symm

open private formula rate from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C06_03

private lemma fullOfSolution (ha : MeasurableFamily T A M)
    (hs : solution i T A f g u M) : fullTests i T A f g u := by
  obtain ⟨d,hp,hd,r,hr,r0⟩ := hs
  intro φ h ht
  have k := h.continuousOn_derivWithin (uniqueDiffOn_Icc T.property) (by simp)
  change ∀ᵐ t ∂μ, d t + action A M t (u t) = f t at hd
  apply (reduceTest i T ha hd h.continuousOn k).mpr
  have mx := mem T h.continuousOn
  have my := mem T ((J i).continuous.comp_continuousOn k)
  let p : energySpace i T := ⟨WithLp.toLp 2 (u,d),hp⟩
  let q : energySpace i T := ⟨WithLp.toLp 2 (mx.toLp _,my.toLp _),
    testGraph i T h _ _ mx.coeFn_toLp my.coeFn_toLp⟩
  have hv : IsRepresentative i T q.val.ofLp.1 (i.val ∘ φ) :=
    ⟨i.val.continuous.comp_continuousOn h.continuousOn, mx.coeFn_toLp.symm.fun_comp i.val⟩
  have e := formula i T p q r _ hr hv (s := 0) (t := T.val) le_rfl T.property.le le_rfl
  rw [Function.comp_apply, ht, map_zero, inner_zero_left, zero_sub, r0,
    intervalIntegral.integral_of_le T.property.le, ← restrict_Ioo_eq_restrict_Ioc] at e
  refine Eq.trans (integral_congr_ae ?_) e.symm
  filter_upwards [mx.coeFn_toLp,my.coeFn_toLp] with t hx hy
  change _ = d t (mx.toLp _ t) + conj (my.toLp _ t (u t))
  rw [hx,hy]
  exact congrArg₂ (· + ·) rfl (inner_conj_symm _ _).symm

private lemma initialUnique {b : H} (hg : scalarTests i T A f g u)
    (hb : scalarTests i T A f b u) : g = b := by
  have hT := T.property
  let η : ContDiffBump (0 : ℝ) := ⟨T.val / 4,T.val / 2,by linarith,by linarith⟩
  have hz : ⇑η =ᶠ[𝓝 T.val] 0 := by
    apply notMem_tsupport_iff_eventuallyEq.mp
    rw [η.tsupport_eq, Real.closedBall_eq_Icc]
    change T.val ∉ Icc (0 - T.val / 2) (0 + T.val / 2)
    intro h
    linarith [h.2]
  have h0 := η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le)
  apply ext_inner_left 𝕜
  intro w
  apply i.property.2.induction_on (p := fun z => inner 𝕜 z g = inner 𝕜 z b) w
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
  intro v
  have e := (hg η η.contDiff hz v).symm.trans (hb η η.contDiff hz v)
  simp only [add_right_inj, h0, one_smul] at e
  exact e

private lemma solutionOfScalar [TopologicalSpace.SeparableSpace V]
    (ha : MeasurableFamily T A M) (hs : scalarTests i T A f g u) :
    solution i T A f g u M := by
  have ha' : MeasurableFamily T A |M| := by
    refine ⟨ha.1, ?_⟩
    filter_upwards [ha.2] with t ht x y
    exact (ht x y).trans (by gcongr; exact le_abs_self _)
  obtain ⟨B,_,hB⟩ := FormAction.boundedAction (abs_nonneg _) ha'
  let d := f - B u
  have hd : ∀ᵐ t ∂μ, d t + action A M t (u t) = f t := by
    filter_upwards [Lp.coeFn_sub f (B u), hB u, Triple.action_ae ha, Triple.action_ae ha']
      with t e h hm hm'
    have he : action A M t (u t) = action A |M| t (u t) :=
      ContinuousLinearMap.ext fun v => (hm _ v).trans (hm' _ v).symm
    unfold d
    rw [e, Pi.sub_apply, h, he, sub_add_cancel]
  have hder := derive i T ha hd hs
  let p : energySpace i T := ⟨WithLp.toLp 2 (u,d), hder⟩
  obtain ⟨R,hR,_⟩ := EnergyTrace.energyTrace i T
  have hr : IsRepresentative i T u (R p) := (hR p).1
  have sol : solution i T A f (R p 0) u M := ⟨d,hder,hd,R p,hr,rfl⟩
  exact ⟨d,hder,hd,R p,hr,initialUnique i T (scalarOfFull i T (fullOfSolution i T ha sol)) hs⟩

universe a b c
theorem recovery : statement.{a,b,c} := by
  intro 𝕜 V H _ _ _ _ _ _ _ _ i T A M ha f g u
  let := NormedSpace.restrictScalars ℝ 𝕜 V
  let : IsScalarTower ℝ 𝕜 V := IsScalarTower.restrictScalars ℝ 𝕜 V
  exact ⟨⟨fun h => solutionOfScalar i T ha (scalarOfFull i T h), fullOfSolution i T ha⟩,
    ⟨solutionOfScalar i T ha, fun h => scalarOfFull i T (fullOfSolution i T ha h)⟩⟩

end FourVolumes.EQ01.C02_06
