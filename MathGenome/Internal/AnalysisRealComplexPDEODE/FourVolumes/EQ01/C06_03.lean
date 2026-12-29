import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C06_03
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.EnergyTrace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace FourVolumes.EQ01.C06_03
open MeasureTheory Triple.Spec Forms.Spec Set Filter
open scoped Topology ContDiff ComplexConjugate
open private mem lpConv from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.EnergyTrace
open private ac_of_increments from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Primitive
variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  (i : HilbertTriple 𝕜 V H) (T : {t : ℝ // 0 < t})
local notation "μ" => Time.timeMeasure T
local notation "I" => Icc (0 : ℝ) T.val
local notation "W" => energySpace i T
variable [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]

private def smoothSet : Set (W) :=
  {p | ∃ u : ℝ → V, ContDiff ℝ ∞ u ∧ p.val.ofLp.1 =ᵐ[μ] u ∧
    p.val.ofLp.2 =ᵐ[μ] J i ∘ deriv u}

private lemma smoothMem {u : ℝ → V} (hu : ContDiff ℝ ∞ u)
    (x : Lp V 2 μ) (d : Lp (Antidual 𝕜 V) 2 μ)
    (hx : x =ᵐ[μ] u) (hd : d =ᵐ[μ] J i ∘ deriv u) :
    HasEnergyDeriv i T x d := by
  let f := J i ∘ u
  let g := J i ∘ deriv u
  have cf : Continuous f := (J i).continuous.comp hu.continuous
  have cg : Continuous g := (J i).continuous.comp (hu.continuous_deriv (by simp))
  have hf : (fun t => J i (x t)) =ᵐ[μ] f := hx.fun_comp (J i)
  refine ⟨IntegrableOn.locallyIntegrableOn ((cf.integrableOn_Icc
    (a := 0) (b := T.val)).mono_set Ioo_subset_Icc_self |>.congr hf.symm),
    IntegrableOn.locallyIntegrableOn ((cg.integrableOn_Icc
    (a := 0) (b := T.val)).mono_set Ioo_subset_Icc_self |>.congr hd.symm), ?_⟩
  intro η hη
  have h0 : η 0 = 0 := by
    by_contra h
    exact lt_irrefl _ (hη.2.2 (subset_tsupport η h)).1
  have ht : η T.val = 0 := by
    by_contra h
    exact lt_irrefl _ (hη.2.2 (subset_tsupport η h)).2
  have e := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (a := 0) (b := T.val) (u' := deriv η) (v' := g)
    hη.1.continuous.continuousOn cf.continuousOn
    (fun t _ => (hη.1.differentiable (by simp) t).hasDerivAt)
    (fun t _ => ((J i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (hu.differentiable (by simp) t).hasDerivAt)
    ((hη.1.continuous_deriv (by simp)).intervalIntegrable _ _) (cg.intervalIntegrable _ _)
  erw [intervalIntegral.integral_of_le T.property.le, intervalIntegral.integral_of_le T.property.le,
    ht, h0, zero_smul ℝ (f T.val), zero_smul ℝ (f 0), sub_zero, zero_sub] at e
  rw [integral_congr_ae ((EventuallyEq.rfl (f := deriv η)).smul hf),
      integral_congr_ae ((EventuallyEq.rfl (f := η)).smul hd)]
  unfold Time.timeMeasure Time.timeInterval
  rw [restrict_Ioo_eq_restrict_Ioc]
  exact e.symm

private lemma density : Dense (smoothSet i T) := by
  intro p
  let a := p.val.ofLp.1
  let b := p.val.ofLp.2
  obtain ⟨u,hu,hx,hd⟩ := timeSmoothing T ((J i).restrictScalars ℝ) a b
    (Lp.memLp a) (Lp.memLp b) p.property
  have mx n := mem T (hu n).continuous
  have md n := mem T ((J i).continuous.comp ((hu n).continuous_deriv (by simp)))
  let x := fun n => (mx n).toLp _
  let d := fun n => (md n).toLp _
  let q : ℕ → W := fun n => ⟨WithLp.toLp 2 (x n,d n),
    smoothMem i T (hu n) _ _ (mx n).coeFn_toLp (md n).coeFn_toLp⟩
  have tx : Tendsto x atTop (𝓝 a) := lpConv T mx a hx
  have td : Tendsto d atTop (𝓝 b) := lpConv T md b hd
  have tq : Tendsto q atTop (𝓝 p) := tendsto_subtype_rng.mpr
    (((WithLp.prod_continuous_toLp 2 _ _).tendsto (a,b)).comp (tx.prodMk_nhds td))
  exact mem_closure_of_tendsto tq (Eventually.of_forall fun n =>
    ⟨u n,hu n,(mx n).coeFn_toLp,(md n).coeFn_toLp⟩)

private def evalB (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] : Antidual 𝕜 V →L[ℝ] V →L[ℝ] 𝕜 :=
  (LinearMap.mk₂ ℝ (fun (d : Antidual 𝕜 V) (v : V) => d v)
    (by intros; rfl) (by intros; rfl) (fun d x y => map_add d x y)
    (by intro c d x; rw [← IsScalarTower.algebraMap_smul 𝕜 c x, map_smulₛₗ]; simp [RCLike.real_smul_eq_coe_mul])
    ).mkContinuous₂ 1 (by intro d x; rw [one_mul]; exact d.le_opNorm x)

private def rate (p q : W) (r : ℝ) : 𝕜 :=
  p.val.ofLp.2 r (q.val.ofLp.1 r) + conj (q.val.ofLp.2 r (p.val.ofLp.1 r))

private lemma rateLp :
    ∃ F : (W) × (W) → Lp 𝕜 1 μ, Continuous F ∧
      ∀ p q, F (p,q) =ᵐ[μ] rate i T p q := by
  let B := evalB 𝕜 V
  let A := fun z : (W) × (W) => B.holderL μ 2 2 1 z.1.val.ofLp.2 z.2.val.ofLp.1
  let C : 𝕜 →L[ℝ] 𝕜 := RCLike.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap
  have cv : Continuous (fun p : W => p.val.ofLp) :=
    (WithLp.prod_continuous_ofLp 2 _ _).comp continuous_subtype_val
  have ca : Continuous A := ((B.holderL μ 2 2 1).continuous.comp
    (cv.snd.comp continuous_fst)).clm_apply (cv.fst.comp continuous_snd)
  refine ⟨fun z => A z + C.compLp (A z.swap),
    ca.add ((C.compLpL 1 μ).continuous.comp (ca.comp continuous_swap)), ?_⟩
  intro p q
  filter_upwards [Lp.coeFn_add (A (p,q)) (C.compLp (A (q,p))),
    C.coeFn_compLp (A (q,p)), B.coeFn_holder (r := 1) p.val.ofLp.2 q.val.ofLp.1,
    B.coeFn_holder (r := 1) q.val.ofLp.2 p.val.ofLp.1] with r h a b c
  refine h.trans ?_
  change A (p,q) r + C.compLp (A (q,p)) r = _
  rw [a]
  exact congrArg₂ (· + ·) b (congrArg C c)

private lemma rateInt (p q : W) : IntervalIntegrable (rate i T p q) volume 0 T.val := by
  obtain ⟨F,_,h⟩ := rateLp i T
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le T.property.le).mpr
    ((memLp_one_iff_integrable.mp (Lp.memLp (F (p,q)))).congr (h p q))

variable {s t : ℝ}
omit [RCLike 𝕜] in
private lemma restrictTime (hs : 0 ≤ s) (ht : t ≤ T.val) :
    (μ).restrict (Ioc s t) = volume.restrict (Ioc s t) := by
  unfold Time.timeMeasure Time.timeInterval
  rw [restrict_Ioo_eq_restrict_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc hs ht)]

private lemma rateCont (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T.val) :
    Continuous (fun z : (W) × (W) => ∫ r in s..t, rate i T z.1 z.2 r) := by
  obtain ⟨F,c,h⟩ := rateLp i T
  apply ((continuous_setIntegral (Ioc s t)).comp c).congr
  intro z
  rw [Function.comp_apply, intervalIntegral.integral_of_le hst, ← restrictTime T hs ht]
  exact integral_congr_ae (ae_restrict_of_ae (h z.1 z.2))

private lemma smoothFormula {p q : W} (hp : p ∈ smoothSet i T) (hq : q ∈ smoothSet i T)
    (u v : ℝ → H) (hu : IsRepresentative i T p.val.ofLp.1 u)
    (hv : IsRepresentative i T q.val.ofLp.1 v)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T.val) :
    inner 𝕜 (v t) (u t) - inner 𝕜 (v s) (u s) = ∫ r in s..t, rate i T p q r := by
  let := InnerProductSpace.rclikeToReal 𝕜 H
  obtain ⟨a,ha,xa,da⟩ := hp
  obtain ⟨b,hb,xb,db⟩ := hq
  have fix {x : ℝ → V} {w : ℝ → H} {f : ℝ → V}
      (h : IsRepresentative i T x w) (c : Continuous f) (e : x =ᵐ[μ] f) :
      EqOn w (i.val ∘ f) I := by
    apply Measure.eqOn_Icc_of_ae_eq volume T.property.ne _ h.1
      (i.val.continuous.comp c).continuousOn
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact EventuallyEq.trans h.2 (e.fun_comp i.val)
  have st : s ∈ I := ⟨hs,hst.trans ht⟩
  have tt : t ∈ I := ⟨hs.trans hst,ht⟩
  have ea := fix hu ha.continuous xa
  have eb := fix hv hb.continuous xb
  rw [ea tt, eb tt, ea st, eb st]
  let D := fun r => inner 𝕜 (i.val (b r)) (i.val (deriv a r)) +
    inner 𝕜 (i.val (deriv b r)) (i.val (a r))
  have cD : Continuous D :=
    ((i.val.continuous.comp hb.continuous).inner
      (i.val.continuous.comp (ha.continuous_deriv (by simp)))).add
    ((i.val.continuous.comp (hb.continuous_deriv (by simp))).inner
      (i.val.continuous.comp ha.continuous))
  have hd (r : ℝ) : HasDerivAt (fun y => inner 𝕜 (i.val (b y)) (i.val (a y))) (D r) r :=
    HasDerivAt.inner 𝕜
      ((i.val.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r
        (hb.differentiable (by simp) r).hasDerivAt)
      ((i.val.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r
        (ha.differentiable (by simp) r).hasDerivAt)
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (cD.intervalIntegrable s t)).symm.trans ?_
  rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst,
    ← restrictTime T hs ht]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [xa,xb,da,db] with r e₁ e₂ e₃ e₄
  unfold rate
  rw [e₁,e₂,e₃,e₄]
  exact congrArg₂ (· + ·) rfl (inner_conj_symm _ _).symm

private lemma formula (p q : W) (u v : ℝ → H)
    (hu : IsRepresentative i T p.val.ofLp.1 u) (hv : IsRepresentative i T q.val.ofLp.1 v)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T.val) :
    inner 𝕜 (v t) (u t) - inner 𝕜 (v s) (u s) = ∫ r in s..t, rate i T p q r := by
  obtain ⟨R,hR,cR⟩ := EnergyTrace.energyTrace i T
  have c (x) (hx : x ∈ I) : Continuous (fun p => R p x) := by
    apply Metric.continuous_iff.mpr
    intro p ε he
    obtain ⟨δ,hδ,h⟩ := cR p ε he
    exact ⟨δ,hδ,fun q hq => h q hq x hx⟩
  have st : s ∈ I := ⟨hs,hst.trans ht⟩
  have tt : t ∈ I := ⟨hs.trans hst,ht⟩
  rw [(hR p).2.1 u hu tt, (hR p).2.1 u hu st, (hR q).2.1 v hv tt, (hR q).2.1 v hv st]
  let L := fun z : (W) × (W) => inner 𝕜 (R z.2 t) (R z.1 t) - inner 𝕜 (R z.2 s) (R z.1 s)
  have cl : Continuous L :=
    (((c t tt).comp continuous_snd).inner ((c t tt).comp continuous_fst)).sub
      (((c s st).comp continuous_snd).inner ((c s st).comp continuous_fst))
  refine (isClosed_eq cl (rateCont i T hs hst ht)).closure_subset
    (closure_mono ?_ (((density i T).prod (density i T)) (p,q)))
  intro z hz
  exact smoothFormula i T hz.1 hz.2 _ _ (hR z.1).1 (hR z.2).1 hs hst ht

private lemma normDerivative (p : W) (u : ℝ → H) (hu : IsRepresentative i T p.val.ofLp.1 u) :
    ∀ᵐ t ∂μ, HasDerivAt (fun r => ‖u r‖ ^ 2)
      (2 * RCLike.re (p.val.ofLp.2 t (p.val.ofLp.1 t))) t := by
  have h := (rateInt i T p p).ae_hasDerivAt_integral
  rw [uIcc_of_le T.property.le] at h
  unfold Time.timeMeasure Time.timeInterval
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_Ioo] with t hd ht
  have d := (hd (Ioo_subset_Icc_self ht) 0 ⟨le_rfl,T.property.le⟩).const_add
    (inner 𝕜 (u 0) (u 0))
  have e : HasDerivAt (fun r => inner 𝕜 (u r) (u r)) (rate i T p p t) t := by
    apply d.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact (sub_eq_iff_eq_add'.mp (formula i T p p u u hu hu le_rfl hr.1.le hr.2.le))
  have dr := RCLike.reCLM.hasFDerivAt.comp_hasDerivAt t e
  change HasDerivAt (fun r => RCLike.re (inner 𝕜 (u r) (u r))) (RCLike.re (rate i T p p t)) t at dr
  simpa only [inner_self_eq_norm_sq, rate, map_add, RCLike.conj_re, two_mul] using! dr

universe a b c
theorem energyProduct : statement.{a,b,c} := by
  refine ⟨EnergyTrace.energyTrace, ?_⟩
  intro 𝕜 V H _ _ _ _ _ _ _ i T
  let := NormedSpace.restrictScalars ℝ 𝕜 V
  let : IsScalarTower ℝ 𝕜 V := IsScalarTower.restrictScalars ℝ 𝕜 V
  refine ⟨density i T, ?_⟩
  intro p q u v hu hv
  refine ⟨ac_of_increments T.property.le (rateInt i T p q) ?_,
    fun s t hs hst ht => formula i T p q u v hu hv hs hst ht, normDerivative i T p u hu⟩
  intro x hx
  exact formula i T p q u v hu hv le_rfl hx.1 hx.2

end FourVolumes.EQ01.C06_03
