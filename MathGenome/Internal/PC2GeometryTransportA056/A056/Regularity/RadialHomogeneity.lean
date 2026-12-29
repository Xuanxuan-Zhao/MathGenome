import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.RadialHomogeneity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_RADIAL
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace A056.Varifold
open private weighted defectInt ballOpen from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_RADIAL
open private projTrace from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RadialDifferential

variable {N m : ℕ}
local notation "B" => GrassmannBundle (univ : Set (E N)) m

private lemma fixed (V : Varifold (univ : Set (E N)) m) (a : E N) (hm : 1 ≤ m)
    (hv : V.Stationary) (hc : ∀ r s : ℝ, 0 < r → 0 < s → V.massRatio a r = V.massRatio a s)
    (z : B) (hz : z ∈ V.val.support) : z.2.val (z.1.val-a) = z.1.val-a := by
  by_contra hn
  have hp : 0 < ‖z.1.val-a‖ := norm_pos_iff.mpr (fun h => hn (by rw [h,map_zero]))
  obtain ⟨s,hs,hz1⟩ := exists_between hp
  obtain ⟨r,hz2⟩ := exists_gt ‖z.1.val-a‖
  obtain ⟨R,hr⟩ := exists_gt r
  have hsr := hz1.trans hz2
  have h : V.admissibleRadius a R := ⟨hm,mem_univ _,hs.trans (hsr.trans hr),subset_univ _⟩
  obtain ⟨W,hw⟩ := ballOpen V a h
  let lam : LocalVectorMeasure (univ : Set (E N)) (E N) :=
    ⟨fun _ => 0, fun _ => by simp; infer_instance, fun _ _ _ => by simp⟩
  have hl : V.HasNegativeFirstVariation lam := by
    intro X W _
    simp [hv X,lam]
  have H := weighted V a lam W h hl hw hs hsr hr (fun _ => 1) contDiff_const
  simp [hc r s (hs.trans hsr) hs, radialMoment,lam] at H
  let S := {w : B | ‖w.1.val-a‖ ∈ Ico s r}
  let f := fun w : B => 1 / ‖w.1.val-a‖ ^ m * radialDefect a w
  have hi : IntegrableOn f S V.val :=
    (defectInt V a h hs hr (fun _ => 1) continuous_const).mono_set
      (fun _ hw => Ico_subset_Icc_self hw)
  have he := (integral_eq_zero_iff_of_nonneg (f := f)
    (fun w => by simp only [f, Pi.zero_apply,radialDefect]; positivity) hi).mp (by simpa [f,S] using H.symm)
  have hS : MeasurableSet S := (show Measurable (fun w : B => ‖w.1.val-a‖) by fun_prop) measurableSet_Ico
  have hae := (ae_restrict_iff' hS).mp he
  let T := {w : B | ‖w.1.val-a‖ ∈ Ioo s r ∧ perpProj w.2 (w.1.val-a) ≠ 0}
  have ht : T ∈ 𝓝 z := by
    have hd : Continuous (fun w : B => perpProj w.2 (w.1.val-a)) := by unfold perpProj; fun_prop
    exact inter_mem ((show Continuous (fun w : B => ‖w.1.val-a‖) by fun_prop).continuousAt
      (Ioo_mem_nhds hz1 hz2)) (hd.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds
        (by simpa [perpProj,sub_eq_zero] using Ne.symm hn)))
  apply (Measure.mem_support_iff_forall z |>.mp hz T ht).ne'
  apply measure_mono_null _ (ae_iff.mp hae)
  intro w hw heq
  have h1 := norm_pos_iff.mpr hw.2
  have h2 := hs.trans hw.1.1
  have hp' : 0 < f w := by unfold f radialDefect; positivity
  exact hp'.ne' (heq (Ioo_subset_Ico_self hw.1))

theorem radial_support : RadialHomogeneitySpec.support := by
  intro N m V a hm hv hc z hz
  exact ⟨_,fixed V a hm hv hc z hz⟩

private lemma weak (V : Varifold (univ : Set (E N)) m) (a : E N) (hm : 1 ≤ m)
    (hv : V.Stationary) (hc : ∀ r s : ℝ, 0 < r → 0 < s → V.massRatio a r = V.massRatio a s)
    (f : E N → ℝ) (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    (∫ x, (m : ℝ) * f x + fderiv ℝ f x (x-a) ∂V.ambientWeight) = 0 := by
  let X : VariationTest (univ : Set (E N)) := ⟨fun x => f x • (x-a),
    hf.smul (contDiff_id.sub contDiff_const),hk.smul_right (f' := fun x => x-a),subset_univ _⟩
  have hg : Continuous (fun x => (m : ℝ) * f x + fderiv ℝ f x (x-a)) := by
    have := hf.continuous_fderiv (by norm_num)
    have := hf.continuous
    fun_prop
  rw [ambientWeight,weight,Measure.map_map measurable_subtype_coe measurable_fst,
    integral_map (by fun_prop) hg.aestronglyMeasurable]
  refine Eq.trans ?_ (hv X)
  apply integral_congr_ae
  filter_upwards [V.val.support_mem_ae] with z hz
  have hd := ((hf.differentiable one_ne_zero z.1.val).hasFDerivAt).smul
    ((hasFDerivAt_id (𝕜 := ℝ) z.1.val).sub_const a)
  have he : (z.2.val.comp (fderiv ℝ X.val z.1.val)).toLinearMap =
      f z.1.val • z.2.val.toLinearMap +
      (fderiv ℝ f z.1.val).toLinearMap.smulRight (z.2.val (z.1.val-a)) := by
    rw [show fderiv ℝ X.val z.1.val = _ from hd.fderiv]
    ext1 y
    simp
  rw [tangentialDiv,he,map_add,map_smul,projTrace _ z.2.property.1,z.2.property.2,
    LinearMap.trace_smulRight,fixed V a hm hv hc z hz]
  simp [mul_comm]

private def dil (a : E N) (s : ℝ) : E N ≃ₜ E N :=
  ((Homeomorph.subRight a).trans (Homeomorph.smulOfNeZero (Real.exp s)
    (Real.exp_pos s).ne')).trans (Homeomorph.addLeft a)

private lemma dil_apply (a : E N) (s : ℝ) (x : E N) :
    dil a s x = a + Real.exp s • (x-a) := rfl

private lemma dil_back (a : E N) (s : ℝ) (x : E N) :
    dil a (-s) (dil a s x) = x := by
  simp [dil_apply,Real.exp_neg,inv_smul_smul₀ (Real.exp_pos s).ne']

private lemma test_le (μ ν : Measure (E N)) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (h : ∀ f : E N → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → ∫ x, f x ∂μ = ∫ x, f x ∂ν)
    (U : Set (E N)) (hu : IsOpen U) (hb : Bornology.IsBounded U) : μ U ≤ ν U := by
  rw [hu.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun hku => iSup_le fun hk => ?_
  obtain ⟨f,hf,hr,hs,ho⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1) hu hk.isClosed hku
  have hC : HasCompactSupport f := by
    rw [HasCompactSupport,tsupport,hs]
    exact hb.isCompact_closure
  have hU := hb.isCompact_closure.measure_lt_top (μ := ν)
  have hu' := lt_of_le_of_lt (measure_mono subset_closure) hU
  apply (ENNReal.toReal_le_toReal hk.measure_lt_top.ne hu'.ne).mp
  have hi : Integrable (K.indicator (fun _ => (1:ℝ))) μ :=
    (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  have hj : Integrable (U.indicator (fun _ => (1:ℝ))) ν :=
    (integrable_indicator_iff hu.measurableSet).mpr (integrableOn_const hu'.ne)
  have h₁ := integral_mono hi (hf.continuous.integrable_of_hasCompactSupport hC) (by
    intro x
    by_cases hx : x ∈ K
    · simp [hx,(ho x).mp hx]
    · simpa [hx] using (hr (mem_range_self x)).1)
  have h₂ := integral_mono (hf.continuous.integrable_of_hasCompactSupport hC) hj (by
    intro x
    by_cases hx : x ∈ U
    · simpa [hx] using (hr (mem_range_self x)).2
    · have hz : f x = 0 := Function.notMem_support.mp (by rwa [hs])
      simp [hx,hz])
  rw [h f (by simpa using hf) hC] at h₁
  simpa [integral_indicator hk.measurableSet, integral_indicator hu.measurableSet,
    Measure.real] using h₁.trans h₂

private def gen (m : ℕ) (a : E N) (f : E N → ℝ) (x : E N) :=
  (m : ℝ) * f x + fderiv ℝ f x (x-a)

private lemma gen_cont (m : ℕ) (a : E N) {f : E N → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gen m a f) := by
  have := hf.continuous_fderiv (by norm_num)
  have := hf.continuous
  unfold gen
  fun_prop

private lemma gen_compact (m : ℕ) (a : E N) {f : E N → ℝ} (hk : HasCompactSupport f) :
    HasCompactSupport (gen m a f) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (IsCompact.union hk (hk.fderiv ℝ))
  intro x hx
  by_contra! h
  simp only [mem_union,not_or] at h
  have h₁ := image_eq_zero_of_notMem_tsupport h.1
  have h₂ := image_eq_zero_of_notMem_tsupport h.2
  exact hx (by simp [gen,h₁,h₂])

private lemma rescaled_zero (V : Varifold (univ : Set (E N)) m) (a : E N) (hm : 1 ≤ m)
    (hv : V.Stationary) (hc : ∀ r s : ℝ, 0 < r → 0 < s → V.massRatio a r = V.massRatio a s)
    (f : E N → ℝ) (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) (s : ℝ) :
    (∫ x, gen m a f (dil a s x) ∂V.ambientWeight) = 0 := by
  have hd : ContDiff ℝ 1 (dil a s) := by
    change ContDiff ℝ 1 (fun x : E N => a + Real.exp s • (x-a))
    exact contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul (Real.exp s))
  refine Eq.trans ?_ (weak V a hm hv hc _ (hf.comp hd) (hk.comp_homeomorph _))
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have hd' := (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a).const_smul (Real.exp s)).const_add a
  have he := ((hf.differentiable one_ne_zero (dil a s x)).hasFDerivAt).comp x
    (show HasFDerivAt (dil a s) _ x from hd')
  dsimp only
  rw [he.fderiv]
  simp [gen,dil_apply]

private lemma scale_deriv (m : ℕ) (a : E N) (f : E N → ℝ) (hf : ContDiff ℝ 1 f)
    (x : E N) (s : ℝ) :
    HasDerivAt (fun u => Real.exp (m*u) * f (dil a u x))
      (Real.exp (m*s) * gen m a f (dil a s x)) s := by
  have hd : HasDerivAt (fun u => dil a u x) (Real.exp s • (x-a)) s :=
    ((Real.hasDerivAt_exp s).smul_const (x-a)).const_add a
  have he := ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hd)
  have h := (((hasDerivAt_id' s).const_mul (m : ℝ)).exp).mul he
  convert h using 1
  · rfl
  simp [gen,dil_apply]
  ring

private lemma scale_const (μ : Measure (E N)) [IsLocallyFiniteMeasure μ] (m : ℕ) (a : E N)
    (f : E N → ℝ) (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f)
    (hz : ∀ s, (∫ x, gen m a f (dil a s x) ∂μ) = 0) (t : ℝ) :
    Real.exp (m*t) * (∫ x, f (dil a t x) ∂μ) = ∫ x, f x ∂μ := by
  let F := fun (s : ℝ) (x : E N) => Real.exp (m*s) * f (dil a s x)
  let D := fun (s : ℝ) (x : E N) => Real.exp (m*s) * gen m a f (dil a s x)
  have hD : Continuous (Function.uncurry D) := by
    have := gen_cont m a hf
    simp only [D,dil_apply]
    fun_prop
  have hh (s : ℝ) : HasDerivAt (fun u => ∫ x, F u x ∂μ) 0 s := by
    let I := Icc (s-1) (s+1)
    have hI : IsCompact I := isCompact_Icc
    let K := (fun p : ℝ × E N => dil a (-p.1) p.2) '' (I ×ˢ tsupport (gen m a f))
    have hK : IsCompact K := (hI.prod (gen_compact m a hk)).image (by simp only [dil_apply]; fun_prop)
    obtain ⟨C,hC⟩ := (hI.prod hK).exists_bound_of_continuousOn hD.continuousOn
    have hi : Integrable (K.indicator (fun _ => C)) μ :=
      (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
    have hB : ∀ᵐ x ∂μ, ∀ u ∈ I, ‖D u x‖ ≤ K.indicator (fun _ => C) x := by
      refine Eventually.of_forall fun x u hu => ?_
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact hC (u,x) ⟨hu,hx⟩
      have hn : dil a u x ∉ tsupport (gen m a f) :=
        fun h => hx ⟨(u,dil a u x),⟨hu,h⟩,dil_back a u x⟩
      simp [hx,D,image_eq_zero_of_notMem_tsupport hn]
    have hF (u : ℝ) : Continuous (F u) :=
      continuous_const.mul (hf.continuous.comp (dil a u).continuous)
    have hFs : HasCompactSupport (F s) :=
      (hk.comp_homeomorph (dil a s)).mul_left (f := fun _ => Real.exp (m*s))
    have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
      (μ := μ) (show I ∈ 𝓝 s from Icc_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall fun u => (hF u).aestronglyMeasurable)
      ((hF s).integrable_of_hasCompactSupport hFs)
      (show Continuous (D s) from continuous_const.mul
        ((gen_cont m a hf).comp (dil a s).continuous)).aestronglyMeasurable
      hB hi (Eventually.of_forall fun x u _ => scale_deriv m a f hf x u)
    simpa only [D,integral_const_mul,hz,mul_zero] using H.2
  have he := is_const_of_deriv_eq_zero (fun s => (hh s).differentiableAt)
    (fun s => (hh s).deriv) t 0
  simpa [F,integral_const_mul,dil_apply] using he

theorem radial_weight : RadialHomogeneitySpec.weight := by
  intro N m V a hm hv hc A hA t ht
  let μ := V.ambientWeight
  let e := dil a (Real.log t)
  let c := ENNReal.ofReal t ^ m
  have : IsLocallyFiniteMeasure μ := by
    refine ⟨fun x => ⟨Metric.ball x 1,Metric.ball_mem_nhds x one_pos,?_⟩⟩
    exact lt_top_iff_ne_top.mpr (ballMass_finite V x ⟨hm,mem_univ _,one_pos,subset_univ _⟩)
  have : IsLocallyFiniteMeasure (μ.map e) := by
    refine ⟨fun x => ⟨Metric.closedBall x 1,Metric.closedBall_mem_nhds x one_pos,?_⟩⟩
    rw [Measure.map_apply e.continuous.measurable Metric.isClosed_closedBall.measurableSet,
      ← e.image_symm]
    exact ((isCompact_closedBall _ _).image e.symm.continuous).measure_lt_top
  have : IsLocallyFiniteMeasure (c • μ.map e) := by
    constructor
    intro x
    obtain ⟨s,hs,h⟩ := IsLocallyFiniteMeasure.finiteAtNhds (μ := μ.map e) x
    refine ⟨s,hs,?_⟩
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (by unfold c; finiteness) h
  have hint (f : E N → ℝ) (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
      (∫ x, f x ∂(c • μ.map e)) = ∫ x, f x ∂μ := by
    rw [integral_smul_measure, integral_map e.continuous.measurable.aemeasurable
      hf.continuous.aestronglyMeasurable,smul_eq_mul]
    have H := scale_const μ m a f hf hk (rescaled_zero V a hm hv hc f hf hk) (Real.log t)
    rw [Real.exp_nat_mul,Real.exp_log ht] at H
    simpa only [c,ENNReal.toReal_pow,ENNReal.toReal_ofReal ht.le] using H
  have heq : c • μ.map e = μ := by
    apply Measure.OuterRegular.ext_isOpen_isBounded
    intro U hu hb
    exact le_antisymm (test_le _ _ hint U hu hb)
      (test_le _ _ (fun f hf hk => (hint f hf hk).symm) U hu hb)
  have H := congrArg (fun ν : Measure (E N) => ν (e '' A)) heq
  have hE : MeasurableSet (e '' A) := by
    rw [e.image_eq_preimage_symm]
    exact e.symm.continuous.measurable hA
  rw [Measure.smul_apply, smul_eq_mul,Measure.map_apply e.continuous.measurable hE,
    e.preimage_image] at H
  have he : (⇑e) = fun x => a + t • (x-a) := by
    funext x
    simp [e,dil_apply,Real.exp_log ht]
  rw [he] at H
  exact H.symm

end A056.Varifold
