import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTVelocityRiesz
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTGradientFunctional
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff RealInnerProductSpace
namespace A056.OT.Dynamic
open A056.Transport
open private globalBound from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTGradientFunctional

private lemma rieszRange {P H : Type} [AddCommGroup P] [Module ℝ P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : P →ₗ[ℝ] H) (U : P →ₗ[ℝ] ℝ) (C : ℝ) (h : ∀ p, ‖U p‖ ≤ C * ‖T p‖) :
    ∃ v ∈ closure (range T), ∀ p, ⟪v, T p⟫ = U p := by
  let S := (LinearMap.range T).topologicalClosure
  let e : P →ₗ[ℝ] S := T.codRestrict S fun p =>
    (LinearMap.range T).le_topologicalClosure (LinearMap.mem_range_self T p)
  have hd : DenseRange e := by
    intro x
    apply closure_subtype.mpr
    rw [← range_comp]
    exact x.property
  let L := U.extendOfNorm e
  let w := (InnerProductSpace.toDual ℝ S).symm L
  refine ⟨w.val,w.property,fun p => ?_⟩
  change (InnerProductSpace.toDual ℝ S w) (e p) = U p
  rw [show InnerProductSpace.toDual ℝ S w = L from
    (InnerProductSpace.toDual ℝ S).apply_symm_apply L]
  exact LinearMap.extendOfNorm_eq hd ⟨C,h⟩ p

variable {n : ℕ} {K : Kernel ℝ (E n)} {dt : Measure ℝ}
private lemma normSq {X : Type} [MeasurableSpace X] {ν : Measure X}
    (V : Lp (E n) 2 ν) {g : X → E n} (h : V =ᵐ[ν] g) :
    ‖V‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [h] with z hz
  rw [hz, real_inner_self_eq_norm_sq]

private lemma cutPair {I : Set ℝ} (hI : MeasurableSet I)
    {p : Velocity n × (ℝ → ℝ)} (hp : p ∈ gradientPairs K) :
    ((Prod.fst ⁻¹' I).indicator p.1, I.indicator p.2) ∈ gradientPairs K := by
  unfold gradientPairs at *
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨φ,c,hφ,hs,hc,⟨B,hB⟩,rfl⟩ := hp
    apply Submodule.subset_span
    refine ⟨φ,I.indicator c,hφ,hs,hc.indicator hI,⟨B,fun t => ?_⟩,?_⟩
    · exact (norm_indicator_le_norm_self _ _).trans (hB t)
    · apply Prod.ext
      · funext z
        by_cases hz : z.1 ∈ I <;> simp [indicator,hz]
      · funext t
        by_cases ht : t ∈ I <;> simp [indicator,ht]
  | zero =>
    simp only [Prod.fst_zero, Prod.snd_zero, indicator_zero']
    exact (gradientPairs K).zero_mem
  | add p q _ _ hp hq =>
    convert! (gradientPairs K).add_mem hp hq using 1
    apply Prod.ext
    · funext z
      by_cases h : z.1 ∈ I <;> simp [indicator,h]
    · funext t
      by_cases h : t ∈ I <;> simp [indicator,h]
  | smul c p _ hp =>
    convert! (gradientPairs K).smul_mem c hp using 1
    apply Prod.ext
    · funext z
      by_cases h : z.1 ∈ I <;> simp [indicator,h]
    · funext t
      by_cases h : t ∈ I <;> simp [indicator,h]

private lemma rmsNorm {M : Measure (ℝ × E n)} (G : Lp (E n) 2 M)
    {g : Velocity n} (h : G =ᵐ[M] g) : rms M g = ‖G‖ := by
  rw [rms, ← normSq G h, Real.sqrt_sq (norm_nonneg _)]

private lemma localBound [IsMarkovKernel K] [IsFiniteMeasure dt]
    {s : ℝ → ℝ} (hs : MemLp s 2 dt) (hn : ∀ᵐ t ∂dt, 0 ≤ s t)
    (T : gradientPairs K →ₗ[ℝ] Lp (E n) 2 (Measure.compProd dt K))
    (hT : ∀ p, T p =ᵐ[Measure.compProd dt K] p.val.1)
    (hb : ∀ p : gradientPairs K, Integrable p.val.2 dt ∧
      ∀ᵐ t ∂dt, |p.val.2 t| ≤ s t * rms (K t) (fun x => p.val.1 (t,x)))
    (V : Lp (E n) 2 (Measure.compProd dt K)) (hV : V ∈ closure (range T))
    (hrep : ∀ p, ⟪V,T p⟫ = ∫ t, p.val.2 t ∂dt)
    (I : Set ℝ) (hI : MeasurableSet I) :
    (∫ t in I, rms (K t) (fun x => V (t,x)) ^ 2 ∂dt) ≤ ∫ t in I, s t ^ 2 ∂dt := by
  let M := Measure.compProd dt K
  let J : Set (ℝ × E n) := Prod.fst ⁻¹' I
  have hJ : MeasurableSet J := measurable_fst hI
  have hw : MemLp (J.indicator V) 2 M := (Lp.memLp V).indicator hJ.nullMeasurableSet
  let W := hw.toLp _
  have ew : W =ᵐ[M] J.indicator V := hw.coeFn_toLp
  let B := rms dt (I.indicator s)
  have bound : ⟪V,W⟫ ≤ B * ‖W‖ := by
    apply (isClosed_le (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)
      : IsClosed {G : Lp (E n) 2 M | ⟪V,G⟫ ≤ B * ‖G‖}).closure_subset
    rw [Metric.mem_closure_iff] at hV ⊢
    intro ε hε
    obtain ⟨_,⟨p,rfl⟩,hp⟩ := hV ε hε
    let q : gradientPairs K := ⟨_,cutPair hI p.property⟩
    refine ⟨T q,?_,?_⟩
    · change ⟪V,T q⟫ ≤ B * ‖T q‖
      rw [hrep, ← rmsNorm _ (hT q)]
      apply le_trans (le_abs_self _)
      apply globalBound (hs.indicator hI.nullMeasurableSet) _ (Lp.memLp (T q) |>.ae_eq (hT q)) (hb q).1
      · filter_upwards [(hb q).2] with t ht
        by_cases h : t ∈ I
        · rwa [indicator_of_mem h]
        · simp [q,h]
      · filter_upwards [hn] with t ht
        by_cases h : t ∈ I <;> simp [h,ht]
    · rw [dist_eq_norm] at hp ⊢
      refine lt_of_le_of_lt (Lp.norm_le_norm_of_ae_le ?_) hp
      filter_upwards [Lp.coeFn_sub W (T q), Lp.coeFn_sub V (T p), ew, hT q, hT p] with z ha hb' hc hd he
      rw [ha,hb',Pi.sub_apply,Pi.sub_apply,hc,hd,he]
      change ‖J.indicator V z - J.indicator p.val.1 z‖ ≤ _
      by_cases h : z ∈ J <;> simp [h]
  have eq : ⟪V,W⟫ = ‖W‖ ^ 2 := by
    rw [L2.inner_def, normSq W ew]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ew] with z hz
    rw [hz]
    by_cases h : z ∈ J <;> simp [h]
  rw [eq] at bound
  have hle : ‖W‖ ≤ B := by
    have : 0 ≤ B := Real.sqrt_nonneg _
    nlinarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hi := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw
  rw [normSq W ew, Measure.integral_compProd hi] at hsq
  unfold B rms at hsq
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
  rw [← integral_indicator hI, ← integral_indicator hI]
  convert hsq using 1
  · apply MeasureTheory.integral_congr_ae
    filter_upwards with t
    by_cases h : t ∈ I <;> simp [J,h,rms,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  · apply MeasureTheory.integral_congr_ae
    filter_upwards with t
    by_cases h : t ∈ I <;> simp [h]

theorem velocityRiesz : Spec.velocityRiesz := by
  intro n a b hab μ K hK m hm f hf hac dt M s
  have : IsMarkovKernel K := hK.2.1
  obtain ⟨ac,bound,_⟩ := gradientFunctional hab μ K hK hm f hf hac
  obtain ⟨g,hg⟩ := hac
  obtain ⟨_,hc,_⟩ := metricSpeed_minimal one_le_two hg
  have hs := hc.1
  have hn := hc.2.1
  rw [restrict_Ioo_eq_restrict_Icc] at hs hn
  let T : gradientPairs K →ₗ[ℝ] Lp (E n) 2 M :=
    { toFun := fun p => (bound _ p.property).1.toLp p.val.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hT : ∀ p, T p =ᵐ[M] p.val.1 := fun p => (bound _ p.property).1.coeFn_toLp
  let U : gradientPairs K →ₗ[ℝ] ℝ :=
    { toFun := fun p => ∫ t, p.val.2 t ∂dt
      map_add' := fun p q => MeasureTheory.integral_add (bound _ p.property).2.1 (bound _ q.property).2.1
      map_smul' := fun c p => integral_smul c p.val.2 }
  have hu : ∀ p, ‖U p‖ ≤ rms dt s * ‖T p‖ := by
    intro p
    rw [Real.norm_eq_abs, ← rmsNorm _ (hT p)]
    exact (bound _ p.property).2.2.2
  obtain ⟨V,hV,hr⟩ := rieszRange T U _ hu
  have rep : ∀ p : gradientPairs K, (∫ z, ⟪V z, p.val.1 z⟫ ∂M) = ∫ t, p.val.2 t ∂dt := by
    intro p
    refine Eq.trans ?_ (hr p)
    rw [L2.inner_def]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hT p] with z hz
    rw [hz]
  have loc := localBound (K := K) hs hn T hT
    (fun p => ⟨(bound _ p.property).2.1,(bound _ p.property).2.2.1⟩) V hV hr
  refine ⟨V,(Lp.stronglyMeasurable V).measurable,Lp.memLp V,⟨V,EventuallyEq.rfl,?_⟩,
    fun p hp => rep ⟨p,hp⟩,loc,?_,?_⟩
  · refine closure_mono ?_ hV
    rintro _ ⟨p,rfl⟩
    exact ⟨_,p.property,(hT p).symm⟩
  · have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable V)).mp (Lp.memLp V)
    have hj := ((Measure.integrable_compProd_iff hi.1).mp hi).2
    simp only [Real.norm_of_nonneg (sq_nonneg _)] at hj
    have hw : Integrable (fun t => rms (K t) (fun x => V (t,x)) ^ 2) dt := by
      simpa only [rms, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] using hj
    have le := ae_le_of_forall_setIntegral_le hw hs.integrable_sq (fun I hI _ => loc I hI)
    filter_upwards [le,hn] with t ht ht'
    exact le_of_sq_le_sq ht ht'
  · intro c φ hc hcs hsub hφ hφs D
    let p : gradientPairs K :=
      ⟨((fun z => c z.1 • gradient φ z.2), fun t => c t * deriv (moment K φ) t),
       Submodule.subset_span ⟨φ,c,hφ,hφs,hc.continuous.measurable,
         hcs.exists_bound_of_continuous hc.continuous,rfl⟩⟩
    have hflux : Integrable (fun z => ⟪V z, p.val.1 z⟫) M := by
      apply (L2.integrable_inner (𝕜 := ℝ) V (T p)).congr
      filter_upwards [hT p] with z hz
      rw [hz]
    have hd := hc.continuous_deriv (by simp)
    obtain ⟨B,hB⟩ := hcs.deriv.exists_bound_of_continuous hd
    obtain ⟨C,hC⟩ := hφs.exists_bound_of_continuous hφ.continuous
    have htime : Integrable (fun z : ℝ × E n => deriv c z.1 * φ z.2) M := by
      apply Integrable.of_bound ((hd.comp continuous_fst).mul
        (hφ.continuous.comp continuous_snd)).aestronglyMeasurable (B*C)
      filter_upwards with z
      rw [Pi.mul_apply, Function.comp_apply, Function.comp_apply, norm_mul]
      exact mul_le_mul (hB _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hB 0))
    refine ⟨htime.add hflux,?_⟩
    have ha : c a = 0 := by
      by_contra h
      exact lt_irrefl _ (hsub (subset_tsupport c h)).1
    have hb : c b = 0 := by
      by_contra h
      exact lt_irrefl _ (hsub (subset_tsupport c h)).2
    have hac' : AbsolutelyContinuousOnInterval c a b :=
      (hc.of_le (m := 1) (by simp)).contDiffOn.absolutelyContinuousOnInterval
    have ibp := hac'.integral_mul_deriv_eq_deriv_mul (ac φ hφ hφs).1
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      restrict_Ioc_eq_restrict_Icc,ha,hb,zero_mul,zero_mul,sub_zero] at ibp
    refine (MeasureTheory.integral_add htime hflux).trans ?_
    rw [rep p,Measure.integral_compProd htime]
    change (∫ t, ∫ x, deriv c t * φ x ∂K t ∂dt) +
      (∫ t, c t * deriv (moment K φ) t ∂dt) = 0
    unfold dt
    simp_rw [integral_const_mul]
    rw [ibp]
    unfold moment
    ring
end A056.OT.Dynamic
