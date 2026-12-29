import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTGradientFunctional
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C06_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C04_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTContinuityEquation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
namespace A056.OT.Dynamic
open A056.Transport
open private curveAC slopeAbs from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C06_01
variable {n : ℕ} {a b : ℝ} {K : Kernel ℝ (E n)} {φ : E n → ℝ}

private lemma cs {X : Type} [MeasurableSpace X] {ν : Measure X} {u w : X → ℝ}
    (hu : MemLp u 2 ν) (hw : MemLp w 2 ν) (pu : ∀ᵐ x ∂ν, 0 ≤ u x)
    (pw : ∀ᵐ x ∂ν, 0 ≤ w x) :
    (∫ x, u x * w x ∂ν) ≤ rms ν u * rms ν w := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) (f := u) (g := w)
    (Real.HolderConjugate.two_two) pu pw (by simpa using hu) (by simpa using hw)
  simpa [rms, Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs, Real.rpow_two] using h

private lemma planBound (μ ν : Law₂ n) (hf : Continuous φ) (hs : HasCompactSupport φ)
    (A : E n → ℝ) (ha : Continuous A) (B C : ℝ) (hb : ∀ x, ‖A x‖ ≤ B)
    (hp : ∀ x, 0 ≤ A x)
    (H : ∀ x y, |φ y - φ x| ≤ A x * dist x y + C * dist x y ^ 2) :
    |(∫ x, φ x ∂(ν.law : Measure (E n))) - ∫ x, φ x ∂(μ.law : Measure (E n))| ≤
      rms (μ.law : Measure (E n)) A * Wp μ ν + C * Wp μ ν ^ 2 := by
  obtain ⟨π,hπ,hw⟩ := wp_attained μ ν
  let ρ := (π : Measure (E n × E n))
  let D := fun z : E n × E n => dist z.1 z.2
  let U := fun z : E n × E n => A z.1
  have hd : Integrable (fun z => D z ^ 2) ρ := by
    simpa only [Real.rpow_two] using couplingMoment one_le_two μ.2 ν.2 hπ
  have hd' : MemLp D 2 ρ := (memLp_two_iff_integrable_sq
    (continuous_fst.dist continuous_snd).aestronglyMeasurable).2 hd
  have hu : MemLp U 2 ρ := MemLp.of_bound (ha.comp continuous_fst).aestronglyMeasurable
    B (ae_of_all _ fun z => hb z.1)
  have he : Real.sqrt (∫ z, D z ^ 2 ∂ρ) = Wp μ ν := by
    rw [Real.sqrt_eq_rpow]
    simpa only [Real.rpow_two] using hw
  have hd2 := congrArg (fun r : ℝ => r ^ 2) he
  rw [Real.sq_sqrt (integral_nonneg fun z => sq_nonneg _)] at hd2
  have hcs := cs hu hd' (ae_of_all _ fun z => hp _) (ae_of_all _ fun z => dist_nonneg)
  have e₁ : Measure.map Prod.fst ρ = (μ.law : Measure (E n)) := by
    rw [← hπ.1, ProbabilityMeasure.toMeasure_map]
  have e₂ : Measure.map Prod.snd ρ = (ν.law : Measure (E n)) := by
    rw [← hπ.2, ProbabilityMeasure.toMeasure_map]
  rw [← e₂, ← e₁, MeasureTheory.integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,
    MeasureTheory.integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
    ← integral_sub (μ := ρ) (f := fun z => φ z.2) (g := fun z => φ z.1) ((hf.integrable_of_hasCompactSupport hs).comp_measurable measurable_snd)
      ((hf.integrable_of_hasCompactSupport hs).comp_measurable measurable_fst)]
  refine (abs_integral_le_integral_abs).trans ?_
  calc
    _ ≤ ∫ z, U z * D z + C * D z ^ 2 ∂ρ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        ((hu.integrable_mul hd').add (hd.const_mul C)) (ae_of_all _ fun z => H _ _)
    _ = (∫ z, U z * D z ∂ρ) + C * Wp μ ν ^ 2 := by
      rw [MeasureTheory.integral_add (f := fun z => U z * D z) (g := fun z => C * D z ^ 2) (hu.integrable_mul hd') (hd.const_mul C), integral_const_mul, hd2]
    _ ≤ _ := by
      refine add_le_add_left ?_ _
      unfold rms at hcs ⊢
      simp only [Real.norm_eq_abs, sq_abs, he] at hcs ⊢
      rw [MeasureTheory.integral_map (f := fun x => A x ^ 2) measurable_fst.aemeasurable (show Continuous (fun x => A x ^ 2) from ha.pow 2).aestronglyMeasurable]
      exact hcs

private lemma pointBound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : V → ℝ} (hf : ContDiff ℝ ∞ φ) (h₁ : ContDiff ℝ 1 (fderiv ℝ φ))
    {C : ℝ} (hC : ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ C) :
    ∀ x y, |φ y - φ x| ≤ ‖fderiv ℝ φ x‖ * dist x y + C * dist x y ^ 2 := by
  intro x y
  rw [dist_comm, dist_eq_norm, ← Real.norm_eq_abs, show ∀ d : ℝ,
    ‖fderiv ℝ φ x‖ * d + C * d ^ 2 = (‖fderiv ℝ φ x‖ + C * d) * d from fun d => by ring]
  refine (convex_segment (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by simp) z) ?_ (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  intro z hz
  have h := (convex_univ : Convex ℝ (univ : Set V)).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => h₁.differentiable one_ne_zero w) (fun w _ => hC w) (mem_univ x) (mem_univ z)
  rw [norm_sub_rev] at h
  exact (norm_le_norm_add_norm_sub (fderiv ℝ φ x) (fderiv ℝ φ z)).trans
    (add_le_add le_rfl (h.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz)
      ((norm_nonneg (fderiv ℝ (fderiv ℝ φ) x)).trans (hC x)))))

private lemma compactBound {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {g : V → W}
    (h : ContDiff ℝ 1 g) (hs : HasCompactSupport g) :
    ∃ C : ℝ, ∀ x, ‖fderiv ℝ g x‖ ≤ C :=
  (hs.fderiv ℝ).exists_bound_of_continuous (h.continuous_fderiv one_ne_zero)

private lemma secondBound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : V → ℝ} (hf : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ∃ C : ℝ, ∀ x y, |φ y - φ x| ≤ ‖fderiv ℝ φ x‖ * dist x y + C * dist x y ^ 2 := by
  have h₁ : ContDiff ℝ 1 (fderiv ℝ φ) := hf.fderiv_right (m := 1) (by simp)
  obtain ⟨C,hC⟩ := compactBound h₁ (hs.fderiv ℝ)
  exact ⟨C, pointBound hf h₁ hC⟩

private lemma taylorBound (hf : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ∃ C : ℝ, ∀ μ ν : Law₂ n,
      |(∫ x, φ x ∂(ν.law : Measure (E n))) - ∫ x, φ x ∂(μ.law : Measure (E n))| ≤
      rms (μ.law : Measure (E n)) (gradient φ) * Wp μ ν + C * Wp μ ν ^ 2 := by
  obtain ⟨C,hC⟩ := secondBound hf hs
  have hc := hf.continuous_fderiv (by simp)
  obtain ⟨B,hB⟩ := (hs.fderiv ℝ).exists_bound_of_continuous hc
  refine ⟨C, fun μ ν => ?_⟩
  have e : rms (μ.law : Measure (E n)) (gradient φ) =
      rms (μ.law : Measure (E n)) (fun x => ‖fderiv ℝ φ x‖) := by simp only [rms, gradient, LinearIsometryEquiv.norm_map, norm_norm]
  rw [e]
  refine planBound μ ν hf.continuous hs _ hc.norm B C
    (fun x => by simpa using hB x) (fun _ => norm_nonneg _) ?_
  exact hC

section
variable [m : MetricSpace (Law₂ n)] {f : ℝ → Law₂ n}
    (hm : m.dist = Wp) (hk : ∀ t ∈ Icc a b, K t = ((f t).law : Measure (E n)))
include hm hk

private lemma momentAC (hab : a ≤ b) (hac : AC2 f a b)
    (hf : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    AbsolutelyContinuousOnInterval (moment K φ) a b := by
  obtain ⟨g,hg⟩ := hac
  obtain ⟨B,hB⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  have bp := (norm_nonneg _).trans (hB 0)
  have gi : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 (hg.1.integrable one_le_two)
  refine curveAC hab (gi.const_mul B) ?_
  intro s hs' t ht hst
  have h := planBound (f s) (f t) hf.continuous hs (fun _ => B) continuous_const B 0
    (fun _ => Real.norm_of_nonneg bp |>.le) (fun _ => bp) (by
      intro x y
      rw [zero_mul, add_zero, ← Real.norm_eq_abs, dist_comm, dist_eq_norm]
      exact (convex_univ : Convex ℝ (univ : Set (E n))).norm_image_sub_le_of_norm_fderiv_le
        (fun w _ => hf.differentiable (by simp) w) (fun w _ => hB w) (mem_univ x) (mem_univ y))
  have e : rms ((f s).law : Measure (E n)) (fun _ => B) = B := by
    simp [rms, Real.norm_eq_abs, Real.sqrt_sq bp, abs_of_nonneg bp]
  rw [e, zero_mul, add_zero] at h
  rw [dist_comm, Real.dist_eq, moment, moment, hk s hs', hk t ht, intervalIntegral.integral_const_mul]
  exact h.trans (mul_le_mul_of_nonneg_left (by rw [← hm]; exact hg.2.2 s hs' t ht hst) bp)

private lemma momentSlope {t v d : ℝ} (hv : HasMetricSpeed f (Icc a b) t v)
    (hf : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hd : HasDerivAt (moment K φ) d t) :
    |d| ≤ v * rms (K t) (gradient φ) := by
  obtain ⟨C,hC⟩ := taylorBound hf hs
  have h0 : Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun h : ℝ => t+h) (𝓝[≠] 0) (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).add h0
  have hlim := (hv.2.mul_const (rms (K t) (gradient φ))).add
    (((hv.2.pow 2).mul h0.abs).const_mul C)
  rw [abs_zero, mul_zero, mul_zero, add_zero] at hlim
  refine le_of_tendsto_of_tendsto (slopeAbs hd) hlim ?_
  filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp hv.1),
    self_mem_nhdsWithin] with h hh hn
  have hl := div_le_div_of_nonneg_right (hC (f t) (f (t+h))) (abs_nonneg h)
  change h ≠ 0 at hn
  have hd' : dist (f (t+h)) (f t) = Wp (f t) (f (t+h)) := by rw [dist_comm]; exact congrFun (congrFun hm _) _
  simp only [moment, hk t (interior_subset hv.1), hk (t+h) hh, hd']
  refine hl.trans (le_of_eq ?_)
  have hne := abs_ne_zero.mpr hn
  field_simp
end

private def Frozen (K : Kernel ℝ (E n)) (t : ℝ) (p : Velocity n × (ℝ → ℝ)) : Prop :=
  ∃ ψ : E n → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
    (fun x => p.1 (t,x)) = gradient ψ ∧ HasDerivAt (moment K ψ) (p.2 t) t

private lemma frozen_smul {t : ℝ} {p : Velocity n × (ℝ → ℝ)}
    (hp : Frozen K t p) (c : ℝ) : Frozen K t (c • p) := by
  obtain ⟨ψ,hψ,hs,he,hd⟩ := hp
  refine ⟨c • ψ, contDiff_const.smul hψ, hs.smul_left (f := fun _ => c), ?_, ?_⟩
  · funext x
    change c • p.1 (t,x) = _
    rw [congrFun he x, gradient, gradient, fderiv_const_smul (hψ.differentiable (by simp) x), map_smul]
  · have e : moment K (c • ψ) = fun s => c * moment K ψ s := by
      funext s
      simp [moment, integral_const_mul]
    rw [e]
    exact hd.const_mul c

private lemma frozen_add [IsMarkovKernel K] {t : ℝ} {p q : Velocity n × (ℝ → ℝ)}
    (hp : Frozen K t p) (hq : Frozen K t q) : Frozen K t (p + q) := by
  obtain ⟨ψ,hψ,hs,he,hd⟩ := hp
  obtain ⟨χ,hχ,hu,hj,hg⟩ := hq
  refine ⟨ψ + χ, hψ.add hχ, hs.add hu, ?_, ?_⟩
  · funext x
    change p.1 (t,x) + q.1 (t,x) = _
    rw [congrFun he x, congrFun hj x]
    simp only [gradient, fderiv_add (hψ.differentiable (by simp) x)
      (hχ.differentiable (by simp) x), map_add]
  · have e : moment K (ψ + χ) = fun s => moment K ψ s + moment K χ s := by
      funext s
      exact MeasureTheory.integral_add (hψ.continuous.integrable_of_hasCompactSupport hs)
        (hχ.continuous.integrable_of_hasCompactSupport hu)
    rw [e]
    exact hd.add hg

private lemma aeDiff (hab : a ≤ b) (h : AbsolutelyContinuousOnInterval (moment K φ) a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt (moment K φ) (deriv (moment K φ) t) t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [h.ae_differentiableAt] with t ht hm
  exact (ht (by rwa [uIcc_of_le hab])).hasDerivAt

private lemma pairs [IsMarkovKernel K] (hab : a ≤ b)
    (ac : ∀ ψ : E n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      AbsolutelyContinuousOnInterval (moment K ψ) a b)
    (p) (hp : p ∈ gradientPairs K) :
    MemLp p.1 2 (Measure.compProd (volume.restrict (Icc a b)) K) ∧
    Integrable p.2 (volume.restrict (Icc a b)) ∧
    ∀ᵐ t ∂volume.restrict (Icc a b), Frozen K t p := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨ψ,c,hψ,hs,hc,⟨B,hB⟩,rfl⟩ := hp
    have ha := ac ψ hψ hs
    refine ⟨?_, ?_, ?_⟩
    · have hg : Continuous (gradient ψ) :=
        (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp (hψ.continuous_fderiv (by simp))
      obtain ⟨D,hD⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (hψ.continuous_fderiv (by simp))
      refine MemLp.of_bound ((hc.comp measurable_fst).smul
        (hg.measurable.comp measurable_snd)).aestronglyMeasurable (B * D) ?_
      filter_upwards with z
      simp only [norm_smul, gradient, LinearIsometryEquiv.norm_map]
      exact mul_le_mul (hB _) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hB 0))
    · have hi : IntegrableOn (deriv (moment K ψ)) (Ioo a b) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp ha.intervalIntegrable_deriv
      rw [IntegrableOn, restrict_Ioo_eq_restrict_Icc] at hi
      exact hi.bdd_mul hc.aestronglyMeasurable (ae_of_all _ hB)
    · filter_upwards [aeDiff hab ha] with t ht
      have h : Frozen K t ((fun z => gradient ψ z.2), deriv (moment K ψ)) :=
        ⟨ψ,hψ,hs,rfl,ht⟩
      obtain ⟨χ,hχ,hu,he,hd⟩ := frozen_smul h (c t)
      exact ⟨χ,hχ,hu,he,hd⟩
  | zero =>
    refine ⟨MemLp.zero, integrable_zero _ _ _, ae_of_all _ fun t => ?_⟩
    refine ⟨fun _ => 0, contDiff_const, by simp [HasCompactSupport], ?_, ?_⟩
    · funext x
      simp
    · simpa [moment, show moment K (fun _ => 0) = fun _ => 0 by ext; simp [moment]]
        using hasDerivAt_const t (0 : ℝ)
  | add p q _ _ hp hq =>
    exact ⟨hp.1.add hq.1, hp.2.1.add hq.2.1,
      (hp.2.2.and hq.2.2).mono fun _ h => frozen_add h.1 h.2⟩
  | smul c p _ hp =>
    exact ⟨hp.1.const_smul c, hp.2.1.smul c, hp.2.2.mono fun _ h => frozen_smul h c⟩

private lemma globalBound [IsMarkovKernel K] {dt : Measure ℝ} [IsFiniteMeasure dt]
    {v u : ℝ → ℝ} {G : Velocity n} (hv : MemLp v 2 dt) (hn : ∀ᵐ t ∂dt, 0 ≤ v t)
    (hG : MemLp G 2 (Measure.compProd dt K)) (hu : Integrable u dt)
    (h : ∀ᵐ t ∂dt, |u t| ≤ v t * rms (K t) (fun x => G (t,x))) :
    |∫ t, u t ∂dt| ≤ rms dt v * rms (Measure.compProd dt K) G := by
  let w := fun t => rms (K t) (fun x => G (t,x))
  have hi := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG
  have hj := ((Measure.integrable_compProd_iff hi.1).mp hi).2
  simp only [Real.norm_of_nonneg (sq_nonneg _)] at hj
  have he : (fun t => w t ^ 2) = fun t => ∫ x, ‖G (t,x)‖ ^ 2 ∂K t := by
    funext t
    exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hw : MemLp w 2 dt := by
    have hm : AEStronglyMeasurable w dt := Real.continuous_sqrt.comp_aestronglyMeasurable hj.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm, he]
    exact hj
  have eq : rms dt w = rms (Measure.compProd dt K) G := by
    unfold rms
    simp only [Real.norm_eq_abs, sq_abs, Measure.integral_compProd hi]
    rw [he]
  rw [← eq]
  exact abs_integral_le_integral_abs.trans
    ((MeasureTheory.integral_mono_ae hu.abs (hv.integrable_mul hw) h).trans
      (cs hv hw hn (ae_of_all _ fun _ => Real.sqrt_nonneg _)))

theorem gradientFunctional : Spec.gradientFunctional := by
  intro n a b hab μ K hK m hm f hf hac
  haveI : IsMarkovKernel K := hK.2.1
  have hk : ∀ t ∈ Icc a b, K t = ((f t).law : Measure (E n)) := by
    intro t ht
    exact (hK.2.2 ⟨t,ht⟩).trans (by rw [← hf ⟨t,ht⟩])
  have ac := fun ψ hψ hs => momentAC (φ := ψ) hm hk hab hac hψ hs
  obtain ⟨g,hg⟩ := hac
  obtain ⟨hv,hc,_⟩ := metricSpeed_minimal one_le_two hg
  have hl := hc.1
  have hn := hc.2.1
  rw [restrict_Ioo_eq_restrict_Icc] at hv hl hn
  have bound : ∀ p ∈ gradientPairs K,
      MemLp p.1 2 (Measure.compProd (volume.restrict (Icc a b)) K) ∧
      Integrable p.2 (volume.restrict (Icc a b)) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), |p.2 t| ≤ metricSpeed f (Icc a b) t *
        rms (K t) (fun x => p.1 (t,x))) ∧
      |∫ t, p.2 t ∂volume.restrict (Icc a b)| ≤
        rms (volume.restrict (Icc a b)) (metricSpeed f (Icc a b)) *
        rms (Measure.compProd (volume.restrict (Icc a b)) K) p.1 := by
    intro p hp
    obtain ⟨hG,hu,hfr⟩ := pairs hab ac p hp
    have hh : ∀ᵐ t ∂volume.restrict (Icc a b), |p.2 t| ≤ metricSpeed f (Icc a b) t *
        rms (K t) (fun x => p.1 (t,x)) := by
      filter_upwards [hv,hfr] with t ht h
      obtain ⟨ψ,hψ,hs,he,hd⟩ := h
      rw [he]
      exact momentSlope hm hk ht hψ hs hd
    exact ⟨hG,hu,hh,globalBound hl hn hG hu hh⟩
  refine ⟨?_,bound,?_⟩
  · intro ψ hψ hs
    refine ⟨ac ψ hψ hs, ?_⟩
    filter_upwards [hv,aeDiff hab (ac ψ hψ hs)] with t ht hd
    exact momentSlope hm hk ht hψ hs hd
  · intro p hp q hq he
    have h := (bound _ ((gradientPairs K).sub_mem hp hq)).2.2.2
    have hz : rms (Measure.compProd (volume.restrict (Icc a b)) K) (p-q).1 = 0 := by
      unfold rms
      rw [MeasureTheory.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, MeasureTheory.integral_zero, Real.sqrt_zero]
      filter_upwards [he] with z hz
      simp [hz]
    rw [hz, mul_zero, abs_nonpos_iff] at h
    exact sub_eq_zero.mp ((integral_sub (bound p hp).2.1 (bound q hq).2.1).symm.trans h)
end A056.OT.Dynamic
