import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.NormalizedCompactness
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakData
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SphereArea
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction Interval ContDiff

namespace YeChenExp

abbrev FixesSphereMarks := Specs.YeChenExp.NormalizedCompactness.FixesSphereMarks
abbrev SmoothSphereMap := Specs.YeChenExp.NormalizedCompactness.SmoothSphereMap
abbrev HasSphericalLogModulus := Specs.YeChenExp.NormalizedCompactness.HasSphericalLogModulus
abbrev TendstoUniformlyChordal := Specs.YeChenExp.NormalizedCompactness.TendstoUniformlyChordal

private theorem small_log_modulus {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ M / Real.sqrt (Real.log (R / r)) < ε := by
  let a : ℝ := M / ε + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have he : 1 < Real.exp (a ^ 2) := Real.one_lt_exp_iff.mpr (by positivity)
  refine ⟨R / Real.exp (a ^ 2), by positivity, (div_lt_self hR he), ?_⟩
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hR.ne', Real.log_exp,
    Real.sqrt_sq ha.le, div_lt_iff₀ ha]
  dsimp [a]
  have hm : ε * (M / ε) = M := by rw [mul_div_left_comm, div_self hε.ne', mul_one]
  rw [mul_add, hm, mul_one]
  linarith

private theorem inverse_fixesSphereMarks {H : Sphere ≃ₜ Sphere}
    (h : FixesSphereMarks H) : FixesSphereMarks H.symm :=
  ⟨H.symm_apply_eq.mpr h.1.symm, H.symm_apply_eq.mpr h.2.1.symm,
    H.symm_apply_eq.mpr h.2.2.symm⟩

private theorem compactness_of_spherical_modulus {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M) (H : ℕ → (Sphere ≃ₜ Sphere))
    (hfix : ∀ n, FixesSphereMarks (H n))
    (hmod : ∀ n, HasSphericalLogModulus R M (H n) ∧
      HasSphericalLogModulus R M (H n).symm) :
    ∃ (k : ℕ → ℕ) (G : Sphere ≃ₜ Sphere), StrictMono k ∧ FixesSphereMarks G ∧
      TendstoUniformlyChordal (fun n x => H (k n) x) G ∧
      TendstoUniformlyChordal (fun n x => (H (k n)).symm x) G.symm ∧
      HasSphericalLogModulus R M G ∧ HasSphericalLogModulus R M G.symm := by
  obtain ⟨m, htop, hdist, hc, _⟩ := chordal_metric
  let : MetricSpace Sphere := m.replaceTopology htop.symm
  have hd (x y : Sphere) : dist x y = chordal x y := hdist x y
  have : CompactSpace Sphere := by
    change @CompactSpace Sphere (inferInstance : TopologicalSpace Sphere)
    rwa [← htop]
  have equicont (F : ℕ → Sphere → Sphere) (hm : ∀ n, HasSphericalLogModulus R M (F n)) :
      UniformEquicontinuous F := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    obtain ⟨r, hr, hrR, hsmall⟩ := small_log_modulus hR hM hε
    have hr' : 0 < r / Real.sqrt (1 + r ^ 2) := by positivity
    refine ⟨_, hr', ?_⟩
    intro x y hxy n
    rw [hd] at hxy ⊢
    exact (hm n x x y r hr hrR (by change chordal x x < _; rwa [← hd, dist_self]) hxy).trans_lt hsmall
  let B (A : Sphere ≃ₜ Sphere) : Sphere →ᵇ Sphere :=
    BoundedContinuousFunction.mkOfCompact ⟨A, A.continuous⟩
  let F (n : ℕ) := B (H n)
  let J (n : ℕ) := B (H n).symm
  have compact_range (P : ℕ → Sphere →ᵇ Sphere)
      (hP : ∀ n, HasSphericalLogModulus R M (P n)) :
      IsCompact (closure (range P)) := by
    refine BoundedContinuousFunction.arzela_ascoli univ isCompact_univ (range P) (fun _ _ _ => mem_univ _) ?_
    apply UniformEquicontinuous.equicontinuous
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformEquicontinuous_iff.mp (equicont _ hP) ε hε
    refine ⟨δ, hδ, fun x y hxy ⟨b, hb⟩ => ?_⟩
    obtain ⟨n, rfl⟩ := hb
    exact hclose x y hxy n
  have hK := (compact_range F (fun n => (hmod n).1)).prod
    (compact_range J (fun n => (hmod n).2))
  obtain ⟨⟨f, j⟩, _, k, hk, hlim⟩ :=
    hK.tendsto_subseq (x := fun n => (F n, J n))
      (fun n => ⟨subset_closure (mem_range_self n), subset_closure (mem_range_self n)⟩)
  have hf : TendstoUniformly (fun n x => H (k n) x) f atTop :=
    by
      change TendstoUniformly (fun n x => F (k n) x) f atTop
      exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (show Tendsto (fun n => F (k n)) atTop (𝓝 f) from Filter.Tendsto.comp (continuous_fst.continuousAt : Tendsto Prod.fst (𝓝 (f, j)) (𝓝 f)) hlim)
  have hj : TendstoUniformly (fun n x => (H (k n)).symm x) j atTop :=
    by
      change TendstoUniformly (fun n x => J (k n) x) j atTop
      exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (show Tendsto (fun n => J (k n)) atTop (𝓝 j) from Filter.Tendsto.comp (continuous_snd.continuousAt : Tendsto Prod.snd (𝓝 (f, j)) (𝓝 j)) hlim)
  have hleft : Function.LeftInverse j f := fun x => by
    have h : Tendsto (fun _ : ℕ => x) atTop (𝓝 (j (f x))) := by
      simpa only [Homeomorph.symm_apply_apply] using
        hj.tendsto_comp j.continuous.continuousAt (hf.tendsto_at x)
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hright : Function.RightInverse j f := fun x => by
    have h : Tendsto (fun _ : ℕ => x) atTop (𝓝 (f (j x))) := by
      simpa only [Homeomorph.apply_symm_apply] using
        hf.tendsto_comp f.continuous.continuousAt (hj.tendsto_at x)
    exact tendsto_nhds_unique h tendsto_const_nhds
  let G : Sphere ≃ₜ Sphere := ⟨⟨f, j, hleft, hright⟩, f.continuous, j.continuous⟩
  have fixed (x : Sphere) (hx : ∀ n, H n x = x) : G x = x :=
    tendsto_nhds_unique (hf.tendsto_at x) (by simpa only [hx] using tendsto_const_nhds)
  have hG : FixesSphereMarks G :=
    ⟨fixed _ (fun n => (hfix n).1), fixed _ (fun n => (hfix n).2.1),
      fixed _ (fun n => (hfix n).2.2)⟩
  have follows (P : ℕ → Sphere → Sphere) (g : Sphere → Sphere)
      (h : TendstoUniformly P g atTop) : TendstoUniformlyChordal P g := by
    simpa only [TendstoUniformlyChordal,
      Specs.YeChenExp.NormalizedCompactness.TendstoUniformlyChordal, ← hd, dist_comm]
      using Metric.tendstoUniformly_iff.mp h
  have retains (P : ℕ → Sphere → Sphere) (g : Sphere → Sphere)
      (h : TendstoUniformly P g atTop) (hP : ∀ n, HasSphericalLogModulus R M (P n)) :
      HasSphericalLogModulus R M g := by
    intro p x y r hr hrR hx hy
    change chordal (g x) (g y) ≤ _
    rw [← hd]
    exact le_of_tendsto ((h.tendsto_at x).dist (h.tendsto_at y))
      (Eventually.of_forall fun n => (hd _ _).le.trans (hP n p x y r hr hrR hx hy))
  exact ⟨k, G, hk, hG, follows _ _ hf, follows _ _ hj,
    retains _ _ hf (fun n => (hmod (k n)).1), retains _ _ hj (fun n => (hmod (k n)).2)⟩

/-- Logarithmic averaging over a radial interval. -/
private theorem exists_small_circle_energy {r R C : ℝ} {e : ℝ → ℝ}
    (hr : 0 < r) (hrR : r < R)
    (he : IntervalIntegrable (fun t => e t / t) volume r R)
    (hE : (∫ t in r..R, e t / t) ≤ C) :
    ∃ t ∈ Icc r R, e t ≤ (C + 1) / Real.log (R / r) := by
  by_contra! h
  have hl : 0 < Real.log (R / r) := Real.log_pos ((lt_div_iff₀ hr).2 (by simpa))
  let a := (C + 1) / Real.log (R / r)
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume r R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hrR.le]
    exact continuous_id.continuousOn.inv₀ fun t ht => (hr.trans_le ht.1).ne'
  have hmono : (∫ t in r..R, a * t⁻¹) ≤ ∫ t in r..R, e t / t :=
    intervalIntegral.integral_mono_on hrR.le (hi.const_mul a) he
      (fun t ht => by rw [← div_eq_mul_inv]; exact
        div_le_div_of_nonneg_right (h t ht).le (hr.trans_le ht.1).le)
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hr (hr.trans hrR)] at hmono
  have ha : a * Real.log (R / r) = C + 1 := div_mul_cancel₀ _ hl.ne'
  linarith [hmono, ha]

/-- Chord displacement along an arc is controlled by the energy of the whole interval. -/
private theorem arc_displacement {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b s t : ℝ} {γ : ℝ → E} {v : ℝ → ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hγ : Continuous γ) (hd : Differentiable ℝ γ)
    (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x)
    (hvel : ∀ x, ‖deriv γ x‖ ≤ v x) :
    dist (γ s) (γ t) ≤ ∫ x in a..b, v x := by
  have bound (x y : ℝ) (hx : a ≤ x) (hy : y ≤ b) (hxy : x ≤ y) :
      dist (γ y) (γ x) ≤ ∫ z in a..b, v z := by
    rw [dist_eq_norm_sub]
    exact (norm_sub_le_integral_of_norm_deriv_le_of_le hxy hγ.continuousOn
      hd.differentiableOn (.of_forall fun z _ => hvel z) (hv.intervalIntegrable x y)).trans
      (intervalIntegral.integral_mono_interval hx hxy hy
        (.of_forall hv0) (hv.intervalIntegrable a b))
  rcases le_total t s with h | h
  · exact bound t s ht.1 hs.2 h
  · rw [dist_comm]
    exact bound s t hs.1 ht.2 h

private theorem interval_cauchy_schwarz {a b : ℝ} (hab : a ≤ b)
    {v : ℝ → ℝ} (hv : Continuous v) (hv0 : ∀ t, 0 ≤ v t) :
    ∫ t in a..b, v t ≤ Real.sqrt (∫ t in a..b, v t ^ 2) * Real.sqrt (b - a) := by
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hab) hv.norm.continuousOn
  have hv2 : MemLp v (ENNReal.ofReal 2) μ :=
    MemLp.of_bound hv.aestronglyMeasurable ‖v x‖
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y hy => hx hy))
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    (f := v) (g := fun _ => (1 : ℝ))
    (show Real.HolderConjugate 2 2 by norm_num [Real.holderConjugate_iff])
    (.of_forall hv0) (.of_forall fun _ => zero_le_one) hv2 (memLp_const _)
  have hp (z : ℝ) : z ^ (2 : ℝ) = z ^ (2 : ℕ) := Real.rpow_natCast z 2
  simpa only [hp, mul_one, one_pow, ← Real.sqrt_eq_rpow,
    μ, ← intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_const, smul_eq_mul] using h

private theorem circle_displacement {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℂ → E} (hg : ContDiff ℝ 1 g) {c : ℂ} {t : ℝ} (ht : 0 < t)
    {x y : ℂ} (hx : x ∈ Metric.sphere c t) (hy : y ∈ Metric.sphere c t) :
    dist (g x) (g y) ≤
      Real.sqrt (∫ θ in -Real.pi..Real.pi, (t * ‖fderiv ℝ g (circleMap c t θ)‖) ^ 2) *
        Real.sqrt (2 * Real.pi) := by
  let γ := g ∘ circleMap c t
  let v (θ : ℝ) := t * ‖fderiv ℝ g (circleMap c t θ)‖
  have hdiff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hv : Continuous v :=
    continuous_const.mul ((hg.continuous_fderiv (by norm_num)).comp (continuous_circleMap c t)).norm
  have hv0 (θ : ℝ) : 0 ≤ v θ := mul_nonneg ht.le (norm_nonneg _)
  have hvel (θ : ℝ) : ‖deriv γ θ‖ ≤ v θ := by
    rw [((hdiff _).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap c t θ)).deriv]
    have hvnorm : ‖circleMap 0 t θ * Complex.I‖ = t := by
      simp [circleMap, Complex.norm_exp_ofReal_mul_I, abs_of_pos ht]
    exact ((fderiv ℝ g (circleMap c t θ)).le_opNorm _).trans_eq (by
      rw [hvnorm, mul_comm])
  have param {z : ℂ} (hz : z ∈ Metric.sphere c t) :
      circleMap c t (Complex.arg (z - c)) = z := by
    have he : ‖z - c‖ = t := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    rw [circleMap, ← he, Complex.norm_mul_exp_arg_mul_I]
    abel
  have arg_mem (z : ℂ) : Complex.arg (z - c) ∈ Icc (-Real.pi) Real.pi :=
    ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  have hdisp := arc_displacement (arg_mem x) (arg_mem y)
    (hg.continuous.comp (continuous_circleMap c t))
    (hdiff.comp (differentiable_circleMap c t)) hv hv0 hvel
  simp only [Function.comp_apply, param hx, param hy] at hdisp
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hcs := interval_cauchy_schwarz hpi hv hv0
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring] at hcs
  exact hdisp.trans hcs

private theorem annular_energy {F : ℂ → ℝ} (hF : Continuous F) (hF0 : ∀ z, 0 ≤ F z)
    {c : ℂ} {r R C : ℝ} (hr : 0 < r) (hrR : r < R) (hC : 0 ≤ C)
    (hbound : (∫⁻ z : ℂ, ENNReal.ofReal (F z)) ≤ ENNReal.ofReal C) :
    let e (t : ℝ) := ∫ θ in -Real.pi..Real.pi, t ^ 2 * F (circleMap c t θ)
    IntervalIntegrable (fun t => e t / t) volume r R ∧
      (∫ t in r..R, e t / t) ≤ C := by
  let K := Icc r R ×ˢ Icc (-Real.pi) Real.pi
  let P (p : ℝ × ℝ) := p.1 * F (circleMap c p.1 p.2)
  have hpc : Continuous P := by
    unfold P circleMap
    fun_prop
  have hp : IntegrableOn P K :=
    hpc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hp' : Integrable P
      ((volume.restrict (Icc r R)).prod (volume.restrict (Icc (-Real.pi) Real.pi))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have heq (t : ℝ) (ht : t ∈ Icc r R) :
      (∫ θ in -Real.pi..Real.pi, t ^ 2 * F (circleMap c t θ)) / t =
        ∫ θ in -Real.pi..Real.pi, P (t, θ) := by
    simp only [P, intervalIntegral.integral_const_mul]
    have ht0 := (hr.trans_le ht.1).ne'
    field_simp
  have hint : IntervalIntegrable
      (fun t => ∫ θ in -Real.pi..Real.pi, P (t, θ)) volume r R := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hrR.le]
    change Integrable _ (volume.restrict (Icc r R))
    exact hp'.integral_prod_left.congr (.of_forall fun t => by
      simp only [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hπ])
  refine ⟨hint.congr_uIoo ?_, ?_⟩
  · rw [uIoo_of_le hrR.le]
    exact fun t ht => (heq t (Ioo_subset_Icc_self ht)).symm
  have hFubini := integral_prod P hp'
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hFubini
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hπ,
    ← intervalIntegral.integral_of_le hrR.le] at hFubini
  rw [intervalIntegral.integral_congr (f := fun t =>
    (∫ θ in -Real.pi..Real.pi, t ^ 2 * F (circleMap c t θ)) / t)
    (by rwa [uIcc_of_le hrR.le]), ← hFubini]
  have hp0 : 0 ≤ᵐ[volume.restrict K] P := by
    apply (ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).mpr
    exact .of_forall fun p hpK => mul_nonneg (hr.trans_le hpK.1.1).le (hF0 _)
  apply (ENNReal.ofReal_le_ofReal_iff hC).mp
  rw [ofReal_integral_eq_lintegral_ofReal hp hp0]
  have hrect : Ioo r R ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact prod_mono (fun t ht => hr.trans ht.1) Subset.rfl
  have heqRect : (volume : Measure (ℝ × ℝ)).restrict K =
      volume.restrict (Ioo r R ×ˢ Ioo (-Real.pi) Real.pi) := by
    simp only [K, Measure.volume_eq_prod, ← Measure.prod_restrict, restrict_Ioo_eq_restrict_Icc]
  rw [heqRect]
  calc
    (∫⁻ p in Ioo r R ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal (P p)) =
      ∫⁻ p in Ioo r R ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * ENNReal.ofReal (F (c + Complex.polarCoord.symm p)) := by
        apply setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
        intro p hpMem
        dsimp only [P]
        rw [ENNReal.ofReal_mul (hr.trans hpMem.1.1).le]
        simp [circleMap, Complex.exp_mul_I]
    _ ≤ ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 * ENNReal.ofReal (F (c + Complex.polarCoord.symm p)) :=
      lintegral_mono_set hrect
    _ = ∫⁻ z : ℂ, ENNReal.ofReal (F z) := by
      rw [← lintegral_add_left_eq_self (fun z => ENNReal.ofReal (F z)) c]
      exact Complex.lintegral_comp_polarCoord_symm (fun z => ENNReal.ofReal (F (c + z)))
    _ ≤ ENNReal.ofReal C := hbound

@[instance_reducible] private noncomputable def sphericalMetric : MetricSpace Sphere :=
  chordal_metric.choose.replaceTopology chordal_metric.choose_spec.1.symm

section Topology

local instance : MetricSpace Sphere := sphericalMetric

private theorem spherical_dist (x y : Sphere) : dist x y = chordal x y :=
  chordal_metric.choose_spec.2.1 x y

open D12Complex D12Complex.Chordal

private theorem reciprocal_zero_mark :
    reciprocal (sphereFinite 0) = sphereInfty := by
  rw [SphericalDerivative.reciprocal_finite, infinityParametrization_zero]

private theorem rotation_center (z : ℂ) :
    chartRotation z (sphereFinite z) = sphereFinite 0 := by
  rw [← Mobius.spherePair_self z, chartRotation_pair _ _ _ (Or.inr one_ne_zero)]
  have h : star z * z + 1 ≠ 0 := by
    intro hz
    have hr := congrArg Complex.re hz
    simp [Complex.mul_re] at hr
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  simp [Mobius.spherePair, show (starRingEnd ℂ) z * z + 1 ≠ 0 from h]

private theorem exists_spherical_isometry_to_infty (p : Sphere) :
    ∃ T : Sphere ≃ₜ Sphere, Isometry T ∧ T p = sphereInfty := by
  induction p using OnePoint.rec with
  | infty =>
    exact ⟨Homeomorph.refl _, isometry_id, rfl⟩
  | coe z =>
    let f := reciprocal ∘ chartRotation z
    have hf : Isometry f := Isometry.of_dist_eq fun x y => by
      simp only [spherical_dist, f, Function.comp_apply, reciprocal_chordal, chartRotation_chordal]
    have hsurj : Function.Surjective f :=
      reciprocal_bijective.surjective.comp (chartRotation_bijective z).surjective
    let I : Sphere ≃ᵢ Sphere := ⟨Equiv.ofBijective f ⟨hf.injective, hsurj⟩, hf⟩
    refine ⟨I.toHomeomorph, hf, ?_⟩
    change reciprocal (chartRotation z (sphereFinite z)) = sphereInfty
    rw [rotation_center, reciprocal_zero_mark]

/-- The complement of a closed chordal ball is preconnected. -/
private theorem preconnected_outside_spherical_ball (p : Sphere) {s : ℝ} (hs : 0 ≤ s) :
    IsPreconnected {q : Sphere | s < dist p q} := by
  obtain ⟨T, hi, hiP⟩ := exists_spherical_isometry_to_infty p
  have ht : {q : Sphere | s < dist p q} = T ⁻¹' {q : Sphere | s < dist sphereInfty q} := by
    ext q
    change s < dist p q ↔ s < dist sphereInfty (T q)
    rw [← hiP, hi.dist_eq]
  rw [ht, T.isPreconnected_preimage]
  let A := {z : ℂ | s < 1 / weight z}
  have hA : Convex ℝ A := by
    intro x hx y hy a b ha hb hab
    have hw (u v : ℂ) (h : ‖u‖ ≤ ‖v‖) : weight u ≤ weight v := by
      apply Real.sqrt_le_sqrt
      nlinarith [norm_nonneg u, norm_nonneg v]
    have hset {u v : ℂ} (hv : v ∈ A) (h : ‖u‖ ≤ ‖v‖) : u ∈ A :=
      hv.trans_le (one_div_le_one_div_of_le (weight_pos _) (hw _ _ h))
    rcases le_total ‖x‖ ‖y‖ with hl | hl
    · apply hset hy
      calc
        ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
          simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
            using norm_add_le (a • x) (b • y)
        _ ≤ ‖y‖ := by
          calc
            _ ≤ a * ‖y‖ + b * ‖y‖ := add_le_add_left (mul_le_mul_of_nonneg_left hl ha) _
            _ = _ := by rw [← add_mul, hab, one_mul]
    · apply hset hx
      calc
        ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
          simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
            using norm_add_le (a • x) (b • y)
        _ ≤ ‖x‖ := by
          calc
            _ ≤ a * ‖x‖ + b * ‖x‖ := add_le_add_right (mul_le_mul_of_nonneg_left hl hb) _
            _ = _ := by rw [← add_mul, hab, one_mul]
  have he : {q : Sphere | s < dist sphereInfty q} = sphereFinite '' A := by
    ext q
    induction q using OnePoint.rec with
    | infty =>
      simp only [mem_ofPred_eq, sphereInfty, dist_self, not_lt.mpr hs, false_iff]
      rintro ⟨z, _, hz⟩
      exact OnePoint.coe_ne_infty z hz
    | coe z =>
      change s < dist sphereInfty (sphereFinite z) ↔ sphereFinite z ∈ sphereFinite '' A
      rw [dist_comm, spherical_dist]
      change s < 1 / weight z ↔ _
      exact ⟨fun hz => ⟨z, hz, rfl⟩, by
        rintro ⟨w, hw, heq⟩
        obtain rfl := sphereFinite_injective heq
        exact hw⟩
  rw [he]
  exact hA.isPreconnected.image _ continuous_sphereFinite.continuousOn

private theorem outside_small_disk {p a b c : Sphere} {σ R : ℝ}
    (ha : σ ≤ dist a b) (hb : σ ≤ dist a c) (hc : σ ≤ dist b c)
    (hR : 2 * R < σ) :
    ∃ x y : Sphere, x ∈ ({a, b, c} : Set Sphere) ∧ y ∈ ({a, b, c} : Set Sphere) ∧
      R < dist p x ∧ R < dist p y ∧ σ ≤ dist x y := by
  have sep {u v : Sphere} (hd : σ ≤ dist u v) (hu : dist p u ≤ R) : R < dist p v := by
    have ht := dist_triangle u p v
    rw [dist_comm u p] at ht
    linarith
  by_cases hpa : dist p a ≤ R
  · exact ⟨b, c, by simp, by simp, sep ha hpa, sep hb hpa, hc⟩
  by_cases hpb : dist p b ≤ R
  · exact ⟨a, c, by simp, by simp, lt_of_not_ge hpa, sep hc hpb, hb⟩
  exact ⟨a, b, by simp, by simp, lt_of_not_ge hpa, lt_of_not_ge hpb, ha⟩

private theorem boundary_controls_inside {H : Sphere ≃ₜ Sphere}
    {U V K : Set Sphere} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hcover : U ∪ V ∪ K = univ)
    {p : Sphere} {δ : ℝ} (hδ : 0 ≤ δ)
    (hbd : ∀ x ∈ K, dist p (H x) ≤ δ)
    (hout : ∃ x ∈ V, δ < dist p (H x)) :
    ∀ x ∈ U, dist p (H x) ≤ δ := by
  let W := H ⁻¹' {y : Sphere | δ < dist p y}
  have hw : IsPreconnected W :=
    H.isPreconnected_preimage.mpr (preconnected_outside_spherical_ball p hδ)
  have hsub : W ⊆ U ∪ V := by
    intro x hx
    have hx' : x ∈ U ∪ V ∪ K := by rw [hcover]; trivial
    exact hx'.resolve_right fun hxK => (not_lt_of_ge (hbd x hxK)) hx
  obtain ⟨z, hz, hz'⟩ := hout
  have hWV := hw.subset_right_of_subset_union hU hV hUV hsub ⟨z, hz', hz⟩
  intro x hx
  exact le_of_not_gt fun hx' => Set.disjoint_left.mp hUV hx (hWV hx')

end Topology

section Energy

open D12Complex D12Complex.Chordal

private def sphereLift (H : Sphere → Sphere) (c : SphereChart) (z : ℂ) : Euclidean3 :=
  stereographic (H ((sphereChart c).symm z))

private theorem chart_source_fixed (H : Sphere ≃ₜ Sphere) (hfix : FixesSphereMarks H)
    (c : SphereChart) (z : ℂ) :
    H ((sphereChart c).symm z) ∈ (sphereChart c).source := by
  have h (p : Sphere) (hp : H p = p) {q : Sphere} (hq : q ≠ p) : H q ≠ p :=
    fun he => hq (H.injective (he.trans hp.symm))
  have hz := (sphereChart c).map_target (x := z) (by cases c <;> trivial)
  cases c with
  | finite => exact h sphereInfty hfix.2.2 hz
  | reciprocal => exact h (sphereFinite 0) hfix.1 hz

private theorem contDiff_chart_diagonal (H : Sphere ≃ₜ Sphere) (hfix : FixesSphereMarks H)
    (hs : SmoothSphereMap H) (c : SphereChart) :
    ContDiff ℝ ∞ (chartMap H c c) := by
  rw [← contDiffOn_univ]
  refine (hs c c).mono fun z _ => ⟨?_, chart_source_fixed H hfix c z⟩
  cases c <;> trivial

private theorem sphereLift_chart (H : Sphere ≃ₜ Sphere) (hfix : FixesSphereMarks H)
    (c : SphereChart) :
    sphereLift H c = (fun w => stereographic ((sphereChart c).symm w)) ∘ chartMap H c c := by
  funext z
  change _ = stereographic ((sphereChart c).symm
    ((sphereChart c) (H ((sphereChart c).symm z))))
  rw [(sphereChart c).left_inv (chart_source_fixed H hfix c z)]
  rfl

private theorem contDiff_stereographic_chart (c : SphereChart) :
    ContDiff ℝ ∞ (fun z => stereographic ((sphereChart c).symm z)) := by
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  cases c
  · change ContDiff ℝ ∞ finiteStereographic
    apply (contDiff_piLp (p := (2 : ℝ≥0∞))).mpr
    intro i
    fin_cases i <;> dsimp [finiteStereographic]
    all_goals simp only [Complex.sq_norm, Complex.normSq_apply, ← pow_two]
    all_goals fun_prop (disch := (intro z; positivity))
  · change ContDiff ℝ ∞ (fun z => stereographic (infinityParametrization z))
    simp_rw [SphericalDerivative.stereographic_infinityParametrization]
    apply (contDiff_piLp (p := (2 : ℝ≥0∞))).mpr
    intro i
    fin_cases i <;> dsimp
    all_goals simp only [Complex.sq_norm, Complex.normSq_apply, ← pow_two]
    all_goals fun_prop (disch := (intro z; positivity))

private theorem sphereLift_smooth (H : Sphere ≃ₜ Sphere) (hfix : FixesSphereMarks H)
    (hs : SmoothSphereMap H) (c : SphereChart) : ContDiff ℝ ∞ (sphereLift H c) := by
  rw [sphereLift_chart H hfix c]
  exact (contDiff_stereographic_chart c).comp (contDiff_chart_diagonal H hfix hs c)

private theorem opNorm_sq_le_columns {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℂ →L[ℝ] E) : ‖L‖ ^ 2 ≤ 2 * (‖L 1‖ ^ 2 + ‖L Complex.I‖ ^ 2) := by
  have hop : ‖L‖ ≤ ‖L 1‖ + ‖L Complex.I‖ := by
    apply ContinuousLinearMap.opNorm_le_bound L (by positivity)
    intro v
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
    apply (norm_add_le _ _).trans
    simp_rw [norm_smul, Real.norm_eq_abs, add_mul]
    exact add_le_add
      (by simpa only [mul_comm] using
        mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm v) (norm_nonneg (L 1)))
      (by simpa only [mul_comm] using
        mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm v) (norm_nonneg (L Complex.I)))
  nlinarith [sq_nonneg (‖L 1‖ - ‖L Complex.I‖),
    mul_nonneg (sub_nonneg.mpr hop) (show 0 ≤ ‖L 1‖ + ‖L Complex.I‖ + ‖L‖ by positivity)]

private theorem norm_fderiv_stereo (w v : ℂ) :
    ‖fderiv ℝ finiteStereographic w v‖ = 2 * sphericalScale w * ‖v‖ := by
  obtain ⟨V, hd, hn⟩ := SphericalDerivative.stereographic_line_element w v
  have h (t : ℝ) : HasDerivAt (fun t : ℝ => w + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add w
  have hg := (SphericalDerivative.differentiable_finiteStereographic w).hasFDerivAt
  have hg' : HasFDerivAt finiteStereographic (fderiv ℝ finiteStereographic w)
      (w + (0 : ℝ) • v) := by simpa using hg
  change HasDerivAt (finiteStereographic ∘ fun t : ℝ => w + t • v) V 0 at hd
  rw [(hg'.comp_hasDerivAt 0 (h 0)).unique hd, hn]
  simp only [sphericalScale, Specs.YeChenExp.WeakData.sphericalScale]
  ring

private theorem sphereLift_finite_energy_bound (H : Sphere ≃ₜ Sphere)
    (hfix : FixesSphereMarks H) (hs : SmoothSphereMap H) :
    (∫⁻ z : ℂ, ENNReal.ofReal (‖fderiv ℝ (sphereLift H .finite) z‖ ^ 2)) ≤
      8 * smoothSphericalDirichletEnergy H := by
  let f := chartMap H .finite .finite
  let D (z : ℂ) :=
    (sphericalScale (f z) / sphericalScale z) ^ 2 *
      (‖fderiv ℝ f z 1‖ ^ 2 + ‖fderiv ℝ f z Complex.I‖ ^ 2)
  have hf : ContDiff ℝ ∞ f := contDiff_chart_diagonal H hfix hs .finite
  have hscale (z : ℂ) : 0 < sphericalScale z := by
    unfold sphericalScale Specs.YeChenExp.WeakData.sphericalScale
    positivity
  have hd : Continuous D := by
    have hsc : Continuous sphericalScale := by
      unfold sphericalScale Specs.YeChenExp.WeakData.sphericalScale
      exact continuous_const.div (continuous_const.add (continuous_norm.pow 2)) (fun _ => by positivity)
    have hdf := hf.continuous_fderiv (by norm_num)
    have hc := ((hsc.comp hf.continuous).div hsc fun z => (hscale z).ne').pow 2
    exact hc.mul (((hdf.clm_apply continuous_const).norm.pow 2).add
      ((hdf.clm_apply continuous_const).norm.pow 2))
  have hmeasure : smoothSphericalDirichletEnergy H =
      ∫⁻ z : ℂ, ENNReal.ofReal (D z) ∂(planeArea.withDensity sphericalAreaDensity) := by
    let e : ℂ → Sphere := sphereFinite
    have hme : MeasurableEmbedding e := OnePoint.isOpenEmbedding_coe.measurableEmbedding
    unfold smoothSphericalDirichletEnergy Specs.YeChenExp.WeakData.smoothSphericalDirichletEnergy
      Specs.YeChenExp.WeakData.sphericalDirichletEnergy
    change ∫⁻ s in Specs.YeChenExp.Base.finiteChart.source, _ ∂
      (Measure.map e (planeArea.withDensity sphericalAreaDensity)) = _
    rw [hme.restrict_map, hme.lintegral_map]
    have hpre : e ⁻¹' Specs.YeChenExp.Base.finiteChart.source = univ := by
      ext z
      exact iff_of_true (OnePoint.coe_ne_infty z) trivial
    rw [hpre, Measure.restrict_univ]
    apply lintegral_congr
    intro z
    have hz : H (e z) ≠ sphereInfty := chart_source_fixed H hfix .finite z
    simp only [hz, ite_false]
    exact congrArg ENNReal.ofReal (sphericalHilbertSchmidtSq_columns z (f z) _ _)
  have hden : Measurable sphericalAreaDensity := by
    unfold sphericalAreaDensity Specs.YeChenExp.Base.sphericalAreaDensity
    fun_prop
  rw [hmeasure, lintegral_withDensity_eq_lintegral_mul _ hden hd.measurable.ennreal_ofReal,
    ← lintegral_const_mul 8 (hden.mul hd.measurable.ennreal_ofReal)]
  apply lintegral_mono
  intro z
  have hnorm (v : ℂ) : ‖fderiv ℝ (sphereLift H .finite) z v‖ =
        2 * sphericalScale (f z) * ‖fderiv ℝ f z v‖ := by
    rw [sphereLift_chart H hfix .finite]
    change ‖fderiv ℝ (finiteStereographic ∘ f) z v‖ = _
    rw [fderiv_comp z (SphericalDerivative.differentiable_finiteStereographic _)
      (hf.differentiable (by norm_num) z), ContinuousLinearMap.comp_apply, norm_fderiv_stereo]
  have hb := opNorm_sq_le_columns (fderiv ℝ (sphereLift H .finite) z)
  rw [hnorm 1, hnorm Complex.I] at hb
  have hb' : ‖fderiv ℝ (sphereLift H .finite) z‖ ^ 2 ≤ 8 * ((sphericalScale z) ^ 2 * D z) := by
    refine hb.trans_eq ?_
    dsimp [D]
    field_simp [(hscale z).ne']
    ring
  change ENNReal.ofReal (_ ^ 2) ≤
    8 * (ENNReal.ofReal ((sphericalScale z) ^ 2) * ENNReal.ofReal (D z))
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  rw [← (show ENNReal.ofReal 8 = (8 : ℝ≥0∞) by norm_num), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
  exact ENNReal.ofReal_le_ofReal hb'

private theorem sphereLift_reciprocal_energy_bound (H : Sphere ≃ₜ Sphere)
    (hfix : FixesSphereMarks H) (hs : SmoothSphereMap H) :
    (∫⁻ z : ℂ, ENNReal.ofReal (‖fderiv ℝ (sphereLift H .reciprocal) z‖ ^ 2)) ≤
      8 * smoothSphericalDirichletEnergy H := by
  let F := sphereLift H .finite
  let G := sphereLift H .reciprocal
  let U : Set ℂ := {0}ᶜ
  have hU : MeasurableSet U := (measurableSet_singleton _).compl
  have hr : (volume : Measure ℂ).restrict U = volume := by
    rw [Measure.restrict_congr_set (show U =ᵐ[volume] univ from
      (ae_eq_set_compl.mpr (by simp))), Measure.restrict_univ]
  have href : (fun z : ℂ => z⁻¹) '' U = U := by
    ext z
    exact ⟨by rintro ⟨w, hw, rfl⟩; exact inv_ne_zero hw, fun hz =>
      ⟨z⁻¹, inv_ne_zero hz, inv_inv z⟩⟩
  have hi : HolomorphicOn U (fun z : ℂ => z⁻¹) :=
    ⟨isClosed_singleton.isOpen_compl, fun z hz => (hasDerivAt_inv (show z ≠ 0 from hz)).differentiableAt⟩
  have hf := (sphereLift_smooth H hfix hs .finite).differentiable (by norm_num) 
  have hder (z : ℂ) (hz : z ∈ U) :
      ‖fderiv ℝ G z‖ ≤ ‖deriv (fun w : ℂ => w⁻¹) z‖ * ‖fderiv ℝ F z⁻¹‖ := by
    have hInv := hasDerivAt_inv (show z ≠ 0 from hz)
    have hnear : G =ᶠ[𝓝 z] F ∘ fun w : ℂ => w⁻¹ := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hz] with w hw
      change stereographic (H (infinityParametrization w)) = stereographic (H (sphereFinite w⁻¹))
      rw [infinityParametrization_ne_zero w hw]
    rw [hnear.fderiv_eq, fderiv_comp z (hf _) (hInv.hasFDerivAt.restrictScalars ℝ).differentiableAt,
      hInv.deriv, (hInv.hasFDerivAt.restrictScalars ℝ).fderiv]
    -- The differential of a complex scalar map has the same real operator norm.
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (by
      rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton,
        mul_comm])
  calc
    _ = ∫⁻ z in U, ENNReal.ofReal (‖fderiv ℝ G z‖ ^ 2) := by rw [hr]
    _ ≤ ∫⁻ z in U, ENNReal.ofReal (‖deriv (fun w : ℂ => w⁻¹) z‖ ^ 2) *
          ENNReal.ofReal (‖fderiv ℝ F z⁻¹‖ ^ 2) := by
      apply setLIntegral_mono' hU
      intro z hz
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hder z hz) _)
    _ = ∫⁻ z in U, ENNReal.ofReal (‖fderiv ℝ F z‖ ^ 2) := by
      have he := conformal_change U U (fun z : ℂ => z⁻¹) hi Subset.rfl hU.nullMeasurableSet
        (fun _ _ _ _ h => inv_injective h) (fun z => ENNReal.ofReal (‖fderiv ℝ F z‖ ^ 2))
      rw [href] at he
      exact he.symm
    _ ≤ _ := by
      rw [hr]
      exact sphereLift_finite_energy_bound H hfix hs

end Energy

section Modulus

local instance : MetricSpace Sphere := sphericalMetric

open D12Complex D12Complex.Chordal

private def sphereParam (c : SphereChart) : ℂ → Sphere := (sphereChart c).symm

private def reciprocalHomeomorph : Sphere ≃ₜ Sphere :=
  let I : Sphere ≃ᵢ Sphere :=
    ⟨Equiv.ofBijective reciprocal reciprocal_bijective,
      Isometry.of_dist_eq (f := reciprocal) (fun x y => by
        simpa only [spherical_dist] using reciprocal_chordal x y)⟩
  I.toHomeomorph

private theorem sphereParam_reciprocal :
    sphereParam .reciprocal = reciprocalHomeomorph ∘ sphereFinite := by
  funext z
  exact (SphericalDerivative.reciprocal_finite z).symm

private theorem sphereParam_properties (c : SphereChart) :
    Continuous (sphereParam c) ∧ IsOpenMap (sphereParam c) ∧ Function.Injective (sphereParam c) := by
  cases c
  · exact ⟨continuous_sphereFinite, OnePoint.isOpenEmbedding_coe.isOpenMap, sphereFinite_injective⟩
  · rw [sphereParam_reciprocal]
    exact ⟨reciprocalHomeomorph.continuous.comp continuous_sphereFinite,
      reciprocalHomeomorph.isOpenMap.comp OnePoint.isOpenEmbedding_coe.isOpenMap,
      reciprocalHomeomorph.injective.comp sphereFinite_injective⟩

private theorem param_dist (c : SphereChart) (z w : ℂ) :
    dist (sphereParam c z) (sphereParam c w) = ‖z - w‖ / (weight z * weight w) := by
  rw [spherical_dist]
  cases c
  · rfl
  · rw [sphereParam_reciprocal]
    exact reciprocal_chordal (sphereFinite z) (sphereFinite w)

private theorem one_le_weight (z : ℂ) : 1 ≤ weight z := by
  nlinarith [weight_pos z, weight_sq z, sq_nonneg ‖z‖]

private theorem weight_le_one_add_norm (z : ℂ) : weight z ≤ 1 + ‖z‖ := by
  have hn := norm_nonneg z
  have hp := weight_pos z
  have hs := weight_sq z
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < weight z + (1 + ‖z‖) by positivity)]

private theorem param_nonexpanding (c : SphereChart) (z w : ℂ) :
    dist (sphereParam c z) (sphereParam c w) ≤ dist z w := by
  rw [param_dist, dist_eq_norm]
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (one_le_weight _) (one_le_weight _))

private theorem exists_chart_with_small_center (p : Sphere) :
    ∃ (c : SphereChart) (z : ℂ), ‖z‖ ≤ 1 ∧ sphereParam c z = p := by
  induction p using OnePoint.rec with
  | infty => exact ⟨.reciprocal, 0, by simp, infinityParametrization_zero⟩
  | coe z =>
    by_cases hz : ‖z‖ ≤ 1
    · exact ⟨.finite, z, hz, rfl⟩
    · have hbig : 1 < ‖z‖ := lt_of_not_ge hz
      have hne : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hbig)
      refine ⟨.reciprocal, z⁻¹, ?_, ?_⟩
      · rw [norm_inv]
        exact inv_le_one_of_one_le₀ hbig.le
      · change infinityParametrization z⁻¹ = sphereFinite z
        rw [infinityParametrization_ne_zero _ (inv_ne_zero hne), inv_inv]

private theorem chart_ball_comparison_finite {z : ℂ} (hz : ‖z‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 4) (x : Sphere)
    (hx : dist (sphereFinite z) x < r) :
    x ∈ sphereFinite '' Metric.ball z (8 * r) := by
  have hwz : weight z ≤ 2 := (weight_le_one_add_norm z).trans (by linarith)
  induction x using OnePoint.rec with
  | infty =>
    rw [spherical_dist] at hx
    change 1 / weight z < r at hx
    have := one_div_le_one_div_of_le (weight_pos z) hwz
    linarith
  | coe w =>
    refine ⟨w, ?_, rfl⟩
    have hd : ‖z - w‖ = ‖w - z‖ := norm_sub_rev _ _
    change dist (sphereParam .finite z) (sphereParam .finite w) < r at hx
    rw [param_dist, hd, div_lt_iff₀ (mul_pos (weight_pos z) (weight_pos w))] at hx
    have htt := norm_add_le (w - z) z
    rw [sub_add_cancel] at htt
    have hww : weight w ≤ 2 + ‖w - z‖ :=
      (weight_le_one_add_norm w).trans (by linarith)
    have hm := mul_le_mul hwz hww (weight_pos _).le (by norm_num : (0 : ℝ) ≤ 2)
    have hmul := mul_le_mul_of_nonneg_left hm hr.le
    have hquarter := mul_le_mul_of_nonneg_right hr'.le (norm_nonneg (w - z))
    rw [Metric.mem_ball, dist_eq_norm]
    nlinarith

private theorem chart_ball_comparison (c : SphereChart) {z : ℂ} (hz : ‖z‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 4) (x : Sphere)
    (hx : dist (sphereParam c z) x < r) :
    x ∈ sphereParam c '' Metric.ball z (8 * r) := by
  cases c
  · exact chart_ball_comparison_finite hz hr hr' x hx
  · have hrec : Isometry reciprocalHomeomorph :=
      Isometry.of_dist_eq (f := reciprocal) (fun x y => by
        simpa only [spherical_dist] using reciprocal_chordal x y)
    obtain ⟨u, hu⟩ := reciprocalHomeomorph.surjective x
    subst x
    rw [sphereParam_reciprocal, Function.comp_apply, hrec.dist_eq] at hx
    obtain ⟨v, hv, hve⟩ := chart_ball_comparison_finite hz hr hr' u hx
    refine ⟨v, hv, ?_⟩
    rw [sphereParam_reciprocal, Function.comp_apply, hve]

private theorem spherical_dist_le_one (x y : Sphere) : dist x y ≤ 1 := by
  have hx := stereographic_mem_sphere x
  have hy := stereographic_mem_sphere y
  rw [Metric.mem_sphere] at hx hy
  rw [spherical_dist]
  change Chordal.chordal x y ≤ 1
  rw [chordal_half_chord]
  linarith [dist_triangle (stereographic x) 0 (stereographic y),
    dist_comm (stereographic y) 0]

private theorem marks_separated :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧
      σ ≤ dist (sphereFinite 0) (sphereFinite normalizationMark) ∧
      σ ≤ dist (sphereFinite 0) sphereInfty ∧
      σ ≤ dist (sphereFinite normalizationMark) sphereInfty := by
  let a := sphereFinite 0
  let b := sphereFinite normalizationMark
  let c := sphereInfty
  have hab : a ≠ b := by
    intro h
    have hz : 0 = normalizationMark := sphereFinite_injective h
    have hi := congrArg Complex.im hz
    simp [normalizationMark, Specs.YeChenExp.WeakData.normalizationMark, Complex.mul_im] at hi
  have hac : a ≠ c := OnePoint.coe_ne_infty _
  have hbc : b ≠ c := OnePoint.coe_ne_infty _
  let σ := min (dist a b) (min (dist a c) (dist b c))
  have hσa : σ ≤ dist a b := min_le_left _ _
  have hσb : σ ≤ dist a c := (min_le_right _ _).trans (min_le_left _ _)
  have hσc : σ ≤ dist b c := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨σ, lt_min (dist_pos.mpr hab) (lt_min (dist_pos.mpr hac) (dist_pos.mpr hbc)),
    hσa.trans (spherical_dist_le_one _ _), hσa, hσb, hσc⟩

private theorem image_chart_ball_bound (H : Sphere ≃ₜ Sphere) (hfix : FixesSphereMarks H)
    (c : SphereChart) (z : ℂ) {σ t δ : ℝ}
    (hsep : σ ≤ dist (sphereFinite 0) (sphereFinite normalizationMark) ∧
      σ ≤ dist (sphereFinite 0) sphereInfty ∧ σ ≤ dist (sphereFinite normalizationMark) sphereInfty)
    (ht : 0 < t) (htσ : 2 * t < σ) (hδ : 0 ≤ δ) (hδσ : 2 * δ < σ)
    (hbdy : ∀ u ∈ Metric.sphere z t, ∀ v ∈ Metric.sphere z t,
      dist (H (sphereParam c u)) (H (sphereParam c v)) ≤ δ) :
    ∀ x ∈ sphereParam c '' Metric.ball z t, ∀ y ∈ sphereParam c '' Metric.ball z t,
      dist (H x) (H y) ≤ 2 * δ := by
  let e := sphereParam c
  let U := e '' Metric.ball z t
  let V := (e '' Metric.closedBall z t)ᶜ
  let K := e '' Metric.sphere z t
  obtain ⟨hec, heo, _⟩ := sphereParam_properties c
  have hU : IsOpen U := heo _ Metric.isOpen_ball
  have hV : IsOpen V := ((isCompact_closedBall z t).image hec).isClosed.isOpen_compl
  have hUV : Disjoint U V := disjoint_compl_right.mono_left (image_mono Metric.ball_subset_closedBall)
  have hcover : U ∪ V ∪ K = univ := by
    rw [union_right_comm]
    change (e '' Metric.ball z t ∪ e '' Metric.sphere z t) ∪ _ = _
    rw [← image_union, Metric.ball_union_sphere, union_compl_self]
  let u₀ := circleMap z t 0
  have hu₀ : u₀ ∈ Metric.sphere z t := by
    rw [← abs_of_pos ht, ← range_circleMap]
    exact mem_range_self 0
  let p := H (e u₀)
  have hbd : ∀ x ∈ K, dist p (H x) ≤ δ := by
    rintro _ ⟨u, hu, rfl⟩
    exact hbdy u₀ hu₀ u hu
  have hdisj {x : Sphere} (hx : t < dist (e z) x) : x ∈ V := by
    rintro ⟨w, hw, rfl⟩
    apply not_lt_of_ge _ hx
    have hn := param_nonexpanding c z w
    rw [dist_comm z w] at hn
    exact hn.trans hw
  obtain ⟨x, y, hx, hy, hxout, hyout, hxy⟩ :=
    outside_small_disk hsep.1 hsep.2.1 hsep.2.2 (p := e z) htσ
  have hfixed {q : Sphere} (hq : q ∈ ({sphereFinite 0, sphereFinite normalizationMark, sphereInfty} : Set Sphere)) :
      H q = q := by
    rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hq :
      q = sphereFinite 0 ∨ q = sphereFinite normalizationMark ∨ q = sphereInfty)
      with rfl | rfl | rfl
    · exact hfix.1
    · exact hfix.2.1
    · exact hfix.2.2
  have hout : ∃ x ∈ V, δ < dist p (H x) := by
    by_cases hp : dist p x ≤ δ
    · refine ⟨y, hdisj hyout, ?_⟩
      rw [hfixed hy]
      have htri := dist_triangle x p y
      rw [dist_comm x p] at htri
      linarith
    · refine ⟨x, hdisj hxout, ?_⟩
      rwa [hfixed hx, ← not_le]
  have hball := boundary_controls_inside hU hV hUV hcover hδ hbd hout
  intro x hx y hy
  have htri := dist_triangle (H x) p (H y)
  rw [dist_comm (H x) p] at htri
  linarith [hball x hx, hball y hy]

theorem normalized_spherical_modulus :
    Specs.YeChenExp.NormalizedCompactness.normalized_spherical_modulus_type := by
  intro C
  obtain ⟨σ, hσ, hσ1, hsep⟩ := marks_separated
  let R : ℝ := σ / 32
  let D : ℝ := 8 * C
  let A : ℝ := Real.sqrt ((D + 1) * (2 * Real.pi))
  have hR : 0 < R := by dsimp [R]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨R, (1 + 1 / σ) * A, hR, by positivity, ?_⟩
  intro H hfix hs hE p x y r hr hrR hx hy
  change chordal (H x) (H y) ≤ _
  rw [← spherical_dist]
  have hr' : r < 1 / 4 := by dsimp [R] at hrR; linarith
  have hl : 0 < Real.log (R / r) :=
    Real.log_pos ((lt_div_iff₀ hr).mpr (by simpa))
  have hroot : 0 < Real.sqrt (Real.log (R / r)) := Real.sqrt_pos.mpr hl
  have hradius : r / Real.sqrt (1 + r ^ 2) ≤ r := by
    apply div_le_self hr.le
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg r])
  obtain ⟨c, z, hz, hp⟩ := exists_chart_with_small_center p
  have hmem (q : Sphere) (hq : Specs.YeChenExp.Base.chordal p q <
      r / Real.sqrt (1 + r ^ 2)) : q ∈ sphereParam c '' Metric.ball z (8 * r) := by
    apply chart_ball_comparison c hz hr hr'
    rw [hp, spherical_dist]
    exact hq.trans_le hradius
  let g := sphereLift H c
  have hg : ContDiff ℝ 1 g := (sphereLift_smooth H hfix hs c).of_le (by norm_num)
  have hgE : (∫⁻ w : ℂ, ENNReal.ofReal (‖fderiv ℝ g w‖ ^ 2)) ≤ ENNReal.ofReal D := by
    have hbound : (∫⁻ w : ℂ, ENNReal.ofReal (‖fderiv ℝ g w‖ ^ 2)) ≤
        8 * smoothSphericalDirichletEnergy H := by
      cases c
      · exact sphereLift_finite_energy_bound H hfix hs
      · exact sphereLift_reciprocal_energy_bound H hfix hs
    refine hbound.trans ?_
    have hcast : ENNReal.ofReal D = 8 * (C : ℝ≥0∞) := by
      simp [D, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
    rw [hcast]
    exact mul_le_mul_of_nonneg_left hE zero_le
  let e (t : ℝ) := ∫ θ in -Real.pi..Real.pi, t ^ 2 * ‖fderiv ℝ g (circleMap z t θ)‖ ^ 2
  obtain ⟨hei, he⟩ := annular_energy (c := z) (r := 8 * r) (R := 8 * R)
    ((hg.continuous_fderiv (by norm_num)).norm.pow 2) (fun _ => sq_nonneg _)
    (by positivity) (by linarith) hD hgE
  obtain ⟨t, ht, hte⟩ := exists_small_circle_energy (e := e)
    (by positivity : 0 < 8 * r) (by linarith : 8 * r < 8 * R) hei he
  have ht0 : 0 < t := (show 0 < 8 * r by positivity).trans_le ht.1
  have htσ : 2 * t < σ := by
    have h := ht.2
    dsimp [R] at h
    linarith
  rw [mul_div_mul_left _ _ (by norm_num : (8 : ℝ) ≠ 0)] at hte
  let B : ℝ := A / Real.sqrt (Real.log (R / r))
  have hB : 0 < B := div_pos hA hroot
  have hbdy (u : ℂ) (hu : u ∈ Metric.sphere z t)
      (v : ℂ) (hv : v ∈ Metric.sphere z t) :
      dist (H (sphereParam c u)) (H (sphereParam c v)) ≤ B / 2 := by
    rw [spherical_dist]
    change Chordal.chordal _ _ ≤ _
    rw [chordal_half_chord]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    change dist (g u) (g v) ≤ B
    have hdisp : dist (g u) (g v) ≤ Real.sqrt (e t) * Real.sqrt (2 * Real.pi) := by
      simpa only [e, mul_pow] using circle_displacement hg ht0 hu hv
    refine hdisp.trans ?_
    have hb := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hte) (Real.sqrt_nonneg (2 * Real.pi))
    refine hb.trans_eq ?_
    unfold B A
    rw [Real.sqrt_div (by positivity : 0 ≤ D + 1), div_mul_eq_mul_div,
      ← Real.sqrt_mul (by positivity : 0 ≤ D + 1)]
  have hmem' (q : Sphere) (hq : q ∈ sphereParam c '' Metric.ball z (8 * r)) :
      q ∈ sphereParam c '' Metric.ball z t :=
    image_mono (Metric.ball_subset_ball ht.1) hq
  change dist (H x) (H y) ≤ (1 + 1 / σ) * A / Real.sqrt (Real.log (R / r))
  rw [mul_div_assoc]
  change dist (H x) (H y) ≤ (1 + 1 / σ) * B
  have hfac : B ≤ (1 + 1 / σ) * B := by
    have hf : (1 : ℝ) ≤ 1 + 1 / σ := le_add_of_nonneg_right (by positivity)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hf hB.le
  by_cases hsmall : B < σ
  · have hsmall' : 2 * (B / 2) < σ := by linarith
    have hb := image_chart_ball_bound H hfix c z hsep ht0 htσ
      (show 0 ≤ B / 2 by positivity) hsmall' hbdy x (hmem' x (hmem x hx)) y (hmem' y (hmem y hy))
    exact (hb.trans_eq (by ring)).trans hfac
  · have hbig : σ ≤ B := le_of_not_gt hsmall
    have hone : 1 ≤ (1 / σ) * B := by
      have h := mul_le_mul_of_nonneg_left hbig (show 0 ≤ 1 / σ by positivity)
      rwa [one_div_mul_cancel hσ.ne'] at h
    exact (spherical_dist_le_one _ _).trans (hone.trans (by rw [add_mul, one_mul]; linarith))

end Modulus

theorem normalized_spherical_compactness :
    Specs.YeChenExp.NormalizedCompactness.normalized_spherical_compactness_type := by
  intro C
  obtain ⟨R, M, hR, hM, hmod⟩ := normalized_spherical_modulus C
  refine ⟨R, M, hR, hM, ?_⟩
  intro H hfix hdiff hE
  have hb n : HasSphericalLogModulus R M (H n) ∧
      HasSphericalLogModulus R M (H n).symm :=
    ⟨hmod (H n) (hfix n) (hdiff n).1 (hE n).1,
      hmod (H n).symm (inverse_fixesSphereMarks (hfix n)) (hdiff n).2 (hE n).2⟩
  exact ⟨hb, compactness_of_spherical_modulus hR hM H hfix hb⟩

end YeChenExp
