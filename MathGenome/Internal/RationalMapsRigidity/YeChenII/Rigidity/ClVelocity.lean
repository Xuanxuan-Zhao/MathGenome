import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClVelocity
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSection
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Moving
import Mathlib.Analysis.Complex.LocallyUniformLimit

noncomputable section

open Set Filter Metric D12Complex
open scoped Topology

namespace YeChenII

open DiskSpec (S)
open ClVelocitySpec (motionVelocity_continuous_type normalizedMotionVelocity_type)

abbrev DiskMotion := ClVelocitySpec.DiskMotion
abbrev motionVelocity := ClVelocitySpec.motionVelocity
abbrev chartPole := ClVelocitySpec.chartPole

open private coordinate_open coordinate_inverse_continuous coordinate_target
  degreeCoordinate_source from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSection
open private sphereChart_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Mobius

private theorem zero_mem_parameter {r : ℝ} {h : ℂ → S → S} (hh : DiskMotion r h) :
    (0 : ℂ) ∈ ball 0 r := mem_ball_self hh.1

private theorem chart_inverse_mem (c : SphereCoordinate) (z : ℂ) :
    (sphereCoordinate c).symm z ∈ (sphereCoordinate c).source :=
  (sphereCoordinate c).map_target (coordinate_target c z)

private theorem chart_trajectory_diff {F : ℂ → S} {t : ℂ}
    (hF : PlaneSphereHolomorphicAt F t) {c : SphereCoordinate}
    (hc : F t ∈ (sphereCoordinate c).source) :
    DifferentiableAt ℂ (fun s => sphereCoordinate c (F s)) t :=
  ((planeSphereHolomorphicAt_iff_chart F t c hc).mp hF).2.differentiableAt

private theorem velocity_hasDerivAt {r : ℝ} {h : ℂ → S → S} (hh : DiskMotion r h)
    {p : S} {c : SphereCoordinate} (hp : p ∈ (sphereCoordinate c).source) :
    HasDerivAt (fun t => sphereCoordinate c (h t p))
      (sectionValueIn id c (motionVelocity h) p) 0 := by
  have hg := (hh.2.2.2.2 p).2 0 (zero_mem_parameter hh)
  have hbase : h 0 p = p := congrFun hh.2.2.2.1 p
  have hp' : h 0 p ∈ (sphereCoordinate c).source := by rwa [hbase]
  have heq := familyDerivative_in h 0 p c hg hp'
  have hvel : familyDerivative h 0 p = motionVelocity h p := by
    simp [ClSectionSpec.familyDerivative, ClVelocitySpec.motionVelocity, hbase]
  have hv : sectionValueIn (h 0) c (familyDerivative h 0) p =
      sectionValueIn id c (motionVelocity h) p := by
    simp [ClSectionSpec.sectionValueIn, hbase, hvel]
  exact (chart_trajectory_diff hg hp').hasDerivAt.congr_deriv (hv.symm.trans heq).symm

private theorem joint_chart_neighborhood {r : ℝ} {h : ℂ → S → S} (hh : DiskMotion r h)
    (c : SphereCoordinate) (z : ℂ) :
    ∃ a > 0, ∃ b > 0, a < r ∧
      ∀ t ∈ Metric.closedBall (0 : ℂ) a, ∀ w ∈ Metric.closedBall z b,
        h t ((sphereCoordinate c).symm w) ∈ (sphereCoordinate c).source := by
  let F := fun v : ℂ × ℂ => h v.1 ((sphereCoordinate c).symm v.2)
  have hcont := hh.2.1.comp (continuous_fst.prodMk
    ((coordinate_inverse_continuous c).comp continuous_snd)).continuousOn
    (show MapsTo (fun v : ℂ × ℂ => (v.1, (sphereCoordinate c).symm v.2))
      (Metric.ball (0 : ℂ) r ×ˢ (univ : Set ℂ)) (Metric.ball 0 r ×ˢ univ) from
        fun _ hv => ⟨hv.1, mem_univ _⟩)
  have hmem : ((0 : ℂ), z) ∈ Metric.ball (0 : ℂ) r ×ˢ (univ : Set ℂ) :=
    ⟨zero_mem_parameter hh, mem_univ _⟩
  have hF : ContinuousAt F (0, z) :=
    (hcont _ hmem).continuousAt ((isOpen_ball.prod isOpen_univ).mem_nhds hmem)
  have hz : F (0,z) ∈ (sphereCoordinate c).source := by
    change h 0 ((sphereCoordinate c).symm z) ∈ _
    rw [hh.2.2.2.1]
    exact chart_inverse_mem c z
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp
    (hF ((coordinate_open c).mem_nhds hz))
  obtain ⟨a, ha, haU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨b, hb, hbV⟩ := Metric.mem_nhds_iff.mp hV
  have hr := hh.1
  refine ⟨min a r / 2, by positivity, b / 2, by positivity, ?_, ?_⟩
  · have := min_le_right a r
    linarith [hh.1]
  · intro t ht w hw
    have htU : t ∈ U := haU (closedBall_subset_ball (show min a r / 2 < a by
      linarith [min_le_left a r]) ht)
    have hwV : w ∈ V := hbV (closedBall_subset_ball (show b / 2 < b by linarith) hw)
    exact hUV (mk_mem_prod htU hwV)

theorem motionVelocity_continuous : motionVelocity_continuous_type := by
  intro r h hh c
  refine ⟨?_, fun p hp => velocity_hasDerivAt hh hp⟩
  let F := fun w t => sphereCoordinate c (h t ((sphereCoordinate c).symm w))
  have hvel (w : ℂ) : sectionIn id c c (motionVelocity h) w = deriv (F w) 0 :=
    (velocity_hasDerivAt hh (chart_inverse_mem c w)).deriv.symm
  change Continuous (sectionIn id c c (motionVelocity h))
  rw [show sectionIn id c c (motionVelocity h) = (fun w => deriv (F w) 0) from funext hvel]
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨a, ha, b, hb, har, hsource⟩ := joint_chart_neighborhood hh c z
  let G := fun v : ℂ × ℂ => F v.2 v.1
  have hGc : ContinuousOn G (closedBall 0 a ×ˢ closedBall z b) := by
    refine (sphereChart_continuous c).comp (hh.2.1.comp
      (continuous_fst.prodMk ((coordinate_inverse_continuous c).comp continuous_snd)).continuousOn ?_) ?_
    · intro v hv
      exact ⟨(closedBall_subset_ball har) hv.1, mem_univ _⟩
    · intro v hv
      exact hsource v.1 hv.1 v.2 hv.2
  have hUni := Metric.uniformContinuousOn_iff.mp
    (((isCompact_closedBall (0 : ℂ) a).prod (isCompact_closedBall z b)).uniformContinuousOn_of_continuous hGc)
  have hdiff (w : ℂ) (hw : w ∈ closedBall z b) : DifferentiableOn ℂ (F w) (ball 0 a) := by
    intro t ht
    have ht' := ball_subset_closedBall ht
    exact (chart_trajectory_diff ((hh.2.2.2.2 _).2 _ ((closedBall_subset_ball har) ht'))
      (hsource _ ht' _ hw)).differentiableWithinAt
  have hC (w : ℂ) (hw : w ∈ closedBall z b) :
      Complex.cderiv (a / 2) (F w) 0 = deriv (F w) 0 :=
    Complex.cderiv_eq_deriv isOpen_ball (hdiff w hw) (by positivity)
      (closedBall_subset_ball (by linarith))
  have hz := mem_closedBall_self (le_of_lt hb) (x := z)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hU⟩ := hUni (ε * (a / 2)) (by positivity)
  filter_upwards [ball_mem_nhds z (lt_min hb hδ)] with w hw
  have hw' : w ∈ closedBall z b := ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hw)
  have hsd : sphere (0 : ℂ) (a / 2) ⊆ ball 0 a :=
    sphere_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  have hnear (t : ℂ) (ht : t ∈ sphere 0 (a / 2)) : ‖F w t - F z t‖ < ε * (a / 2) := by
    have ht' := ball_subset_closedBall (hsd ht)
    have hh' := hU (t,w) ⟨ht',hw'⟩ (t,z) ⟨ht',hz⟩ (by
      simpa [Prod.dist_eq, dist_self, max_lt_iff, hδ] using
        (lt_of_lt_of_le (mem_ball.mp hw) (min_le_right b δ)))
    simpa [dist_eq_norm, G] using hh'
  have hd := Complex.norm_cderiv_sub_lt (show 0 < a / 2 by positivity) hnear
    ((hdiff w hw').continuousOn.mono hsd) ((hdiff z hz).continuousOn.mono hsd)
  rw [hC w hw', hC z hz, mul_div_cancel_right₀ _ (by positivity : a / 2 ≠ 0)] at hd
  simpa [dist_eq_norm] using hd


open private standardTriple from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Moving

private theorem chart_source_iff (c : SphereCoordinate) (p : S) :
    p ∈ (sphereCoordinate c).source ↔ p ≠ chartPole c := by
  cases c <;> rfl

private theorem chart_right_inv (c : SphereCoordinate) (z : ℂ) :
    sphereCoordinate c ((sphereCoordinate c).symm z) = z :=
  (sphereCoordinate c).right_inv (coordinate_target c z)

private theorem sphereFinite_holomorphic {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    PlaneSphereHolomorphicOn U (fun t => DiskSpec.sphereFinite (f t)) := by
  refine ⟨hU, fun t ht => ?_⟩
  apply (planeSphereHolomorphicAt_iff_chart (fun s => DiskSpec.sphereFinite (f s)) t .finite
    (OnePoint.coe_ne_infty (f t))).mpr
  refine ⟨continuous_sphereFinite.continuousAt.comp
    (hf.differentiableAt (hU.mem_nhds ht)).continuousAt, ?_⟩
  have he : (fun s => sphereCoordinate .finite (DiskSpec.sphereFinite (f s))) = f :=
    funext fun s => chart_right_inv .finite (f s)
  rw [he, holomorphicGermAt_iff_eventually]
  filter_upwards [hU.mem_nhds ht] with s hs using hf.differentiableAt (hU.mem_nhds hs)

private theorem finite_deriv_bound {r : ℝ} (hr : 0 < r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Q : ℂ → ℂ, DifferentiableOn ℂ Q (ball 0 r) →
      (∀ t ∈ ball (0 : ℂ) r, Q t ≠ 0 ∧ Q t ≠ 1) →
      ‖Q 0‖ ≤ 4 → ‖deriv Q 0‖ ≤ 17 * B := by
  let U : Set ℂ := ball 0 r
  have hU : IsOpen U := isOpen_ball
  have h0 : (0 : ℂ) ∈ U := mem_ball_self hr
  have hn := holomorphicOmissions (fun _ => standardTriple) hU
    (planeSphereHolomorphicOn_const _ _ hU) (planeSphereHolomorphicOn_const _ _ hU)
    (planeSphereHolomorphicOn_const _ _ hU)
  obtain ⟨B, hB⟩ := hn.2 {0} isCompact_singleton (singleton_subset_iff.mpr h0)
  refine ⟨max 0 B, le_max_left _ _, fun Q hQ ho hnorm => ?_⟩
  let F : ℂ → S := fun t => DiskSpec.sphereFinite (Q t)
  have hF := sphereFinite_holomorphic hU hQ
  have hm : F ∈ {f | PlaneSphereHolomorphicOn U f ∧
      MovingSpec.OmitsTriple U f (fun _ => standardTriple)} := by
    refine ⟨hF, fun t ht => ?_⟩
    exact ⟨fun e => (ho t ht).1 (OnePoint.coe_injective e),
      fun e => (ho t ht).2 (OnePoint.coe_injective e), OnePoint.coe_ne_infty _⟩
  have hb := (hB F hm 0 (mem_singleton _)).trans (le_max_right 0 B)
  have hformula := Germs.derivative_norm_in_charts (M := .plane) (N := .sphere)
    () .finite hF h0 (mem_univ _) (show F 0 ∈ (sphereCoordinate .finite).source from
      OnePoint.coe_ne_infty _)
  have hcoord : GermSpec.coordinateMap (M := .plane) (N := .sphere) () .finite F = Q :=
    funext fun t => chart_right_inv .finite (Q t)
  change GermSpec.derivativeNorm (M := .plane) (N := .sphere) F 0 =
    ‖deriv (GermSpec.coordinateMap (M := .plane) (N := .sphere) () .finite F) 0‖ *
      (1 + ‖Q 0‖ ^ 2)⁻¹ / 1 at hformula
  rw [hcoord, div_one] at hformula
  rw [hformula, ← div_eq_mul_inv] at hb
  have hpos : 0 < 1 + ‖Q 0‖ ^ 2 := by positivity
  have hsize : 1 + ‖Q 0‖ ^ 2 ≤ 17 := by nlinarith [norm_nonneg (Q 0)]
  exact ((div_le_iff₀ hpos).mp hb).trans (by
    rw [mul_comm 17]
    exact mul_le_mul_of_nonneg_left hsize (le_max_left _ _))

private theorem normalized_velocity_bound {r : ℝ} {H : ℂ → S → S}
    (hh : DiskMotion r H) (c : SphereCoordinate)
    (hfix : ∀ t ∈ ball (0 : ℂ) r, H t (chartPole c) = chartPole c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y z : ℂ, x ≠ y → x ≠ z → y ≠ z →
      (1 : ℝ) / 4 ≤ ‖(y - x) / (z - x)‖ → ‖(y - x) / (z - x)‖ ≤ 4 →
      let V := sectionIn id c c (motionVelocity H)
      ‖(V y - V x) / (y - x) - (V z - V x) / (z - x)‖ ≤ C := by
  obtain ⟨B, hB, hbound⟩ := finite_deriv_bound hh.1
  refine ⟨4 * (17 * B), by positivity, ?_⟩
  intro x y z hxy hxz hyz hl hu V
  let P := fun w t => sphereCoordinate c (H t ((sphereCoordinate c).symm w))
  have hs (w : ℂ) (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) :
      H t ((sphereCoordinate c).symm w) ∈ (sphereCoordinate c).source := by
    rw [chart_source_iff]
    intro he
    have hwp := hh.2.2.1 t ht (he.trans (hfix t ht).symm)
    exact ((chart_source_iff c _).mp (chart_inverse_mem c w)) hwp
  have hpd (w : ℂ) : DifferentiableOn ℂ (P w) (ball 0 r) :=
    fun t ht => (chart_trajectory_diff ((hh.2.2.2.2 _).2 t ht) (hs w t ht)).differentiableWithinAt
  have hinj (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) : Function.Injective (fun w => P w t) := by
    intro u v he
    have h1 := (sphereCoordinate c).injOn (hs u t ht) (hs v t ht) he
    have h2 := hh.2.2.1 t ht h1
    exact (sphereCoordinate c).symm.injOn (coordinate_target c u) (coordinate_target c v) h2
  let Q := fun t => (P y t - P x t) / (P z t - P x t)
  have hn (t : ℂ) (ht : t ∈ ball 0 r) : P z t - P x t ≠ 0 :=
    sub_ne_zero.mpr (fun he => hxz ((hinj t ht he).symm))
  have hqd : DifferentiableOn ℂ Q (ball 0 r) := ((hpd y).sub (hpd x)).div
    ((hpd z).sub (hpd x)) hn
  have hqo (t : ℂ) (ht : t ∈ ball 0 r) : Q t ≠ 0 ∧ Q t ≠ 1 := by
    refine ⟨div_ne_zero (sub_ne_zero.mpr fun he => hxy ((hinj t ht he).symm)) (hn t ht), ?_⟩
    intro he
    have he' := (div_eq_iff (hn t ht)).mp he
    rw [one_mul, sub_left_inj] at he'
    exact hyz (hinj t ht he')
  have hP0 (w : ℂ) : P w 0 = w := by
    simp only [P, hh.2.2.2.1, id_eq, chart_right_inv]
  have hQ0 : Q 0 = (y - x) / (z - x) := by simp only [Q, hP0]
  have hder (w : ℂ) : HasDerivAt (P w) (V w) 0 := velocity_hasDerivAt hh (chart_inverse_mem c w)
  have hQ' := (((hder y).sub (hder x)).div ((hder z).sub (hder x))
    (hn 0 (zero_mem_parameter hh))).deriv
  change deriv Q 0 = ((V y - V x) * (P z 0 - P x 0) -
    (P y 0 - P x 0) * (V z - V x)) / (P z 0 - P x 0)^2 at hQ'
  simp only [hP0] at hQ'
  have hQ'' : deriv Q 0 = ((y - x) / (z - x)) *
      ((V y - V x) / (y - x) - (V z - V x) / (z - x)) := by
    rw [hQ']
    field_simp [sub_ne_zero.mpr hxy.symm, sub_ne_zero.mpr hxz.symm]
  have hle := hbound Q hqd hqo (by rwa [hQ0])
  rw [hQ'', norm_mul] at hle
  have hnon := norm_nonneg ((V y - V x) / (y - x) - (V z - V x) / (z - x))
  nlinarith [mul_le_mul_of_nonneg_right hl hnon]

open D12Complex.Mobius
open MobiusSpec (chartOrder)
open private ChartsAt frameAt chartsAt_exists chartsAt_eventual frameAt_regular
  localNormalization analytic_liftPair analytic_frame analytic_normalizationEntry
  germ_iff_analytic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Mobius
open private tangentChange_self from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSection

private def chartTriple (c : SphereCoordinate) : MobiusTriple :=
  ⟨((sphereCoordinate c).symm 0, (sphereCoordinate c).symm 1, chartPole c),
    fun h => zero_ne_one ((chart_right_inv c 0).symm.trans
      ((congrArg (sphereCoordinate c) h).trans (chart_right_inv c 1))),
    (chart_source_iff c _).mp (chart_inverse_mem c 0),
    (chart_source_iff c _).mp (chart_inverse_mem c 1)⟩

private theorem norm_identity (u : MobiusTriple) : mobiusNormalization u u = id := by
  have h₁ := mobiusNormalization_unique u u
  exact (h₁.2.2.2.2 id ⟨1, by simp [Regular], mobiusMap_one.symm⟩ rfl rfl rfl).symm

private theorem scalar_entries (k : ℂ) (c : SphereCoordinate) :
    (k • (1 : Coefficients)) (chartOrder c 0) (chartOrder c 0) = k ∧
    (k • (1 : Coefficients)) (chartOrder c 0) (chartOrder c 1) = 0 ∧
    (k • (1 : Coefficients)) (chartOrder c 1) (chartOrder c 0) = 0 ∧
    (k • (1 : Coefficients)) (chartOrder c 1) (chartOrder c 1) = k := by
  cases c <;> simp [chartOrder, Equiv.swap_apply_left, Equiv.swap_apply_right]

private def matrixVelocity (T : ℂ → Coefficients) (k : ℂ) (c : SphereCoordinate) (w : ℂ) : ℂ :=
  let E := fun i j => deriv (fun t => T t (chartOrder c i) (chartOrder c j)) 0
  (E 0 0 * w + E 0 1 - w * (E 1 0 * w + E 1 1)) / k

private theorem matrixVelocity_analytic (T : ℂ → Coefficients) (k : ℂ)
    (c : SphereCoordinate) : AnalyticOnNhd ℂ (matrixVelocity T k c) univ := by
  intro w _
  unfold matrixVelocity
  dsimp only
  fun_prop

private theorem matrix_motion_derivative
    {T : ℂ → Coefficients} {k : ℂ} (hk : k ≠ 0)
    (hT0 : T 0 = k • (1 : Coefficients))
    (hTa : ∀ i j, AnalyticAt ℂ (fun t => T t i j) 0)
    (hTr : ∀ᶠ t in 𝓝 (0 : ℂ), Regular (T t))
    {F : ℂ → S} {g : ℂ → S} (hEq : F =ᶠ[𝓝 (0 : ℂ)] fun t => mobiusMap (T t) (g t))
    (hF : ContinuousAt F 0) (hg : ContinuousAt g 0)
    (hbase : F 0 = g 0) {c : SphereCoordinate}
    (hc : g 0 ∈ (sphereCoordinate c).source)
    {v : ℂ} (hv : HasDerivAt (fun t => sphereCoordinate c (g t)) v 0) :
    HasDerivAt (fun t => sphereCoordinate c (F t))
      (v + matrixVelocity T k c (sphereCoordinate c (g 0))) 0 := by
  let w := fun t => sphereCoordinate c (g t)
  let E := fun i j t => T t (chartOrder c i) (chartOrder c j)
  have heq : (fun t => (E 0 0 t * w t + E 0 1 t) / (E 1 0 t * w t + E 1 1 t)) =ᶠ[𝓝 0]
      (fun t => sphereCoordinate c (F t)) := by
    filter_upwards [hTr, hEq, hg ((coordinate_open c).mem_nhds hc),
      hF ((coordinate_open c).mem_nhds (show F 0 ∈ (sphereCoordinate c).source by rwa [hbase]))]
      with t htr hEq' hgc hfc
    have hrep : F t = mobiusMap (T t) ((sphereCoordinate c).symm (w t)) := by
      rwa [(sphereCoordinate c).left_inv hgc]
    exact ((mobiusMap_chartFormula (T t) htr c c (w t)).mp (hrep ▸ hfc)).2.symm.trans
      (congrArg (sphereCoordinate c) hrep).symm
  have ha (i j : Fin 2) := (hTa (chartOrder c i) (chartOrder c j)).differentiableAt.hasDerivAt
  have hvals : E 0 0 0 = k ∧ E 0 1 0 = 0 ∧ E 1 0 0 = 0 ∧ E 1 1 0 = k := by
    simpa only [E, hT0] using scalar_entries k c
  obtain ⟨ha0, hb0, hc0, hd0⟩ := hvals
  have hden : E 1 0 0 * w 0 + E 1 1 0 ≠ 0 := by simpa [hc0, hd0] using hk
  have hd := (((ha 0 0).mul hv).add (ha 0 1)).div
    (((ha 1 0).mul hv).add (ha 1 1)) hden
  have hdd := hd.congr_of_eventuallyEq heq.symm
  convert hdd using 1
  change _ + matrixVelocity T k c (w 0) =
    ((deriv (E 0 0) 0 * w 0 + E 0 0 0 * v + deriv (E 0 1) 0) *
      (E 1 0 0 * w 0 + E 1 1 0) - (E 0 0 0 * w 0 + E 0 1 0) *
      (deriv (E 1 0) 0 * w 0 + E 1 0 0 * v + deriv (E 1 1) 0)) /
        (E 1 0 0 * w 0 + E 1 1 0)^2
  simp only [ha0, hb0, hc0, hd0, zero_mul, zero_add, add_zero]
  unfold matrixVelocity
  dsimp only
  field_simp [hk]
  ring

private theorem normalization_velocity_add {r : ℝ} {h M : ℂ → S → S}
    (hh : DiskMotion r h) (hM : DiskMotion r M)
    (hH : DiskMotion r (fun t p => M t (h t p)))
    {T : ℂ → Coefficients} (hTa : ∀ i j, AnalyticAt ℂ (fun t => T t i j) 0)
    (hTr : ∀ᶠ t in 𝓝 (0 : ℂ), Regular (T t))
    (hTM : M =ᶠ[𝓝 (0 : ℂ)] fun t => mobiusMap (T t)) :
    ∃ W ∈ holomorphicVectorFields,
      motionVelocity (fun t p => M t (h t p)) = motionVelocity h + W := by
  have hr0 := zero_mem_parameter hh
  have hM0 := hM.2.2.2.1
  have hh0 := hh.2.2.2.1
  have hH0 (p : S) : M 0 (h 0 p) = p := by rw [hM0, hh0]; rfl
  obtain ⟨k, hk, hkT⟩ := scalar_of_mobiusMap_eq_id (T 0) (hTr.self_of_nhds)
    (hTM.eq_of_nhds.symm.trans hM0)
  let W := motionVelocity M
  have hW {p : S} {c : SphereCoordinate} (hp : p ∈ (sphereCoordinate c).source) :
      sectionValueIn id c W p = matrixVelocity T k c (sphereCoordinate c p) := by
    have hD := matrix_motion_derivative hk hkT hTa hTr
      (hTM.fun_comp (fun N => N p)) ((hM.2.2.2.2 p).2 0 hr0).1 continuousAt_const
      (congrFun hM0 p) hp (hasDerivAt_const 0 (sphereCoordinate c p))
    simpa only [zero_add] using (velocity_hasDerivAt hM hp).unique hD
  refine ⟨W, ?_, ?_⟩
  · change W ∈ ClSectionSpec.holomorphicSections id
    intro p c d hc hd
    have htrans := germ_iff_analytic.mp (sphereCoordinate_transition c d p hc hd)
    have hpoly := matrixVelocity_analytic T k d (sphereCoordinate d p) (mem_univ _)
    let transition : ℂ → ℂ := fun z => sphereCoordinate d ((sphereCoordinate c).symm z)
    have hpa : AnalyticAt ℂ (matrixVelocity T k d) (transition (sphereCoordinate c p)) := by
      simpa only [transition, (sphereCoordinate c).left_inv hc] using hpoly
    refine (hpa.comp (show AnalyticAt ℂ transition (sphereCoordinate c p) from htrans)).congr ?_
    have hi : ContinuousAt (sphereCoordinate c).symm (sphereCoordinate c p) :=
      (coordinate_inverse_continuous c).continuousAt
    have he := hi ((coordinate_open d).mem_nhds (show (sphereCoordinate c).symm
        (sphereCoordinate c p) ∈ (sphereCoordinate d).source by
          rwa [(sphereCoordinate c).left_inv hc]))
    filter_upwards [he] with z hz
    exact (hW hz).symm
  · funext p
    let c := DegreeDefsSpec.degreeCoordinate p
    have hp : p ∈ (sphereCoordinate c).source := degreeCoordinate_source p
    have hpg : h 0 p ∈ (sphereCoordinate c).source := by rwa [hh0]
    have hval : M 0 (h 0 p) = h 0 p := by rw [hM0]; rfl
    have hEq : (fun t => M t (h t p)) =ᶠ[𝓝 (0 : ℂ)]
        fun t => mobiusMap (T t) (h t p) :=
      hTM.mono fun t ht => congrFun ht (h t p)
    have hD := matrix_motion_derivative hk hkT hTa hTr hEq
      ((hH.2.2.2.2 p).2 0 hr0).1 ((hh.2.2.2.2 p).2 0 hr0).1 hval hpg
      (velocity_hasDerivAt hh hp)
    have hsum := (velocity_hasDerivAt hH hp).unique hD
    rw [show h 0 p = p from congrFun hh0 p, ← hW hp] at hsum
    dsimp only [c] at hsum
    simpa only [ClSectionSpec.sectionValueIn, id_eq, tangentChange_self, one_mul, Pi.add_apply] using hsum

set_option maxHeartbeats 750000 in
theorem normalizedMotionVelocity : normalizedMotionVelocity_type := by
  classical
  intro r h hh c
  let u := chartTriple c
  let U : Set ℂ := ball 0 r
  have hU : IsOpen U := isOpen_ball
  have hz : (0 : ℂ) ∈ U := zero_mem_parameter hh
  let t (s : ℂ) : MobiusTriple :=
    if hs : s ∈ U then
      ⟨(h s u.val.1, h s u.val.2.1, h s u.val.2.2),
        fun e => u.property.1 (hh.2.2.1 s hs e),
        fun e => u.property.2.1 (hh.2.2.1 s hs e),
        fun e => u.property.2.2 (hh.2.2.1 s hs e)⟩
    else u
  have ht (s : ℂ) (hs : s ∈ U) :
      (t s).val = (h s u.val.1, h s u.val.2.1, h s u.val.2.2) := by simp [t, hs]
  have ht0 : t 0 = u := Subtype.ext (by rw [ht 0 hz, hh.2.2.2.1]; rfl)
  have hte (s : ℂ) (hs : s ∈ U) :
      (fun a => (t a).val) =ᶠ[𝓝 s] (fun a => (h a u.val.1, h a u.val.2.1, h a u.val.2.2)) :=
    (show ∀ᶠ a in 𝓝 s, a ∈ U from hU.mem_nhds hs).mono fun a ha => ht a ha
  have ht₀ s hs := ((hh.2.2.2.2 u.val.1).2 s hs).congr
    ((hte s hs).symm.fun_comp Prod.fst)
  have ht₁ s hs := ((hh.2.2.2.2 u.val.2.1).2 s hs).congr
    ((hte s hs).symm.fun_comp (fun v => v.2.1))
  have htI s hs := ((hh.2.2.2.2 u.val.2.2).2 s hs).congr
    ((hte s hs).symm.fun_comp (fun v => v.2.2))
  let M := fun s => mobiusNormalization (t s) u
  have hM0 : M 0 = id := by change mobiusNormalization (t 0) u = _; rw [ht0, norm_identity]
  have hM_at (s : ℂ) (hs : s ∈ U) (Z : ℂ → S)
      (hZ : PlaneSphereHolomorphicAt Z s) : PlaneSphereHolomorphicAt (fun a => M a (Z a)) s :=
    mobiusNormalization_holomorphic t (fun _ => u) Z s (ht₀ s hs) (ht₁ s hs) (htI s hs)
      ((planeSphereHolomorphicOn_const U _ hU).2 s hs)
      ((planeSphereHolomorphicOn_const U _ hU).2 s hs)
      ((planeSphereHolomorphicOn_const U _ hU).2 s hs) hZ
  have hMi (s : ℂ) : Function.Injective (M s) :=
    (mobiusNormalization_inverse (t s) u).2.2.1.injective
  have htc : ContinuousOn t U := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    intro s hs
    exact (((ht₀ s hs).1.prodMk ((ht₁ s hs).1.prodMk (htI s hs).1))).continuousWithinAt
  have hMc : ContinuousOn (fun v : ℂ × S => M v.1 v.2) (U ×ˢ univ) := by
    have htF := htc.comp continuous_fst.continuousOn
      (show MapsTo Prod.fst (U ×ˢ (univ : Set S)) U from fun _ hs => hs.1)
    exact mobiusNormalization_continuous.fst.comp_continuousOn
      ((htF.prodMk continuousOn_const).prodMk continuous_snd.continuousOn)
  have hMs : DiskMotion r M :=
    ⟨hh.1, hMc, fun s _ => hMi s, hM0, fun p =>
      ⟨hU, fun s hs => hM_at s hs _ ((planeSphereHolomorphicOn_const U p hU).2 s hs)⟩⟩
  let H := fun s p => M s (h s p)
  have hHs : DiskMotion r H := by
    refine ⟨hh.1, ?_, fun s hs => (hMi s).comp (hh.2.2.1 s hs), ?_,
      fun p => ⟨hU, fun s hs => hM_at s hs _ ((hh.2.2.2.2 p).2 s hs)⟩⟩
    · exact hMc.comp (continuous_fst.continuousOn.prodMk hh.2.1)
        (fun _ hs => ⟨hs.1, mem_univ _⟩)
    · simp only [H, hM0, hh.2.2.2.1, id_eq]
      rfl
  have hstd (s : ℂ) (hs : s ∈ U) : IsMobiusTransformation (M s) ∧
      H s u.val.1 = u.val.1 ∧ H s u.val.2.1 = u.val.2.1 ∧ H s u.val.2.2 = u.val.2.2 := by
    have hf := mobiusNormalization_unique (t s) u
    refine ⟨hf.1, ?_⟩
    have hvals := ht s hs
    exact ⟨by simpa only [hvals] using hf.2.1,
      by simpa only [hvals] using hf.2.2.1, by simpa only [hvals] using hf.2.2.2.1⟩
  refine ⟨M, hstd, hMs.2.2.2.2, hHs, ?_, ?_⟩
  · obtain ⟨a, b, d, habd⟩ := chartsAt_exists u
    have habd0 : ChartsAt (t 0) a b d := by rwa [ht0]
    let T := fun s => inverseCoefficients (frameAt u a b d) * frameAt (t s) a b d
    have hnear := chartsAt_eventual (ht₀ 0 hz).1 (ht₁ 0 hz).1 (htI 0 hz).1 habd0
    have hTM : M =ᶠ[𝓝 (0 : ℂ)] fun s => mobiusMap (T s) :=
      hnear.mono fun s hs => (localNormalization hs habd).symm
    have hreg : ∀ᶠ s in 𝓝 (0 : ℂ), Regular (T s) :=
      hnear.mono fun s hs => regular_mul _ _
        (regular_inverseCoefficients _ (frameAt_regular habd)) (frameAt_regular hs)
    have hpc {F : ℂ → S} (hF : PlaneSphereHolomorphicAt F 0) {e : SphereCoordinate}
        (he : F 0 ∈ (sphereCoordinate e).source) :
        AnalyticAt ℂ (fun s => sphereCoordinate e (F s)) 0 :=
      germ_iff_analytic.mp ((planeSphereHolomorphicAt_iff_chart F 0 e he).mp hF).2
    have haf : ∀ i j, AnalyticAt ℂ (fun s => frameAt (t s) a b d i j) 0 :=
      analytic_frame _ _ _ _
        (analytic_liftPair (hpc (ht₀ 0 hz) habd0.1))
        (analytic_liftPair (hpc (ht₁ 0 hz) habd0.2.1))
        (analytic_liftPair (hpc (htI 0 hz) habd0.2.2))
    have hTa (i j : Fin 2) : AnalyticAt ℂ (fun s => T s i j) 0 :=
      analytic_normalizationEntry (M := fun s => frameAt (t s) a b d)
        (N := fun _ => frameAt u a b d) haf (fun _ _ => analyticAt_const) i j
    change ∃ W ∈ holomorphicVectorFields, motionVelocity H = motionVelocity h + W
    exact normalization_velocity_add (h := h) (M := M) (T := T) hh hMs hHs hTa hreg hTM
  · exact normalized_velocity_bound hHs c (fun s hs => (hstd s hs).2.2.2)

end YeChenII
