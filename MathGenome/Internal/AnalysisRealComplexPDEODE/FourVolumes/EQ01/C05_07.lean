import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C05_07
import MathGenome.Internal.LinearPDE.P201.Hyperbolic.ConeEnergy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Set MeasureTheory Metric Filter P201Specs P201Specs.SmoothCone P201.SmoothCone
open Specs.D04.C12.ClassicalRegularDomains.Model
open Specs.D04.C12.GaussDivergenceTheorem.Model
open scoped Topology
namespace FourVolumes.EQ01.C05_07

theorem moving : Spec.moving := by
  intro n hn a R T u v hR hT hTR h
  obtain ⟨hc, _, D, hd, hb⟩ := movingEnergy_calculus hn zero_lt_one hR hT
    (by simpa using hTR) h
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc
  · rw [interior_Icc]
    exact fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro s hs
  rw [(hd s hs).deriv]
  simpa using hb s hs

theorem dependence : Spec.dependence := by
  intro n hn a R u v w z hR hu hw h₁ h₂
  have he : ∀ t ∈ Ico 0 R, EqOn (u t) (w t) (ball a (R-t)) := by
    intro t ht x hx
    exact localUniqueness ℝ hn 1 a R t u v 0 w z 0 zero_lt_one hR ht.1
      (by simpa using ht.2) (hu t ht) (hw t ht)
      (fun y hy => h₁ (by simpa [coneBall] using hy : y ∈ ball a R))
      (fun y hy => h₂ (by simpa [coneBall] using hy : y ∈ ball a R))
      (fun _ _ _ _ => rfl) t ⟨ht.1, le_rfl⟩ x (by simpa [coneBall] using hx)
  refine ⟨he, fun h k => tendsto_nhds_unique_of_eventuallyEq
    (h.mono Iio_subset_Iic_self) (k.mono Iio_subset_Iic_self) ?_⟩
  filter_upwards [Ico_mem_nhdsLT hR] with t ht
  exact he t ht (mem_ball_self (sub_pos.mpr ht.2))

theorem energyDependence : Spec.energyDependence := by
  intro n hn g j h k u w v z hu hw a R hR hg hh t ht
  have H := P201.Wave.Cone.domainOfDependence ℝ hn 1 g j h k 0 0 u w v z
    zero_lt_one (fun _ _ => integrableOn_zero) (fun _ _ => integrableOn_zero)
    hu hw a R hR (by simpa [Wave.Cone.coneBall, coneBall] using hg)
    (by simpa [Wave.Cone.coneBall, coneBall] using hh)
    (Eventually.of_forall fun _ => EventuallyEq.rfl) t ht.1 (by simpa using ht.2)
  simpa [Wave.Cone.coneBall, coneBall] using H

-- Use the metric density integral, which also counts endpoints in dimension one.
private theorem gaussIntegral {d : ℕ} {D : Set (Space (d+1))}
    (hD : IsClassicalRegularDomain D) (F : Space (d+1) → Space (d+1))
    (hF : ∀ x ∈ closure D, ContDiffAt ℝ 1 F x) :
    HasDensityIntegral (d := d) (normalFlux F (outwardNormal hD))
      (∫ x in D, divergence F x) := by
  let U := interior {x | ContDiffAt ℝ 1 F x}
  have hsub : closure D ⊆ U := fun x hx =>
    mem_interior_iff_mem_nhds.mpr ((hF x hx).eventually (by simp))
  have hc : ContDiffOn ℝ 1 F U := fun x hx =>
    (show ContDiffAt ℝ 1 F x from interior_subset hx).contDiffWithinAt
  obtain ⟨hi,hg⟩ := D04.Gauss.gauss hD U F isOpen_interior hsub
    ((D04.crOn_iff_contDiffOn 1 U F isOpen_interior).mpr hc)
  convert hg using 1
  refine Eq.trans ?_ (D04.MeasureBridge.region_bridge_ambient _ hD.isOpen.measurableSet hi).2.symm
  apply setIntegral_congr_fun hD.isOpen.measurableSet
  intro x hx
  exact (BoundaryIntegration.divergence_eq_project F x
    ((hF x (subset_closure hx)).differentiableAt (by simp))).symm

private theorem flux_real {n : ℕ} (u v : ℝ → Space n → ℝ) (s : ℝ) :
    (fun x => waveEnergyFlux 1 u v (s,x)) =
      fun x => v s x • spatialGradient (u s) x := by
  ext x i
  simp [waveEnergyFlux]

private theorem square_flux {n : ℕ} (g ν : Space n) (hν : ‖ν‖ = 1) (v : ℝ) :
    inner ℝ (v • g - ((‖v‖^2 + ‖g‖^2)/2) • ν) ν =
      -((v - inner ℝ g ν)^2 + ‖g - inner ℝ g ν • ν‖^2)/2 := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_smul_right, norm_smul, hν]
  simp only [Real.norm_eq_abs, mul_one, sq_abs]
  ring

set_option maxHeartbeats 1500000 in
theorem flux : Spec.flux := by
  intro d a R T u v hTR h s hs
  let r := R - s
  have hr : 0 < r := sub_pos.mpr (hs.2.trans hTR)
  have heq : R - 1 * s = r := by simp [r]
  let e := waveEnergyDensity 1 u v
  let J : Space (d+1) → Space (d+1) := fun x => waveEnergyFlux 1 u v (s,x)
  -- Subtract the radial transport field before applying Gauss.
  let H := fun x => J x - (1/r) • (e (s,x) • (x-a))
  have he (x) (hx : x ∈ closedBall a r) : ContDiffAt ℝ 1 (fun y => e (s,y)) x :=
    (waveEnergyDensity_contDiffAt h hs (heq.symm ▸ hx)).comp x
      (contDiffAt_const.prodMk contDiffAt_id)
  have hj (x) (hx : x ∈ closedBall a r) : ContDiffAt ℝ 1 J x :=
    (waveEnergyFlux_contDiffAt h hs (heq.symm ▸ hx)).comp x
      (contDiffAt_const.prodMk contDiffAt_id)
  have hH : ∀ x ∈ closure (ball a r), ContDiffAt ℝ 1 H x := by
    rw [closure_ball a hr.ne']
    intro x hx
    have hrad : ContDiffAt ℝ 1 (fun y => (1/r * e (s,y)) • (y-a)) x :=
      (contDiffAt_const.mul (he x hx)).smul (contDiffAt_id.sub contDiffAt_const)
    simpa only [H, smul_smul, smul_eq_mul] using (hj x hx).sub hrad
  refine ⟨∫ x in ball a r, divergence H x, ?_, ?_⟩
  · have hd := movingBall_hasDerivAt_integral_volume (a := a) (g := e)
      zero_lt_one (show T < R / 1 by simpa using hTR) hs
      (fun t ht x hx => waveEnergyDensity_contDiffAt h ht hx)
    simp only [e, ← localEnergy_eq_integral_density] at hd
    convert hd using 1
    rw [show coneBall 1 a R s = ball a r by simp [coneBall, r], heq]
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    have hx' := ball_subset_closedBall hx
    have hdE := (waveEnergyDensity_contDiffAt h hs (heq.symm ▸ hx')).differentiableAt
      (by norm_num)
    have hb := waveEnergy_balance h hs (show x ∈ coneBall 1 a R s by
      simpa [coneBall,r] using hx)
    simp only [Pi.zero_apply, mul_zero, map_zero, add_zero] at hb
    have hdiv := divergence_sub_const_smul (G := fun y => e (s,y) • (y-a)) ((hj x hx').differentiableAt
      (by norm_num)) (((he x hx').differentiableAt (by norm_num)).smul
        (differentiableAt_id.sub_const a)) (1/r)
    rw [show divergence H x = _ from hdiv, divergence_position_smul (a := a)
      ((he x hx').differentiableAt (by norm_num)), spatial_fderiv_apply_eq_ambient hdE]
    dsimp only
    rw [hb]
  · have hg := gaussIntegral (D04.LocalDensities.ball_regular a r hr) H hH
    convert hg using 1
    funext x
    unfold normalFlux
    rw [D04.LocalDensities.ball_normal a r hr x]
    have hx : x.val ∈ sphere a r := by rw [← frontier_ball a hr.ne']; exact x.property
    have hn : ‖r⁻¹ • (x.val - a)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
        ← dist_eq_norm, mem_sphere.mp hx, inv_mul_cancel₀ hr.ne']
    have hjx : J x.val = v s x.val • spatialGradient (u s) x.val :=
      congrFun (flux_real u v s) x.val
    simp only [H, hjx, e, waveEnergyDensity, one_pow, one_mul, one_div]
    rw [smul_comm (r⁻¹) (_ / 2)]
    exact (square_flux _ _ hn _).symm

private theorem zero_integral {d : ℕ} {D : Set (Space (d+1))}
    (hD : IsClassicalRegularDomain D) (F : Space (d+1) → Space (d+1))
    (hF : ∀ x ∈ closure D, ContDiffAt ℝ 1 F x)
    (hz : ∀ x ∈ frontier D, F x = 0) :
    (∫ x in D, divergence F x) = 0 := by
  have hg := gaussIntegral hD F hF
  have hz' := gaussIntegral hD (fun _ => 0) (fun _ _ => contDiffAt_const)
  have he : normalFlux F (outwardNormal hD) = normalFlux (fun _ => 0) (outwardNormal hD) :=
    funext fun x => by simp only [normalFlux, hz x x.property]
  rw [he] at hg
  obtain ⟨P⟩ := hg.2.2.1
  rw [← (hg.2.2.2 P).2, (hz'.2.2.2 P).2]
  simp [divergence]

private theorem integral_calculus {n : ℕ} {D : Set (Space n)} {l b : ℝ}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (G : ℝ × Space n → ℝ)
    (hG : ∀ z ∈ Icc l b ×ˢ closure D, ContDiffAt ℝ 1 G z) :
    ContinuousOn (fun t => ∫ x in D, G (t,x)) (Icc l b) ∧
    ∀ s ∈ Ioo l b, HasDerivAt (fun t => ∫ x in D, G (t,x))
      (∫ x in D, fderiv ℝ G (s,x) (1,0)) s := by
  let A := Icc l b ×ˢ closure D
  have hk : IsCompact A := isCompact_Icc.prod hb.isCompact_closure
  let g := fun z => fderiv ℝ G z (1, (0 : Space n))
  have hc : ContinuousOn G A := fun z hz => (hG z hz).continuousAt.continuousWithinAt
  have hd : ContinuousOn g A := fun z hz =>
    (((hG z hz).continuousAt_fderiv (by norm_num)).clm_apply
      continuousAt_const).continuousWithinAt
  have hi (s) (hs : s ∈ Icc l b) : IntegrableOn (fun x => G (s,x)) D :=
    ((hc.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx => ⟨hs,hx⟩)).integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  constructor
  · obtain ⟨M,hM⟩ := hk.bddAbove_image hc.norm
    apply continuousOn_of_dominated (bound := fun _ => M)
      (fun t ht => (hi t ht).aestronglyMeasurable) ?_
      (integrableOn_const hb.measure_lt_top.ne)
    · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      exact hc.comp (continuousOn_id.prodMk continuousOn_const)
        (fun t ht => ⟨ht,subset_closure hx⟩)
    intro t ht
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact hM (mem_image_of_mem _ ⟨ht,subset_closure hx⟩)
  intro s hs
  have hs' := Icc_mem_nhds hs.1 hs.2
  obtain ⟨M,hM⟩ := hk.bddAbove_image hd.norm
  have hm : AEStronglyMeasurable (fun x => g (s,x)) (volume.restrict D) :=
    (hd.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx => ⟨Ioo_subset_Icc_self hs, subset_closure hx⟩)).aestronglyMeasurable ho.measurableSet
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => G (t,x)) (F' := fun t x => g (t,x)) (bound := fun _ => M)
    hs' (eventually_of_mem hs' fun t ht => (hi t ht).aestronglyMeasurable)
    (hi s (Ioo_subset_Icc_self hs)) hm ?_ (integrableOn_const hb.measure_lt_top.ne) ?_).2
  · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact fun t ht => hM (mem_image_of_mem _ ⟨ht,subset_closure hx⟩)
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  intro t ht
  exact ((hG (t,x) ⟨ht,subset_closure hx⟩).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

-- Commute the time and spatial derivatives only at interior points.
private theorem grad_time {n : ℕ} {u v : ℝ → Space n → ℝ} {s : ℝ} {x : Space n}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (s,x))
    (hv : ContDiffAt ℝ 1 (Function.uncurry v) (s,x))
    (ht : ∀ᶠ z : ℝ × Space n in 𝓝 (s,x),
      HasDerivAt (fun t => u t z.2) (v z.1 z.2) z.1) :
    HasDerivAt (fun t => spatialGradient (u t) x) (spatialGradient (v s) x) s := by
  let A := fderiv ℝ (Function.uncurry u)
  let τ : ℝ × Space n := (1,0)
  have ha : DifferentiableAt ℝ A (s,x) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have he : (fun z => A z τ) =ᶠ[𝓝 (s,x)] Function.uncurry v := by
    filter_upwards [ht,hu.eventually (by simp)] with z hz h
    have hdx : ContDiffAt ℝ 2 (Function.uncurry u) z := h
    have hder :=
      (hdx.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt z.1
        ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
    apply HasDerivAt.unique (f := fun t => u t z.2) _ hz
    exact hder
  have hp : HasDerivAt (fun t i => fderiv ℝ (u t) x (coordinate n i))
      (fun i => fderiv ℝ (v s) x (coordinate n i)) s := by
    apply hasDerivAt_pi.mpr
    intro i
    let ξ : ℝ × Space n := (0,coordinate n i)
    have hh : HasFDerivAt (fun z => A z τ) ((fderiv ℝ A (s,x)).flip τ) (s,x) := by
      simpa using ha.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) τ (s,x))
    have hm : fderiv ℝ A (s,x) τ ξ = fderiv ℝ (Function.uncurry v) (s,x) ξ := by
      rw [(hu.isSymmSndFDerivAt (by norm_num)).eq τ ξ, ← he.fderiv_eq, hh.fderiv]
      rfl
    have hd : HasDerivAt (fun t => A (t,x) ξ) (fderiv ℝ A (s,x) τ ξ) s := by
      simpa [τ] using ((ha.hasFDerivAt.comp s
        ((hasFDerivAt_id (𝕜 := ℝ) s).prodMk (hasFDerivAt_const (𝕜 := ℝ) x s))).clm_apply
        (hasFDerivAt_const (𝕜 := ℝ) ξ s)).hasDerivAt
    rw [hm] at hd
    change HasDerivAt (fun t => fderiv ℝ (u t) x (coordinate n i))
      (fderiv ℝ (v s) x (coordinate n i)) s
    rw [spatial_fderiv_eq_ambient (hv.differentiableAt (by simp)) i]
    apply hd.congr_of_eventuallyEq
    have hc : ContinuousAt (fun t : ℝ => (t,x)) s := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hc.eventually (hu.eventually (by simp))] with t ht'
    exact spatial_fderiv_eq_ambient (ht'.differentiableAt (by simp)) i
  convert! (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt s hp using 1

set_option maxHeartbeats 1600000 in
theorem fixed : Spec.fixed := by
  intro d D hD l b u v hu hv ht hp hz
  let G := fun z : ℝ × Space (d+1) =>
    (‖v z.1 z.2‖^2 + ‖spatialGradient (u z.1) z.2‖^2)/2
  let E := fun t => ∫ x in D, G (t,x)
  have hG : ∀ z ∈ Icc l b ×ˢ closure D, ContDiffAt ℝ 1 G z := by
    intro z h
    exact (((hv z h).norm_sq ℝ).add
      ((spatialGradient_contDiffAt (hu z h)).norm_sq ℝ)).div_const 2
  obtain ⟨hc,hd⟩ := integral_calculus hD.isOpen hD.bounded G hG
  have hzero : ∀ s ∈ interior (Icc l b), HasDerivAt E 0 s := by
    rw [interior_Icc]
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    let J := fun x => v s x • spatialGradient (u s) x
    have hJ : ∀ x ∈ closure D, ContDiffAt ℝ 1 J x := by
      intro x hx
      have h := (hv (s,x) ⟨hs',hx⟩).smul (spatialGradient_contDiffAt (hu (s,x) ⟨hs',hx⟩))
      exact h.comp x (contDiffAt_const.prodMk contDiffAt_id)
    have hjz : ∀ x ∈ frontier D, J x = 0 := by
      intro x hx
      have hh : HasDerivAt (fun t => u t x) 0 s := by
        apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht'
        exact hz t ht' x hx
      have h := (ht s hs x (frontier_subset_closure hx)).unique hh
      simp [J,h]
    have hj := zero_integral hD J hJ hjz
    rw [← hj]
    convert hd s hs using 1
    apply setIntegral_congr_fun hD.isOpen.measurableSet
    intro x hx
    have hx' := subset_closure hx
    have hux := hu (s,x) ⟨hs',hx'⟩
    have hvx := hv (s,x) ⟨hs',hx'⟩
    have hg := grad_time hux hvx (by
      filter_upwards [prod_mem_nhds (Ioo_mem_nhds hs.1 hs.2) (hD.isOpen.mem_nhds hx)] with z hz'
      exact ht _ hz'.1 _ (subset_closure hz'.2))
    have hde := (((hp s hs x hx).norm_sq).add hg.norm_sq).div_const 2
    have ha :=
      ((hG (s,x) ⟨hs',hx'⟩).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
    have hsu : ContDiffAt ℝ 2 (u s) x := hux.comp x (contDiffAt_const.prodMk contDiffAt_id)
    have hsv : ContDiffAt ℝ 1 (v s) x := hvx.comp x (contDiffAt_const.prodMk contDiffAt_id)
    have hdiv := spatial_waveFlux_divergence 1 hsu hsv
    dsimp only
    unfold J
    rw [← flux_real u v s, show divergence (fun y => waveEnergyFlux 1 u v (s,y)) x = _ from hdiv,
      ha.unique hde, PiLp.inner_apply]
    simp [spatialGradient, RCLike.inner_apply, mul_comm, laplacian]
    ring
  have hf : DifferentiableOn ℝ E (interior (Icc l b)) :=
    fun s hs => (hzero s hs).differentiableAt.differentiableWithinAt
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc l b) hc hf
    (fun s hs => (hzero s hs).deriv.ge)
  have hn := antitoneOn_of_deriv_nonpos (convex_Icc l b) hc hf
    (fun s hs => (hzero s hs).deriv.le)
  intro _ t h
  have hl : l ∈ Icc l b := ⟨le_rfl,h.1.trans h.2⟩
  exact le_antisymm (hn hl h h.1) (hm hl h h.1)

section Finite
open P201Specs.Wave P201Specs.Wave.Cauchy
open P201.Wave.Cauchy P201.Wave.Cauchy.Uniqueness
open ExpandedFA.Evolution HilbertTripleSpec HyperbolicFormSpec HyperbolicWeakEnergySpec
open HyperbolicWeakEnergyExistence HyperbolicWeakEnergyUniqueness
variable {n : ℕ} {T : ℝ} {g : WholeH1 n ℝ} {h : WholeL2 n ℝ}
  {u : ℝ → WholeH1 n ℝ} {v : ℝ → WholeL2 n ℝ}

private theorem localDerivative (hT : 0 ≤ T) (hw : Spec.FiniteWave T g h u v) :
    derivativeValue T (fun s => hUnderlying ⊤ 1 (u s)) v := by
  have hc := (hUnderlying ⊤ 1).continuous.comp_continuousOn hw.1
  have hv := hw.2.1
  apply GalerkinNet.derivativeValue_of_integral_increments T hT _ _
    (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (hv.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  intro s t
  have hs : uIcc (s : ℝ) (t : ℝ) ⊆ Icc 0 T :=
    ordConnected_Icc.uIcc_subset s.property t.property
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (hc.mono hs) _ (hv.mono hs).intervalIntegrable
  intro x hx
  have hmem : Icc 0 T ∈ 𝓝 x := mem_of_superset (Icc_mem_nhds hx.1 hx.2) hs
  exact ((hw.2.2.1 x (mem_of_mem_nhds hmem)).hasDerivAt hmem).hasDerivWithinAt

private theorem denseTime {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {ι : Type} {D : ι → V} (hd : DenseRange D)
    {b a : ℝ → StrongDual ℝ V} (hb : MemLp b 2 (timeMeasureValue T))
    (ha : MemLp a 2 (timeMeasureValue T))
    (he : ∀ ψ, derivativeValue T (fun t => b t (D ψ)) (fun t => a t (D ψ))) :
    derivativeValue T b a := by
  let : IsFiniteMeasure (timeMeasureValue T) :=
    inferInstanceAs (IsFiniteMeasure (volume.restrict (Ioo 0 T)))
  exact derivativeValue_of_dense_evaluations D hd T b a
    (hb.integrable (by norm_num)) (ha.integrable (by norm_num)) he

set_option maxHeartbeats 1000000 in
private def asWeak (hT : 0 ≤ T) (hw : Spec.FiniteWave T g h u v) :
    WeakEnergySolution (wholeSpaceHilbertTriple n ℝ) T (fun _ => waveForm n ℝ 1) g h 0 := by
  let j := wholeSpaceHilbertTriple n ℝ
  have hb : MemLp (fun t => pivotValue j (v t)) 2 (timeMeasureValue T) :=
    continuousOn_time_memLp (E := StrongDual ℝ (WholeH1 n ℝ)) (T := T) (p := 2)
      ((pivotValue j).continuous.comp_continuousOn hw.2.1)
  have ha : MemLp (fun t => -(waveForm n ℝ 1 (u t))) 2 (timeMeasureValue T) :=
    continuousOn_time_memLp (E := StrongDual ℝ (WholeH1 n ℝ)) (T := T) (p := 2)
      (((waveForm n ℝ 1).continuous.comp_continuousOn hw.1).neg)
  refine {
    displacement := u
    velocity := v
    acceleration := fun t => -(waveForm n ℝ 1 (u t))
    displacement_mem := continuousOn_time_memLp hw.1
    pivot_displacement_mem := continuousOn_time_memLp
      (j.embedding.continuous.comp_continuousOn hw.1)
    velocity_mem := continuousOn_time_memLp hw.2.1
    dual_velocity_mem := hb
    acceleration_mem := ha
    displacement_derivative := localDerivative hT hw
    velocity_derivative := ?_
    equation := ?_
    displacement_weak := fun L => L.continuous.comp_continuousOn hw.1
    velocity_weak := fun L => L.continuous.comp_continuousOn hw.2.1
    initial_displacement := hw.2.2.2.1
    initial_velocity := hw.2.2.2.2.1 }
  · have hp (t : ℝ) (b : WholeH1 n ℝ) : pivotValue j (v t) b =
        inner ℝ (v t) (hUnderlying ⊤ 1 b) := pivotInjection_apply j _ _
    apply denseTime (D := testH1) testH1_denseRange hb ha
    intro ψ
    simp only [hp, neg_apply]
    exact hw.2.2.2.2.2 ψ
  · filter_upwards [MeasureTheory.Lp.coeFn_zero (E := WholeL2 n ℝ) (p := 2)
      (μ := timeMeasureValue T)] with t ht
    simp only [ht, Pi.zero_apply, map_zero, neg_add_cancel]

private theorem compareGlobal (hT : 0 ≤ T) (hw : Spec.FiniteWave T g h u v)
    {U : ℝ → WholeH1 n ℝ} {V : ℝ → WholeL2 n ℝ}
    (H : IsEnergySolution 1 g h 0 U V) : EqOn u U (Icc 0 T) := by
  have hr : Spec.FiniteWave T g h U V := by
    obtain ⟨hc,hv,hd,hg,hh,hp⟩ := H
    have hs : Icc 0 T ⊆ Ici 0 := fun _ ht => ht.1
    refine ⟨hc.mono hs,hv.mono hs,fun t ht => (hd t (hs ht)).mono hs,hg,hh,?_⟩
    apply homogeneous_test_first_identity 1 T hT U V hc hv hd
    intro φ
    rw [hp φ]
    apply integral_eq_zero_of_ae
    filter_upwards with t
    apply integral_eq_zero_of_ae
    filter_upwards [P201.Wave.wholeL2Standard_ae (0 : WholeL2 n ℝ),
      MeasureTheory.Lp.coeFn_zero ℝ 2 (volume : Measure (Space n))] with x hx hz
    simp only [map_zero] at hx
    simp only [Pi.zero_apply, ← hx, hz, zero_mul]
  intro t ht
  exact ((weak_uniqueness _ T hT _ _ _ (waveForm_hypotheses 1 zero_lt_one T)
    g h 0 (asWeak hT hw) (asWeak hT hr)).1 t ht).1

theorem finiteEnergyDependence : Spec.finiteEnergyDependence := by
  intro n hn T hT g j h k u w v z hu hw a R hR hg hh t ht htr
  obtain ⟨W, _, H⟩ := (energyWaveCauchy n hn 1 zero_lt_one).1
  have hu' := (H g h 0 (fun _ _ => integrableOn_zero)).2.1
  have hw' := (H j k 0 (fun _ _ => integrableOn_zero)).2.1
  rw [compareGlobal hT.le hu hu' ht, compareGlobal hT.le hw hw' ht]
  exact energyDependence hn g j h k _ _ _ _ hu' hw' a R hR hg hh t ⟨ht.1,htr⟩

end Finite

theorem finiteDependence : Spec.finiteDependence := by
  intro n hn a R T u v w z hR hT hTR hu hw h₁ h₂ t ht x hx
  exact localUniqueness ℝ hn 1 a R T u v 0 w z 0 zero_lt_one hR hT
    (by simpa using hTR) hu hw
    (fun y hy => h₁ (by simpa [coneBall] using hy : y ∈ ball a R))
    (fun y hy => h₂ (by simpa [coneBall] using hy : y ∈ ball a R))
    (fun _ _ _ _ => rfl) t ht x (by simpa [coneBall] using hx)


private lemma lineBound {f : ℝ → ℝ} (hc : Continuous f) {M : ℝ} (hm : 0 ≤ M)
    (hd : ∀ x, f x ≠ 0 → ∃ d, HasDerivAt f d x ∧ |d| ≤ M) :
    LipschitzWith (Real.nnabs M) f := by
  have aux (a b : ℝ) (hab : a ≤ b) (h : ∀ x ∈ Ioo a b, f x ≠ 0) :
      dist (f a) (f b) ≤ M * (b-a) := by
    rcases hab.eq_or_lt with rfl|hab
    · simp
    obtain ⟨x,hx,hx'⟩ := exists_deriv_eq_slope f hab hc.continuousOn
      (fun x hx => (hd x (h x hx)).choose_spec.1.differentiableAt.differentiableWithinAt)
    obtain ⟨d,he,hle⟩ := hd x (h x hx)
    rw [← he.deriv,hx',abs_div,abs_of_pos (sub_pos.mpr hab)] at hle
    rw [dist_comm,Real.dist_eq]
    exact (div_le_iff₀ (sub_pos.mpr hab)).mp hle
  have main (a b : ℝ) (hab : a ≤ b) : dist (f a) (f b) ≤ M * dist a b := by
    rw [dist_comm a,Real.dist_eq b a,abs_of_nonneg (sub_nonneg.mpr hab)]
    let S := Icc a b ∩ f ⁻¹' {0}
    have hk : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
    by_cases h : S.Nonempty
    · obtain ⟨x,hx⟩ := hk.exists_isLeast h
      obtain ⟨y,hy⟩ := hk.exists_isGreatest h
      have h₁ := aux a x hx.1.1.1 fun t ht e =>
        ht.2.not_ge (hx.2 (show t ∈ S from ⟨⟨ht.1.le,ht.2.le.trans hx.1.1.2⟩,e⟩))
      have h₂ := aux y b hy.1.1.2 fun t ht e =>
        ht.1.not_ge (hy.2 (show t ∈ S from ⟨⟨hy.1.1.1.trans ht.1.le,ht.2.le⟩,e⟩))
      have eq : f x = f y := (show f x = 0 from hx.1.2).trans (show f y = 0 from hy.1.2).symm
      rw [← eq] at h₂
      exact (dist_triangle _ (f x) _).trans ((add_le_add h₁ h₂).trans (by
        nlinarith [mul_le_mul_of_nonneg_left (hx.2 hy.1) hm]))
    exact aux a b hab fun t ht e => h ⟨t,Ioo_subset_Icc_self ht,e⟩
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro a b
  rw [Real.coe_nnabs,abs_of_nonneg hm]
  rcases le_total a b with h|h
  · exact main a b h
  simpa only [dist_comm] using main b a h

set_option maxHeartbeats 900000 in
private lemma integralDirectional {d : ℕ} {D : Set (Space (d+1))}
    (hD : IsClassicalRegularDomain D) (e : Space (d+1)) (f p : Space (d+1) → ℝ)
    (hc : ContinuousOn f (closure D)) (hz : ∀ x ∈ frontier D, f x = 0)
    (hp : ContinuousOn p (closure D))
    (hd : ∀ x ∈ D, DifferentiableAt ℝ f x ∧ fderiv ℝ f x e = p x) :
    (∫ x in D, p x) = 0 := by
  let F := D.indicator f
  have hF : Continuous F := continuous_indicator hz hc
  have hk := hD.bounded.isCompact_closure
  obtain ⟨M,hM⟩ := hk.bddAbove_image hp.norm
  let K := (fun z : Space (d+1) × ℝ => z.1 - z.2 • e) '' (closure D ×ˢ Icc (-1) 1)
  have hK : IsCompact K := (hk.prod isCompact_Icc).image (by fun_prop)
  let L := fun (x : Space (d+1)) (t : ℝ) => x + t • e
  have hL (x) : Continuous (L x) := by unfold L; fun_prop
  have diff (x) (t) (h : L x t ∈ D) :
      HasDerivAt (fun r => F (L x r)) (p (L x t)) t := by
    have hh : HasDerivAt (L x) e t := by
      simpa [L] using ((hasDerivAt_id' t).smul_const e).const_add x
    rw [← (hd _ h).2]
    apply ((hd _ h).1.hasFDerivAt.comp_hasDerivAt t hh).congr_of_eventuallyEq
    filter_upwards [(hL x).continuousAt.eventually (hD.isOpen.eventually_mem h)] with r hr
    exact indicator_of_mem hr _
  have hi : Integrable (D.indicator p) :=
    (integrable_indicator_iff hD.isOpen.measurableSet).mpr
      ((hp.integrableOn_compact hk).mono_set subset_closure)
  have hn : volume (frontier D) = 0 :=
    D04.MeasureBridge.null_measure_zero (D04.NullCovers.contentZero_null
      (D04.RegularDomainGeometry.boundary_contentZero hD))
  have ht : Icc (-1 : ℝ) 1 ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (by norm_num) zero_lt_one
  have main : HasDerivAt (fun t => ∫ x in K, F (L x t)) (∫ x in K, D.indicator p x) 0 := by
    have hct (t) : Continuous (fun x => F (L x t)) := hF.comp (by unfold L; fun_prop)
    apply (hasDerivAt_integral_of_dominated_loc_of_lip (μ := volume.restrict K)
      (F := fun t x => F (L x t)) (F' := D.indicator p) (bound := fun _ => |M|) ht
      (Eventually.of_forall fun t => (hct t).aestronglyMeasurable)
      ((hct 0).continuousOn.integrableOn_compact hK) hi.aestronglyMeasurable.restrict ?_
      (integrableOn_const hK.measure_lt_top.ne) ?_).2
    · filter_upwards with x
      apply LipschitzWith.lipschitzOnWith
      apply lineBound (hF.comp (hL x)) (abs_nonneg M)
      intro t ht'
      have h : L x t ∈ D := by
        by_contra h
        exact ht' (indicator_of_notMem h _)
      exact ⟨_,diff x t h, (show |p (L x t)| ≤ M from
        hM (mem_image_of_mem _ (subset_closure h))).trans (le_abs_self _)⟩
    apply ae_restrict_of_ae
    filter_upwards [show ∀ᵐ x, x ∉ frontier D by simpa [ae_iff] using hn] with x hx
    by_cases h : x ∈ D
    · simpa [L,indicator_of_mem h] using diff x 0 (by simpa [L] using h)
    have hh : x ∉ closure D := fun h' => hx ⟨h',fun hi' => h (interior_subset hi')⟩
    rw [indicator_of_notMem h]
    apply (hasDerivAt_const _ _).congr_of_eventuallyEq
    have hz' : L x 0 ∈ (closure D)ᶜ := by simpa [L] using hh
    filter_upwards [(hL x).continuousAt.eventually (isClosed_closure.isOpen_compl.eventually_mem hz')] with r hr
    exact indicator_of_notMem (fun h' => hr (subset_closure h')) _
  have mem (x) (t) (h : t ∈ Icc (-1 : ℝ) 1) (hx : L x t ∈ D) : x ∈ K :=
    ⟨(L x t,t),⟨subset_closure hx,h⟩,by simp [L]⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    indicator_of_notMem (s := D) (fun h => hx (mem x 0 (by constructor <;> norm_num)
      (by simpa [L] using h))) p), integral_indicator hD.isOpen.measurableSet] at main
  apply main.unique
  apply (hasDerivAt_const 0 (∫ x, F x)).congr_of_eventuallyEq
  filter_upwards [ht] with t h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    indicator_of_notMem (fun h' => hx (mem x t h h')) f)]
  exact integral_add_right_eq_self F _

private theorem traceCalculus {n : ℕ} {D : Set (Space n)} {l b : ℝ}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (G g : ℝ × Space n → ℝ)
    (hc : ContinuousOn G (Icc l b ×ˢ closure D))
    (hd : ContinuousOn g (Icc l b ×ˢ closure D))
    (hG : ∀ t ∈ Ioo l b, ∀ x ∈ D, HasDerivAt (fun r => G (r,x)) (g (t,x)) t) :
    ContinuousOn (fun t => ∫ x in D, G (t,x)) (Icc l b) ∧
    ∀ s ∈ Ioo l b, HasDerivAt (fun t => ∫ x in D, G (t,x))
      (∫ x in D, g (s,x)) s := by
  let A := Icc l b ×ˢ closure D
  have hk : IsCompact A := isCompact_Icc.prod hb.isCompact_closure
  have hi (s) (hs : s ∈ Icc l b) : IntegrableOn (fun x => G (s,x)) D :=
    ((hc.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx => ⟨hs,hx⟩)).integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  constructor
  · obtain ⟨M,hM⟩ := hk.bddAbove_image hc.norm
    apply continuousOn_of_dominated (bound := fun _ => M)
      (fun t ht => (hi t ht).aestronglyMeasurable) ?_
      (integrableOn_const hb.measure_lt_top.ne)
    · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      exact hc.comp (continuousOn_id.prodMk continuousOn_const)
        (fun t ht => ⟨ht,subset_closure hx⟩)
    intro t ht
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact hM (mem_image_of_mem _ ⟨ht,subset_closure hx⟩)
  intro s hs
  have hs' := Ioo_mem_nhds hs.1 hs.2
  obtain ⟨M,hM⟩ := hk.bddAbove_image hd.norm
  have hm : AEStronglyMeasurable (fun x => g (s,x)) (volume.restrict D) :=
    (hd.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx => ⟨Ioo_subset_Icc_self hs, subset_closure hx⟩)).aestronglyMeasurable ho.measurableSet
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => G (t,x)) (F' := fun t x => g (t,x)) (bound := fun _ => M)
    hs' (eventually_of_mem hs' fun t ht => (hi t (Ioo_subset_Icc_self ht)).aestronglyMeasurable)
    (hi s (Ioo_subset_Icc_self hs)) hm ?_ (integrableOn_const hb.measure_lt_top.ne) ?_).2
  · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact fun t ht => hM (mem_image_of_mem _ ⟨Ioo_subset_Icc_self ht,subset_closure hx⟩)
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  intro t ht
  exact hG t ht x hx

set_option maxHeartbeats 2200000 in
theorem fixedIntrinsic : Spec.fixedIntrinsic := by
  intro d D hD l b u v g w a q K _ hv hg hw ha hq he ht hp hz
  let G := fun z : ℝ × Space (d+1) => (‖v z.1 z.2‖^2 + ‖g z.1 z.2‖^2)/2
  let B := fun z : ℝ × Space (d+1) =>
    (2 * inner ℝ (v z.1 z.2) (a z.1 z.2) + 2 * inner ℝ (g z.1 z.2) (w z.1 z.2))/2
  let E := fun t => ∫ x in D, G (t,x)
  have hG : ContinuousOn G K := ((hv.norm.pow 2).add (hg.norm.pow 2)).div_const 2
  have hB : ContinuousOn B K :=
    ((continuousOn_const.mul (hv.inner ha)).add (continuousOn_const.mul (hg.inner hw))).div_const 2
  have hder : ∀ s ∈ Ioo l b, ∀ x ∈ D, HasDerivAt (fun t => G (t,x)) (B (s,x)) s := by
    intro s hs x hx
    obtain ⟨hu,hv',hd,_,hw',_⟩ := hp s hs x hx
    have hh : HasDerivAt (fun t => g t x) (w s x) s := by
      rw [hw']
      apply (grad_time hu hv' ?_).congr_of_eventuallyEq
      · filter_upwards [Icc_mem_nhds hs.1 hs.2] with t h
        exact he t h hx
      filter_upwards [prod_mem_nhds (Ioo_mem_nhds hs.1 hs.2) (hD.isOpen.mem_nhds hx)] with z h
      exact ht _ h.1 _ (subset_closure h.2)
    exact (hd.norm_sq.add hh.norm_sq).div_const 2
  obtain ⟨hc,hd⟩ := traceCalculus hD.isOpen hD.bounded G B hG hB hder
  have hzero : ∀ s ∈ interior (Icc l b), HasDerivAt E 0 s := by
    rw [interior_Icc]
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    let p := fun i x => w s x i * g s x i + v s x * q i s x
    have slice {Y : Type} [TopologicalSpace Y] {f : ℝ → Space (d+1) → Y}
        (h : ContinuousOn (Function.uncurry f) K) : ContinuousOn (f s) (closure D) :=
      h.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨hs',hx⟩)
    have proj (i : Fin (d+1)) : Continuous (fun x : Space (d+1) => x i) :=
      PiLp.continuous_apply 2 _ i
    have pc (i) : ContinuousOn (p i) (closure D) :=
      (((proj i).comp_continuousOn (slice hw)).mul
        ((proj i).comp_continuousOn (slice hg))).add ((slice hv).mul (slice (hq i)))
    let J := fun x => v s x • g s x
    have dp (i) (x) (hx : x ∈ D) : DifferentiableAt ℝ (fun y => J y i) x ∧
        fderiv ℝ (fun y => J y i) x (coordinate _ i) = p i x := by
      obtain ⟨hu,hv',_,_,hw',hq'⟩ := hp s hs x hx
      have hvs : ContDiffAt ℝ 1 (v s) x := hv'.comp x (contDiffAt_const.prodMk contDiffAt_id)
      have hgs : ContDiffAt ℝ 1 (g s) x := by
        apply ((spatialGradient_contDiffAt hu).comp x
          (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq
        filter_upwards [hD.isOpen.mem_nhds hx] with y hy
        exact he s hs' hy
      have hgi : DifferentiableAt ℝ (fun y => g s y i) x :=
        (differentiableAt_piLp 2).mp (hgs.differentiableAt (by simp)) i
      have hh := (hvs.differentiableAt (by simp)).hasFDerivAt.mul hgi.hasFDerivAt
      refine ⟨hh.differentiableAt,?_⟩
      change fderiv ℝ (v s * fun y => g s y i) x _ = _
      unfold p
      rw [hh.fderiv, hw', hq']
      simp [spatialGradient]
      ring
    have ip (i) : (∫ x in D, p i x) = 0 := by
      apply integralDirectional hD (coordinate _ i) (fun y => J y i) _
        ((slice hv).mul ((proj i).comp_continuousOn (slice hg))) _ (pc i) (dp i)
      intro x hx
      have hh : HasDerivAt (fun t => u t x) 0 s := by
        apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht'
        exact hz t ht' x hx
      simp [J,(ht s hs x (frontier_subset_closure hx)).unique hh]
    have hj : (∫ x in D, B (s,x)) = 0 := by
      calc
        _ = ∫ x in D, ∑ i, p i x := by
          apply setIntegral_congr_fun hD.isOpen.measurableSet
          intro x hx
          have hsum : divergence J x = ∑ i, p i x := Finset.sum_congr rfl fun i _ => (dp i x hx).2
          have heq : J =ᶠ[𝓝 x] (fun y => waveEnergyFlux 1 u v (s,y)) := by
            rw [flux_real]
            filter_upwards [hD.isOpen.mem_nhds hx] with y hy
            simp only [J,he s hs' hy]
          change B (s,x) = ∑ i, p i x
          rw [← hsum, show divergence J x = divergence (fun y => waveEnergyFlux 1 u v (s,y)) x by
            apply Finset.sum_congr rfl
            intro i _
            have hcomp : (fun y => J y i) =ᶠ[𝓝 x] (fun y => waveEnergyFlux 1 u v (s,y) i) :=
              heq.mono fun y h => congrArg (fun z : Space (d+1) => z i) h
            rw [hcomp.fderiv_eq]]
          obtain ⟨hu,hv',_,ha',hw',_⟩ := hp s hs x hx
          have hsu : ContDiffAt ℝ 2 (u s) x := hu.comp x (contDiffAt_const.prodMk contDiffAt_id)
          have hsv : ContDiffAt ℝ 1 (v s) x := hv'.comp x (contDiffAt_const.prodMk contDiffAt_id)
          dsimp only [B]
          rw [show divergence (fun y => waveEnergyFlux 1 u v (s,y)) x = _ from spatial_waveFlux_divergence 1 hsu hsv,ha',hw',he s hs' hx,PiLp.inner_apply]
          simp [spatialGradient, RCLike.inner_apply, mul_comm, laplacian]
          ring
        _ = 0 := by
          rw [integral_finsetSum _ (fun i _ =>
            ((pc i).integrableOn_compact hD.bounded.isCompact_closure).mono_set subset_closure)]
          simp [ip]
    rw [← hj]
    exact hd s hs
  have hf : DifferentiableOn ℝ E (interior (Icc l b)) :=
    fun s hs => (hzero s hs).differentiableAt.differentiableWithinAt
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc l b) hc hf
    (fun s hs => (hzero s hs).deriv.ge)
  have hn := antitoneOn_of_deriv_nonpos (convex_Icc l b) hc hf
    (fun s hs => (hzero s hs).deriv.le)
  intro E' t h
  have hl : l ∈ Icc l b := ⟨le_rfl,h.1.trans h.2⟩
  have eq (s) (hs : s ∈ Icc l b) : E' s = E s := by
    apply setIntegral_congr_fun hD.isOpen.measurableSet
    intro x hx
    simp only [G,he s hs hx]
  rw [eq t h,eq l hl]
  exact le_antisymm (hn hl h h.1) (hm hl h h.1)

end FourVolumes.EQ01.C05_07
