import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.ParameterImage
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpConjugacy
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FirstVariation
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PeriodicDensity
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.HomeomorphismDerivative
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Topology.Connected.TotallyDisconnected
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter MeasureTheory Function D12Complex Topology
open scoped ENNReal ContDiff

namespace YeChenExp

open Specs.YeChenExp.ParameterImage
open Specs.YeChenExp.Field (InvariantLineFieldOn)
open private finiteHomeomorph from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpConjugacy
open private smooth_weakGradient weak_partial_pairing_unrestricted
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.VectorRightInverse
open private integrable_test continuous_column compact_column from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CauchyWeak

private theorem finite_image_ne_infty (H : Sphere ≃ₜ Sphere)
    (hi : H sphereInfty = sphereInfty) (z : ℂ) :
    H (sphereFinite z) ≠ sphereInfty := by
  intro hz
  have h := H.injective (hz.trans hi.symm)
  cases h

theorem commuting_motion_fixes_julia : commuting_motion_fixes_julia_type := by
  intro c L hc D h0 hcont hspace hcomm t ht
  have h0D : 0 ∈ D := Metric.mem_ball_self zero_lt_one
  have hper (p : ℕ) (z : ℂ) (hz : Specs.YeChenExp.Exp.PeriodicPoint c p z) : L t z = z := by
    let S : Set ℂ := {w | (f c)^[p] w = w}
    have hcomm' (s) (hs : s ∈ D) (w) : L s (f c w) = f c (L s w) := hcomm s hs w
    have hmaps : MapsTo (fun s => L s z) D S := by
      intro s hs
      have hiter (n : ℕ) (w : ℂ) : L s ((f c)^[n] w) = (f c)^[n] (L s w) := by
        induction n with
        | zero => rfl
        | succ n ih => rw [iterate_succ_apply', hcomm' s hs, ih, iterate_succ_apply']
      exact (hiter p z).symm.trans (congrArg (L s) hz.2)
    exact ((convex_ball (0 : ℂ) 1).isPreconnected.constant_of_mapsTo
      (periodic_fiber_discrete hc hz.1) (hcont z) hmaps ht h0D).trans (congrFun h0 z)
  refine ⟨hper, ?_⟩
  rw [← repelling_periodic_dense hc]
  exact closure_minimal (fun z ⟨p, hp⟩ => hper p z hp.1)
    (isClosed_eq (hspace t ht) continuous_id)

private theorem weak_partial_sub_plane {u v dx dy : ℂ → ℂ} {e : ℂ}
    (hu : HasWeakPartialOn univ e u dx) (hv : HasWeakPartialOn univ e v dy) :
    HasWeakPartialOn univ e (u - v) (dx - dy) := by
  refine ⟨isOpen_univ, hu.2.1.sub hv.2.1, hu.2.2.1.sub hv.2.2.1, ?_⟩
  intro φ hφ
  have testInt {w : ℂ → ℂ} (hw : LocallyIntegrableOn w univ planeArea) :=
    integrable_test (locallyIntegrableOn_univ.mp hw) hφ.1.continuous hφ.2.1
  have partInt {w : ℂ → ℂ} (hw : LocallyIntegrableOn w univ planeArea) :
      Integrable (fun z => w z * fderiv ℝ φ z e) planeArea :=
    integrable_test (locallyIntegrableOn_univ.mp hw)
      (continuous_column e hφ.1) (compact_column e hφ.2.1)
  simp only [Measure.restrict_univ, Pi.sub_apply, sub_mul]
  rw [integral_sub (testInt hu.2.2.1) (testInt hv.2.2.1),
    integral_sub (partInt hu.2.1) (partInt hv.2.1),
    weak_partial_pairing_unrestricted hu hφ, weak_partial_pairing_unrestricted hv hφ]
  ring

private theorem weak_gradient_sub_plane {u v dx dy ex ey : ℂ → ℂ}
    (hu : HasWeakGradientOn univ u dx dy) (hv : HasWeakGradientOn univ v ex ey) :
    HasWeakGradientOn univ (u - v) (dx - ex) (dy - ey) :=
  ⟨fun K hK hKU => (hu.1 K hK hKU).sub (hv.1 K hK hKU),
    fun K hK hKU => (hu.2.1 K hK hKU).sub (hv.2.1 K hK hKU),
    fun K hK hKU => (hu.2.2.1 K hK hKU).sub (hv.2.2.1 K hK hKU),
    weak_partial_sub_plane hu.2.2.2.1 hv.2.2.2.1,
    weak_partial_sub_plane hu.2.2.2.2 hv.2.2.2.2⟩

private theorem line_field_not_ae_zero {c : ℂ} {μ : ℂ → ℂ}
    (hμ : InvariantLineFieldOn (f c) (J c) μ) :
    ¬ (μ =ᵐ[planeArea.restrict (J c)] 0) := by
  obtain ⟨_, E, hE, hmE, hpE, habs⟩ := hμ.1
  intro hzero
  have hzE := hzero.filter_mono (ae_mono (Measure.restrict_mono hE le_rfl))
  have hmod := ae_restrict_of_ae (s := E) habs
  have he : ∀ᵐ z ∂planeArea.restrict E, False := by
    filter_upwards [hzE, hmod, ae_restrict_mem₀ hmE] with z hz hnorm hzmem
    simp [show μ z = 0 from hz, hzmem] at hnorm
  exact hpE.ne' (ae_restrict_eq_bot.mp (eventually_false_iff_eq_bot.mp he))

theorem fixed_julia_solution : fixed_julia_solution_type := by
  intro c t μ H L hsol hfix
  let e := finiteHomeomorph H hsol.2.1
  have hLe : (e : ℂ → ℂ) = L := rfl
  have hLc : Continuous L := e.continuous
  have hdom : chartMapDomain H .finite .finite = univ := by
    ext z
    exact iff_of_true ⟨trivial, finite_image_ne_infty H hsol.2.1 z⟩ trivial
  have hw : SolvesBeltramiOn (chartMapDomain H .finite .finite) L (fun z => t * μ z) :=
    hsol.2.2.2.2 .finite .finite
  rw [hdom] at hw
  obtain ⟨dx, dy, hg, hbel⟩ := hw
  change HasWeakGradientOn univ L dx dy at hg
  have hid : HasWeakGradientOn univ (id : ℂ → ℂ) (fun _ => 1) (fun _ => Complex.I) := by
    simpa using smooth_weakGradient (U := univ) isOpen_univ
      (contDiff_id.contDiffOn : ContDiffOn ℝ ∞ (id : ℂ → ℂ) univ)
  have hz := WeakLevel.weak_gradient_zero_on_level (hLc.sub continuous_id).continuousOn
    (weak_gradient_sub_plane hg hid) 0
  have hsub : J c ⊆ univ ∩ (L - id) ⁻¹' {0} :=
    fun z hz => ⟨trivial, sub_eq_zero.mpr (hfix hz)⟩
  have hcols : ∀ᵐ z ∂planeArea.restrict (J c), dx z = 1 ∧ dy z = Complex.I := by
    filter_upwards [hz.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))] with z hz
    exact ⟨sub_eq_zero.mp hz.1, sub_eq_zero.mp hz.2⟩
  have hemb : IsOpenEmbedding (fun z : (univ : Set ℂ) => L z) := by
    rw [← hLe]
    exact e.isOpenEmbedding.comp (isOpen_univ.isOpenEmbedding_subtypeVal)
  have hdiff := ae_homeomorphism_hasFDerivAt hemb hg
  refine ⟨?_, ?_⟩
  · filter_upwards [hcols, hdiff.filter_mono
        (ae_mono (Measure.restrict_mono (subset_univ _) le_rfl))] with z hz hd
    rw [hz.1, hz.2] at hd
    convert hd using 1
    apply ContinuousLinearMap.ext
    intro w
    change w = w.re • (1 : ℂ) + w.im • Complex.I
    apply Complex.ext <;> simp [Complex.real_smul]
  · intro hμ
    by_contra ht
    apply line_field_not_ae_zero hμ
    filter_upwards [hcols, hbel.filter_mono
        (ae_mono (Measure.restrict_mono (subset_univ _) le_rfl))] with z hz hh
    change wirtingerBar (dx z) (dy z) = (t * μ z) * wirtinger (dx z) (dy z) at hh
    have hbar : wirtingerBar 1 Complex.I = 0 := by
      simp [Specs.YeChenExp.WeakData.wirtingerBar, Complex.I_mul_I]
    have hdz : wirtinger 1 Complex.I = 1 := by
      simp [Specs.YeChenExp.WeakData.wirtinger, Complex.I_mul_I]
    rw [hz.1, hz.2, hbar, hdz, mul_one] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left ht

private theorem weak_dbar_eq_columns {v dx dy μ : ℂ → ℂ}
    (hg : HasWeakGradientOn univ v dx dy) (he : HasWeakDbarOn univ v μ) :
    μ =ᵐ[planeArea] fun z => wirtingerBar (dx z) (dy z) := by
  have hx := hg.2.2.2.1
  have hy := hg.2.2.2.2
  have hloc : LocallyIntegrableOn (fun z => wirtingerBar (dx z) (dy z)) univ planeArea := by
    simpa only [Specs.YeChenExp.WeakData.wirtingerBar, div_eq_mul_inv, Pi.add_apply] using
      (hx.2.2.1.add (hy.2.2.1.continuousOn_mul continuousOn_const
        isOpen_univ.isLocallyClosed)).mul_continuousOn (g := fun _ => (2 : ℂ)⁻¹)
        continuousOn_const isOpen_univ.isLocallyClosed
  rw [← Measure.restrict_univ (μ := planeArea)]
  apply Mollify.ae_eq_of_tests isOpen_univ he.2.2.1 hloc
  intro φ hφ hc hs
  have ht : IsWeakTest univ φ := ⟨hφ, hc, hs⟩
  have hp := he.2.2.2 φ ht
  have h₁ := integrable_test (locallyIntegrableOn_univ.mp hx.2.2.1) hφ.continuous hc
  have h₂ := integrable_test (locallyIntegrableOn_univ.mp hy.2.2.1) hφ.continuous hc
  have hi (e : ℂ) : Integrable (fun z => v z * fderiv ℝ φ z e) planeArea :=
    integrable_test (locallyIntegrableOn_univ.mp he.2.1)
    (continuous_column e hφ) (compact_column e hc)
  have expand (a b w : ℂ) : wirtingerBar a b * w =
      (a * w + Complex.I * (b * w)) / 2 := by
    unfold wirtingerBar Specs.YeChenExp.WeakData.wirtingerBar
    ring
  simp only [Measure.restrict_univ] at hp ⊢
  rw [hp]
  simp_rw [mul_comm (v _) (wirtingerBar _ _), expand, mul_comm (fderiv ℝ φ _ _) (v _)]
  rw [integral_div, integral_div, integral_add (hi 1) ((hi Complex.I).const_mul _),
    integral_add h₁ (h₂.const_mul _), integral_const_mul, integral_const_mul,
    weak_partial_pairing_unrestricted hx ht, weak_partial_pairing_unrestricted hy ht]
  ring

private theorem vector_zero_on_julia {c : ℂ} {v : ℂ → ℂ} (hc : c ≠ 0)
    (hv : Continuous v) (h : ∀ z, v (f c z) = deriv (f c) z * v z) :
    EqOn v 0 (J c) := by
  have hiter (n : ℕ) (z : ℂ) : v ((f c)^[n] z) = deriv ((f c)^[n]) z * v z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', h, ih, ← mul_assoc]
      congr 1
      rw [iterate_succ']
      have ha := (hasDerivAt_f c ((f c)^[n] z)).comp z
        (hasDerivAt_iterate c n z).differentiableAt.hasDerivAt
      rw [ha.deriv, (hasDerivAt_f c ((f c)^[n] z)).deriv]
  change EqOn v 0 (Specs.YeChenExp.Julia.J c)
  rw [← repelling_periodic_dense hc]
  apply closure_minimal _ (isClosed_eq hv continuous_const)
  rintro z ⟨n, hn⟩
  change v z = 0
  have hvn := hiter n z
  have hreturn : (f c)^[n] z = z := hn.1.2
  rw [hreturn] at hvn
  by_contra hz
  have hderiv : deriv ((f c)^[n]) z = 1 :=
    mul_right_cancel₀ hz (hvn.symm.trans (one_mul _).symm)
  have hnorm : 1 < ‖deriv ((f c)^[n]) z‖ := hn.2
  simp [hderiv] at hnorm

theorem parameter_image : parameter_image_type := by
  intro c μ hc hμ D
  have h0D : 0 ∈ D := Metric.mem_ball_self zero_lt_one
  obtain ⟨H, hH0, hc0, hparam, hhol, hfamil⟩ := exp_normalized_conjugacy c μ hc hμ
  let L := fun t z => finiteCoordinate (H t (sphereFinite z))
  let c' := fun t => L t c
  have hL0 (z : ℂ) : L 0 z = z := by simp [L, hH0]
  have hsol (t) (ht : t ∈ D) := (hfamil t ht).1
  have hbound : BeltramiBound μ 1 := by
    obtain ⟨_, E, _, _, _, hmod⟩ := hμ.1
    filter_upwards [hmod] with z hz
    rw [show ‖μ z‖ = _ from hz]
    by_cases he : z ∈ E <;> simp [he]
  have hnear : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ D := Metric.ball_mem_nhds _ zero_lt_one
  have hnear' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ D := mem_nhdsWithin_of_mem_nhds hnear
  obtain ⟨V, hV, hVs, hVd, hVn, hlim⟩ := first_variation μ hμ.1.1 ⟨1, hbound⟩ H
    (hnear'.mono hsol)
  have hd (z : ℂ) : HasDerivAt (fun t => L t z) (V.finite z) 0 := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    have ht := (hlim .finite).2.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)
    apply ht.congr'
    exact Eventually.of_forall (fun t => by rw [slope_def_field, hL0, sub_zero]; rfl)
  have hconj (t) (ht : t ∈ D) (z) : L t (f c z) = f (c' t) (L t z) := by
    let e := finiteHomeomorph (H t) (hsol t ht).2.1
    have hl := (hfamil t ht).2.2.2.2 (e z)
    change e (f c (e.symm (e z))) = f (c' t) (e z) at hl
    change e (f c z) = f (c' t) (e z)
    simpa only [e.symm_apply_apply] using hl
  have heq (z : ℂ) :
      V.finite (f c z) = deriv (f c) z * V.finite z + V.finite c * Complex.exp z := by
    have hr := (hd c).mul ((Complex.hasDerivAt_exp (L 0 z)).comp 0 (hd z))
    have ha : (fun t => L t (f c z)) =ᶠ[𝓝 0] (fun t => c' t * Complex.exp (L t z)) :=
      hnear.mono (fun t ht => hconj t ht z)
    have he := (hd (f c z)).unique (hr.congr_of_eventuallyEq ha)
    rw [(hasDerivAt_f c z).deriv]
    simp only [Function.comp_apply, hL0] at he
    rw [he]
    unfold f
    ring
  have hne : V.finite c ≠ 0 := by
    intro hz
    have hv : Continuous V.finite := hV .finite
    have hfix := vector_zero_on_julia hc hv (fun z => by simp [heq z, hz])
    obtain ⟨dx, dy, hg⟩ := hVs .finite
    change HasWeakGradientOn univ V.finite dx dy at hg
    have hsub : J c ⊆ univ ∩ V.finite ⁻¹' {0} := fun z hz => ⟨trivial, hfix hz⟩
    have hcols := (WeakLevel.weak_gradient_zero_on_level hv.continuousOn hg 0).filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
    have hbar := weak_dbar_eq_columns hg (hVd .finite)
    apply line_field_not_ae_zero hμ
    filter_upwards [ae_restrict_of_ae (s := J c) hbar, hcols] with z hz hcol
    change μ z = wirtingerBar (dx z) (dy z) at hz
    simpa [hcol.1, hcol.2, Specs.YeChenExp.WeakData.wirtingerBar] using hz
  have hnconst : ¬ ∃ w, ∀ t ∈ D, c' t = w := by
    rintro ⟨w, hw⟩
    have hcomm (t) (ht : t ∈ D) (z) : L t (f c z) = f c (L t z) := by
      have hconstant : c' t = c := (hw t ht).trans ((hw 0 h0D).symm.trans hc0)
      rw [hconj t ht, hconstant]
    have hspace (t) (ht : t ∈ D) : Continuous (L t) :=
      (finiteHomeomorph (H t) (hsol t ht).2.1).continuous
    let t : ℂ := 2⁻¹
    have ht : t ∈ D := by
      change dist t 0 < 1
      rw [dist_zero_right, show ‖t‖ = (2 : ℝ)⁻¹ by simp [t]]
      norm_num
    have hfix := (commuting_motion_fixes_julia c L hc (funext hL0)
      (fun z => (hparam z).continuousOn) hspace hcomm t ht).2
    have ht0 := (fixed_julia_solution c t μ (H t) (hsol t ht) hfix).2 hμ
    exact (by norm_num [t] : t ≠ 0) ht0
  have hopen : IsOpen (c' '' D) :=
    ((hhol.analyticOnNhd Metric.isOpen_ball).is_constant_or_isOpen
      (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left hnconst D Subset.rfl Metric.isOpen_ball
  refine ⟨H, V, hH0, hc0, fun t ht => ⟨hsol t ht, (hfamil t ht).2.1, hconj t ht⟩,
    hV, hVs, hVd, hVn, hd, hd c, heq, hne, hhol, ?_, hopen, ⟨0, h0D, hc0⟩⟩
  by_contra! h
  exact hnconst ⟨c' 0, h⟩

end YeChenExp
