import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.WeakEndMeans
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyCuspMeasure
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyFoundation
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace LocalUniformity.Eisenstein.WeakEndMeans

open Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff Matrix ENNReal
open Complex
attribute [local instance] ZEnergySpec.torusBorel
open ZQuotientSpec ZEnergySpec ZSeriesSpec ZContinuationSpec ZEnergyCuspMeasureSpec
open KubSpec (Group)

noncomputable section
set_option synthInstance.maxHeartbeats 200000

local instance orbitBorel (H : Subgroup Group) : MeasurableSpace (OrbitSpace H) :=
  borel (OrbitSpace H)

set_option maxHeartbeats 1200000
private def firstOrder (r : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv φ t - r * φ t

private theorem firstOrder_test_solution {a b r : ℝ}
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ Set.Ioi a) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Set.Ioi a ∧
      Set.EqOn (firstOrder r ψ) φ (Set.Iio b) := by
  obtain ⟨c, hca, hc⟩ : ∃ c : ℝ, a < c ∧ ∀ x ∈ tsupport φ, c < x := by
    by_cases hne : (tsupport φ).Nonempty
    · obtain ⟨x, hx, hmin⟩ := hcφ.exists_isMinOn hne continuous_id.continuousOn
      refine ⟨(a + x) / 2, by have hax : a < x := hsφ hx; linarith, ?_⟩
      intro y hy
      have hxy : x ≤ y := hmin hy
      have hax : a < x := hsφ hx
      linarith
    · exact ⟨a + 1, by linarith, fun x hx => (hne ⟨x, hx⟩).elim⟩
  let f := fun x : ℝ => Real.exp (-r * x) * φ x
  let P := fun x : ℝ => ∫ t in c..x, f t
  have hf : ContDiff ℝ ∞ f := (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hφ
  have hp (x : ℝ) : HasDerivAt P (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
      hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  have hP : ContDiff ℝ ∞ P := contDiff_infty_iff_deriv.mpr
    ⟨fun x => (hp x).differentiableAt, by rw [show deriv P = f from funext fun x => (hp x).deriv]; exact hf⟩
  let W := fun x : ℝ => Real.exp (r * x) * P x
  let η := fun x : ℝ => Real.smoothTransition (b + 1 - x)
  let ψ := fun x : ℝ => η x * W x
  have hW : ContDiff ℝ ∞ W := (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hP
  have hη : ContDiff ℝ ∞ η :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hsupport : tsupport ψ ⊆ Set.Icc c (b + 1) := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra! h
    have hx' : ψ x ≠ 0 := hx
    apply hx'
    by_cases hxc : x < c
    · have hpzero : P x = 0 := by
        rw [← intervalIntegral.integral_zero (a := c) (b := x) (E := ℝ) (μ := volume)]
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_ge hxc.le] at ht
        have htc : t ≤ c := ht.2
        have ht₀ : φ t = 0 := image_eq_zero_of_notMem_tsupport (fun hts => (hc t hts).not_ge htc)
        simp [f, ht₀]
      simp [ψ, W, hpzero]
    · have hxb : b + 1 < x := by
        have : c ≤ x := le_of_not_gt hxc
        by_contra! hle
        exact h ⟨this, hle⟩
      simp [ψ, η, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hxb.le)]
  refine ⟨ψ, hη.mul hW, isCompact_Icc.of_isClosed_subset isClosed_closure hsupport,
    fun x hx => hca.trans_le (hsupport hx).1, ?_⟩
  intro x hx
  have hηW : ψ =ᶠ[𝓝 x] W := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with t ht
    have ht' : t < b := ht
    simp [ψ, η, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ b + 1 - t)]
  have hderiv : HasDerivAt W
      (Real.exp (r * x) * r * P x + Real.exp (r * x) * f x) x := by
    change HasDerivAt ((fun x => Real.exp (r * x)) * P) _ x
    simpa only [id_eq, mul_one] using (((hasDerivAt_id x).const_mul r).exp.mul (hp x))
  have hprod : Real.exp (r * x) * Real.exp (-r * x) = 1 := by
    rw [← Real.exp_add, show r * x + -r * x = 0 by ring, Real.exp_zero]
  change deriv ψ x - r * ψ x = φ x
  rw [hηW.deriv_eq, hηW.eq_of_nhds, hderiv.deriv]
  dsimp [W, f]
  calc
    _ = (Real.exp (r * x) * Real.exp (-r * x)) * φ x := by ring
    _ = φ x := by rw [hprod, one_mul]

/-- A function of height alone has only a vertical coordinate derivative. -/
private theorem partial_height {f : ℝ → ℂ} {p : Hyperbolic.Coordinates}
    {v : ℂ} (hf : HasDerivAt f v (p 2)) (i : Fin 3) :
    Hyperbolic.partialDerivative i (fun q => f (q 2)) p =
      if i = 2 then v else 0 := by
  have hh := hf.hasFDerivAt.comp p (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) p)
  change fderiv ℝ (f ∘ fun q : Hyperbolic.Coordinates => q 2) p _ = _
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  by_cases hi : i = 2
  · subst i
    simp
  · simp [hi]

open private act_upper act_mul act_one smooth_action from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuotient

/-- Extend a smooth height test by zero from one end. Its support stays
inside the end because the height test has compact support in the open
height interval and the horizontal torus is compact. -/
theorem end_height_smooth_test {H : Subgroup Group} {m : Integer} {T : ℝ}
    (geom : QuotientCharts H) (e : End H m T) (φ : ℝ → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ Set.Ioi T) :
    ∃ u : OrbitSpace H → ℂ, SmoothTest u ∧
      (∀ z y, u (e.coord (z, y)).val = φ y.val) ∧
      tsupport u ⊆ cuspRegion H e.representative T := by
  classical
  let R := cuspRegion H e.representative T
  let u (x : OrbitSpace H) : ℂ :=
    if hx : x ∈ R then φ (e.coord.symm ⟨x, hx⟩).2.val else 0
  have hval (z : ℂ ⧸ e.lattice) (y : Set.Ioi T) : u (e.coord (z, y)).val = φ y.val := by
    have hy : (e.coord (z, y)).val ∈ R := (e.coord (z, y)).property
    simp only [u, dite_eq_left hy, Subtype.coe_eta, Homeomorph.symm_apply_apply]
  have hoff : ∀ x ∉ R, u x = 0 := by
    intro x hx
    exact dite_eq_right hx
  let : T2Space (OrbitSpace H) := geom.1
  let : CompactSpace (ℂ ⧸ e.lattice) := e.lattice_at.2.1
  let I : Set (Set.Ioi T) := Subtype.val ⁻¹' tsupport φ
  let K : Set (OrbitSpace H) :=
    (fun z : (ℂ ⧸ e.lattice) × Set.Ioi T => (e.coord z).val) '' (Set.univ ×ˢ I)
  have hI : IsCompact I :=
    (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr (by
      rw [Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.mpr hsφ]
      exact hcφ)
  have hK : IsCompact K :=
    (isCompact_univ.prod hI).image (continuous_subtype_val.comp e.coord.continuous)
  have hKR : K ⊆ R := by
    rintro _ ⟨z, _, rfl⟩
    exact (e.coord z).property
  have huK : Function.support u ⊆ K := by
    intro x hx
    have hxR : x ∈ R := by
      by_contra h
      exact hx (hoff x h)
    let z := e.coord.symm ⟨x, hxR⟩
    have hz : (e.coord z).val = x :=
      congrArg Subtype.val (e.coord.apply_symm_apply ⟨x, hxR⟩)
    refine ⟨z, ⟨Set.mem_univ _, subset_tsupport _ ?_⟩, hz⟩
    intro h
    exact hx (hz ▸ (hval z.1 z.2).trans h)
  refine ⟨u, ⟨hK.of_isClosed_subset isClosed_closure (closure_minimal huK hK.isClosed), ?_⟩,
    hval, (closure_minimal huK hK.isClosed).trans hKR⟩
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  let P : Upper := ⟨p, hp⟩
  by_cases hx : project H P ∈ R
  · obtain ⟨q, hq, w, hw, heq⟩ := hx
    obtain ⟨h, hh, hwp, _, _⟩ := geom.2.2.2 w P heq
    let g := e.representative
    let a := h * g
    have hap : integralAction a q.val = p := by
      rw [act_mul _ _ q.property, ← hw]
      exact hwp
    let height : Hyperbolic.Coordinates → ℝ := fun v => integralAction a⁻¹ v 2
    have hinv : integralAction a⁻¹ p = q.val := by
      rw [← hap, ← act_mul _ _ q.property, inv_mul_cancel, act_one q.property]
    have ht : T < height p := by dsimp [height]; rw [hinv]; exact hq
    have hsmooth : ContDiffAt ℝ ∞ height p :=
      (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).contDiffAt.comp p
        ((smooth_action a⁻¹ hp).1.of_le (by simp))
    have hnear : ∀ᶠ v in 𝓝 p, v ∈ Hyperbolic.upper ∧ T < height v :=
      (show ∀ᶠ v in 𝓝 p, v ∈ Hyperbolic.upper from
        (isOpen_lt continuous_const (continuous_apply 2)).mem_nhds hp).and
        (hsmooth.continuousAt (Ioi_mem_nhds ht))
    refine (hφ.contDiffAt.comp p hsmooth).congr_of_eventuallyEq ?_
    filter_upwards [hnear] with v hv
    let q' : Upper := ⟨integralAction a⁻¹ v, act_upper _ hv.1⟩
    let w' : Upper := ⟨integralAction g q'.val, act_upper _ q'.property⟩
    have hw' : integralAction h w'.val = v := by
      change integralAction h (integralAction g (integralAction a⁻¹ v)) = v
      rw [← act_mul _ _ (act_upper _ hv.1), ← act_mul a _ hv.1, mul_inv_cancel, act_one hv.1]
    have hproj : project H w' = project H (⟨v, hv.1⟩ : Upper) :=
      Quot.sound ⟨h, hh, hw'⟩
    rw [show liftScalar u v = u (project H ⟨v, hv.1⟩) by simp [liftScalar, hv.1],
      ← hproj, ← e.coord_lift q' hv.2 w' rfl, hval]
    rfl
  · have hxK : project H P ∉ K := fun hxK => hx (hKR hxK)
    have hopen : IsOpen {v : Upper | project H v ∉ K} :=
      hK.isClosed.isOpen_compl.preimage continuous_quot_mk
    have hopen' : IsOpen (Subtype.val '' {v : Upper | project H v ∉ K}) :=
      (isOpen_lt continuous_const (continuous_apply 2)).isOpenMap_subtype_val _ hopen
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hopen'.mem_nhds ⟨P, hxK, rfl⟩] with v hv
    obtain ⟨v', hv', rfl⟩ := hv
    have hz : u (project H v') = 0 := by
      by_contra h
      exact hv' (huK h)
    simpa [liftScalar, v'.property] using hz

private def heightLaplacian (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  -y ^ 2 * deriv (deriv φ) y + y * deriv φ y

private theorem heightLaplacian_smooth {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (heightLaplacian φ) := by
  have h₁ := (contDiff_infty_iff_deriv.mp hφ).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  exact ((contDiff_id.pow 2).neg.mul h₂).add (contDiff_id.mul h₁)

private theorem heightLaplacian_support (φ : ℝ → ℝ) :
    tsupport (heightLaplacian φ) ⊆ tsupport φ :=
  (tsupport_add _ _).trans (Set.union_subset
    (tsupport_mul_subset_right.trans (tsupport_deriv_subset.trans tsupport_deriv_subset))
    (tsupport_mul_subset_right.trans tsupport_deriv_subset))

private theorem height_integral_density {T : ℝ} (hT : 0 ≤ T) (F : ℝ → ℂ) :
    (∫ y : Set.Ioi T, F y.val ∂ZEnergyCuspMeasureSpec.heightVolume T) =
      ∫ y in Set.Ioi T, (1 / (y : ℂ) ^ 3) * F y := by
  unfold ZEnergyCuspMeasureSpec.heightVolume
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  rw [← integral_subtype_comap measurableSet_Ioi
    (fun y : ℝ => (1 / (y : ℂ) ^ 3) * F y)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  have hy : 0 < y.val := hT.trans_lt y.property
  change (ENNReal.ofReal (1 / y.val ^ 3)).toReal • F y.val = _
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / y.val ^ 3), Complex.real_smul]
  push_cast
  rfl

private theorem height_green_integral {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → ℂ} (hF : ContDiffOn ℝ 1 F (Set.Ioi T))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ Set.Ioi T) :
    (∫ y : Set.Ioi T, (y.val : ℂ) ^ 2 * deriv F y.val * ((deriv φ y.val : ℝ) : ℂ)
        ∂ZEnergyCuspMeasureSpec.heightVolume T) =
      ∫ y : Set.Ioi T, F y.val * (heightLaplacian φ y.val : ℂ)
        ∂ZEnergyCuspMeasureSpec.heightVolume T := by
  obtain ⟨a, b, hTa, hab, hK⟩ :
      ∃ a b : ℝ, T < a ∧ a < b ∧ tsupport φ ⊆ Set.Ioo a b := by
    by_cases hn : (tsupport φ).Nonempty
    · obtain ⟨u, hu, hmin⟩ := hcφ.exists_isMinOn hn continuous_id.continuousOn
      obtain ⟨v, hv, hmax⟩ := hcφ.exists_isMaxOn hn continuous_id.continuousOn
      have hTu : T < u := hsφ hu
      have huv : u ≤ v := hmin hv
      refine ⟨(T + u) / 2, v + 1, by linarith, by linarith, ?_⟩
      intro x hx
      have hux : u ≤ x := hmin hx
      have hxv : x ≤ v := hmax hx
      exact ⟨by linarith, by linarith⟩
    · refine ⟨T + 1, T + 2, by linarith, by linarith, ?_⟩
      exact fun x hx => (hn ⟨x, hx⟩).elim
  let v : ℝ → ℂ := fun y => ((deriv φ y : ℝ) : ℂ) / (y : ℂ)
  let v' : ℝ → ℂ := fun y => -((heightLaplacian φ y : ℝ) : ℂ) / (y : ℂ)^3
  have hv (y : ℝ) (hy : T < y) : HasDerivAt v (v' y) y := by
    have hpos : 0 < y := hT.trans_lt hy
    have hz : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have h₁ := (contDiff_infty_iff_deriv.mp hφ).2
    have hnum := (h₁.differentiable (by simp) y).hasDerivAt.ofReal_comp
    have hden : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := by
      simpa using (hasDerivAt_id y).ofReal_comp
    convert hnum.div hden hz using 1
    dsimp [v', heightLaplacian]
    push_cast
    field_simp
    ring
  have h₁ (y : ℝ) (hy : y ∉ tsupport φ) : v y = 0 := by
    simp [v, image_eq_zero_of_notMem_tsupport (fun h => hy (tsupport_deriv_subset h))]
  have h₂ (y : ℝ) (hy : y ∉ tsupport φ) : v' y = 0 := by
    simp [v', image_eq_zero_of_notMem_tsupport (fun h => hy (heightLaplacian_support φ h))]
  have hAB : Set.Icc a b ⊆ Set.Ioi T := fun y hy => hTa.trans_le hy.1
  have hF' : ContinuousOn (deriv F) (Set.Ioi T) :=
    hF.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hv' : ContinuousOn v' (Set.Ioi T) := by
    unfold v'
    exact ((continuous_ofReal.comp (heightLaplacian_smooth hφ).continuous).continuousOn.neg).div
      (continuous_ofReal.continuousOn.pow 3)
      (fun y hy => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hT.trans_lt hy).ne'))
  have hvc : ContinuousOn v (Set.Ioi T) := fun y hy => (hv y hy).continuousAt.continuousWithinAt
  have hkF : IntervalIntegrable (fun y => deriv F y * v y) volume a b :=
    ((hF'.mul hvc).mono
      (Set.uIcc_of_le hab.le ▸ hAB)).intervalIntegrable
  have hkv : IntervalIntegrable (fun y => F y * v' y) volume a b :=
    ((hF.continuousOn.mul hv').mono (Set.uIcc_of_le hab.le ▸ hAB)).intervalIntegrable
  have hdiff : ∀ y ∈ Set.Ioi T, HasDerivAt F (deriv F y) y :=
    fun y hy => ((hF.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt one_ne_zero).hasDerivAt
  have hgt : (∫ y in a..b, deriv F y * v y + F y * v' y) = 0 := by
    have hcalc := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
      (a := a) (b := b) (u := F) (v := v) (u' := deriv F) (v' := v')
      (hF.continuousOn.mono (Set.uIcc_of_le hab.le ▸ hAB))
      (hvc.mono
        (Set.uIcc_of_le hab.le ▸ hAB))
      (fun y hy => hdiff y (by rw [min_eq_left hab.le] at hy; exact hTa.trans hy.1))
      (fun y hy => hv y (by rw [min_eq_left hab.le] at hy; exact hTa.trans hy.1))
      ((hF'.mono (Set.uIcc_of_le hab.le ▸ hAB)).intervalIntegrable)
      ((hv'.mono (Set.uIcc_of_le hab.le ▸ hAB)).intervalIntegrable)
    rw [hcalc, h₁ a (fun h => (hK h).1.false), h₁ b (fun h => (hK h).2.false)]
    simp
  rw [intervalIntegral.integral_add hkF hkv] at hgt
  rw [height_integral_density hT (fun y : ℝ => (y : ℂ)^2 * deriv F y * ((deriv φ y : ℝ) : ℂ)),
    height_integral_density hT (fun y : ℝ => F y * (heightLaplacian φ y : ℂ))]
  have hTsub : Set.Ioc a b ⊆ Set.Ioi T := fun y hy => hTa.trans hy.1
  have hleft : (∫ y in Set.Ioi T, deriv F y * v y) = ∫ y in a..b, deriv F y * v y := by
    rw [intervalIntegral.integral_of_le hab.le]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hTsub
    intro y hy
    rw [h₁ y (fun h => hy.2 ⟨(hK h).1, (hK h).2.le⟩), mul_zero]
  have hright : (∫ y in Set.Ioi T, F y * v' y) = ∫ y in a..b, F y * v' y := by
    rw [intervalIntegral.integral_of_le hab.le]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hTsub
    intro y hy
    rw [h₂ y (fun h => hy.2 ⟨(hK h).1, (hK h).2.le⟩), mul_zero]
  calc
    _ = ∫ y in Set.Ioi T, deriv F y * v y := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      have hz : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hT.trans_lt hy).ne'
      dsimp [v]
      field_simp
    _ = -(∫ y in Set.Ioi T, F y * v' y) := by
      rw [hleft, hright]
      exact eq_neg_of_add_eq_zero_left hgt
    _ = _ := by
      rw [← integral_neg]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      dsimp [v']
      ring

open private energy_comp_action from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSpace
open private integralAction_det from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyFoundation

private theorem framed_energy {H : Subgroup Group} (d : VolumeFrame H)
    (u v : OrbitSpace H → ℂ) (p : Upper) :
    (∑ j : Fin 3, (smoothGradient d u p) j * star ((smoothGradient d v p) j)) =
      Hyperbolic.energy (liftScalar u) (liftScalar v) p.val := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := (d.frame p).map (Complex.ofRealHom : ℝ → ℂ)
  let U (i : Fin 3) := (p.val 2 : ℂ) * Hyperbolic.partialDerivative i (liftScalar u) p.val
  let V (i : Fin 3) := star ((p.val 2 : ℂ) * Hyperbolic.partialDerivative i (liftScalar v) p.val)
  have hA : Aᵀ * A = 1 := by
    have hh := congrArg (Complex.ofRealHom.mapMatrix) (d.orthogonal p)
    change ((d.frame p)ᵀ.map (Complex.ofRealHom : ℝ → ℂ)) * A = 1
    simpa [A] using hh
  have hU (j : Fin 3) : smoothGradient d u p j = A.mulVec U j := by
    change (∑ i : Fin 3, (d.frame p j i : ℂ) * (p.val 2 : ℂ) *
      Hyperbolic.partialDerivative i (liftScalar u) p.val) = ∑ i, A j i * U i
    simp [A, U, mul_assoc]
  have hV (j : Fin 3) : star (smoothGradient d v p j) = A.mulVec V j := by
    change star (∑ i : Fin 3, (d.frame p j i : ℂ) * (p.val 2 : ℂ) *
      Hyperbolic.partialDerivative i (liftScalar v) p.val) = ∑ i, A j i * V i
    simp [A, V, star_sum, star_mul, mul_assoc, mul_comm, mul_left_comm]
  simp_rw [hU, hV]
  change A.mulVec U ⬝ᵥ A.mulVec V = _
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hA,
    Matrix.one_mulVec]
  unfold Hyperbolic.energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [U, V]
  simp only [map_mul, Complex.conj_ofReal]
  ring

private def liftEndHeight {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : End H m T) (w : ℂ) (y : ℝ) : Hyperbolic.Coordinates :=
  integralAction e.representative ![w.re, w.im, y]

private theorem liftEndHeight_contDiffAt {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : End H m T) (w : ℂ) (y : ℝ) (hy : 0 < y) :
    ContDiffAt ℝ ∞ (liftEndHeight e w) y := by
  have hp : (![(w.re), (w.im), y] : Hyperbolic.Coordinates) ∈ Hyperbolic.upper := hy
  refine ((smooth_action e.representative hp).1.of_le (by simp)).comp y ?_
  have h : ContDiff ℝ ∞ (fun y : ℝ => (![w.re, w.im, y] : Hyperbolic.Coordinates)) := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_id
  exact h.contDiffAt

private theorem end_gradient_pair {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : End H m T) (d : VolumeFrame H) {u v : OrbitSpace H → ℂ}
    (hu : SmoothTest u) (hv : SmoothTest v) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hvval : ∀ z y, v (e.coord (z, y)).val = (φ y.val : ℂ))
    (w : ℂ) (y : Set.Ioi T) (hT : 0 ≤ T) :
    let p : Upper := ⟨![w.re, w.im, y.val], hT.trans_lt y.property⟩
    let q : Upper := ⟨integralAction e.representative p.val, act_upper _ p.property⟩
    (∑ j : Fin 3, smoothGradient d u q j * star (smoothGradient d v q j)) =
      (y.val : ℂ)^2 * deriv (liftScalar u ∘ liftEndHeight e w) y.val * ((deriv φ y.val : ℝ) : ℂ) := by
  let p : Upper := ⟨![w.re, w.im, y.val], hT.trans_lt y.property⟩
  let a := integralAction e.representative
  let q : Upper := ⟨a p.val, act_upper _ p.property⟩
  have hopen : IsOpen Hyperbolic.upper := isOpen_lt continuous_const (continuous_apply 2)
  have huq := (hu.2.contDiffAt (hopen.mem_nhds q.property)).differentiableAt (by simp)
  have hvq := (hv.2.contDiffAt (hopen.mem_nhds q.property)).differentiableAt (by simp)
  have he : Hyperbolic.energy (liftScalar u ∘ a) (liftScalar v ∘ a) p.val =
      Hyperbolic.energy (liftScalar u) (liftScalar v) q.val :=
    energy_comp_action _ (integralAction_det e.representative) _ p.property _ _ huq hvq
  have hprofile : (liftScalar v ∘ a) =ᶠ[𝓝 p.val] (fun x => (φ (x 2) : ℂ)) := by
    have hhigh : IsOpen {r : Hyperbolic.Coordinates | T < r 2} :=
      isOpen_lt continuous_const (continuous_apply 2)
    filter_upwards [hhigh.mem_nhds (show p.val ∈ {r : Hyperbolic.Coordinates | T < r 2}
      from y.property)] with r hr
    have htr : T < r 2 := hr
    let r' : Upper := ⟨r, hT.trans_lt htr⟩
    let s : Upper := ⟨a r, act_upper _ r'.property⟩
    change liftScalar v s.val = _
    rw [show liftScalar v s.val = v (project H s) by simp [liftScalar, s.property],
      ← e.coord_lift r' htr s rfl, hvval]
  have hpart (i : Fin 3) :
      Hyperbolic.partialDerivative i (liftScalar v ∘ a) p.val =
        if i = 2 then ((deriv φ y.val : ℝ) : ℂ) else 0 := by
    unfold Hyperbolic.partialDerivative
    rw [hprofile.fderiv_eq]
    exact partial_height (p := p.val) ((hφ.differentiable (by simp) y.val).hasDerivAt.ofReal_comp) i
  have hline : HasDerivAt (fun t : ℝ => (![w.re, w.im, t] : Hyperbolic.Coordinates))
      (Pi.single 2 1) y.val := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa using hasDerivAt_const y.val w.re
    · simpa using hasDerivAt_const y.val w.im
    · exact hasDerivAt_id y.val
  have hac : DifferentiableAt ℝ a p.val := (smooth_action _ p.property).1.differentiableAt (by simp)
  have hdiff := huq.comp p.val hac
  have hchain := hdiff.hasFDerivAt.comp_hasDerivAt y.val hline
  have hder : deriv (liftScalar u ∘ liftEndHeight e w) y.val =
      Hyperbolic.partialDerivative 2 (liftScalar u ∘ a) p.val := hchain.deriv
  change (∑ j : Fin 3, smoothGradient d u q j * star (smoothGradient d v q j)) = _
  rw [framed_energy, ← he, Hyperbolic.energy, hder]
  simp [hpart, Fin.sum_univ_three, mul_assoc, p]

open private period_area from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyCuspMeasure

private theorem gradient_zero_off_support {H : Subgroup Group} (d : VolumeFrame H)
    (v : OrbitSpace H → ℂ) (p : Upper) (hp : project H p ∉ tsupport v) :
    smoothGradient d v p = 0 := by
  have hnear : liftScalar v =ᶠ[𝓝 p.val] (fun _ => 0) := by
    let U : Set Upper := project H ⁻¹' (tsupport v)ᶜ
    have hop : IsOpen U := isClosed_closure.isOpen_compl.preimage continuous_quot_mk
    have hu : IsOpen Hyperbolic.upper := isOpen_lt continuous_const (continuous_apply 2)
    filter_upwards [(hu.isOpenMap_subtype_val _ hop).mem_nhds ⟨p, hp, rfl⟩] with r hr
    obtain ⟨q, hq, rfl⟩ := hr
    simp [liftScalar, q.property, image_eq_zero_of_notMem_tsupport hq]
  apply PiLp.ext
  intro i
  change (∑ j : Fin 3, (d.frame p i j : ℂ) * (p.val 2 : ℂ) *
    Hyperbolic.partialDerivative j (liftScalar v) p.val) = 0
  simp [Hyperbolic.partialDerivative, hnear.fderiv_eq]

private theorem end_pullback {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : End H m T) (d : VolumeFrame H) (hgeo : Geometry H m) (hT : 2 ≤ T)
    (p : Period e) {f : OrbitSpace H → ℂ}
    (hf : IntegrableOn f (cuspRegion H e.representative T) d.measure) :
    Integrable (f ∘ cuspMap e) ((heightVolume T).prod e.horizontalMeasure) ∧
      (∫ x in cuspRegion H e.representative T, f x ∂d.measure) =
        p.covolume.toReal •
          ∫ x, (f ∘ cuspMap e) x ∂(heightVolume T).prod e.horizontalMeasure := by
  let μ := (heightVolume T).prod e.horizontalMeasure
  have hvol : Measure.map (cuspMap e) (p.covolume • μ) =
      d.measure.restrict (cuspRegion H e.representative T) := ZEnergy.cusp_volume e d p hgeo hT
  have hf₁ : Integrable f (Measure.map (cuspMap e) (p.covolume • μ)) := hvol ▸ hf
  have hme := (ZEnergy.cuspMap_measurable e).aemeasurable (μ := p.covolume • μ)
  have hf₂ := (integrable_map_measure hf₁.aestronglyMeasurable hme).mp hf₁
  have hp := period_area p
  refine ⟨(integrable_smul_measure hp.1.ne' hp.2.ne).mp hf₂, ?_⟩
  rw [← hvol, integral_map hme hf₁.aestronglyMeasurable, integral_smul_measure]
  rfl

private theorem end_integral_eq {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : End H m T) (d : VolumeFrame H) (hgeo : Geometry H m) (hT : 2 ≤ T)
    {G D : OrbitSpace H → ℂ} (hG : Integrable G d.measure) (hD : Integrable D d.measure)
    (hGo : Function.support G ⊆ cuspRegion H e.representative T)
    (hDo : Function.support D ⊆ cuspRegion H e.representative T)
    (hint : ∀ z : ℂ ⧸ e.lattice,
      (∫ y : Set.Ioi T, G (e.coord (z, y)).val ∂heightVolume T) =
        ∫ y : Set.Ioi T, D (e.coord (z, y)).val ∂heightVolume T) :
    ∫ x, G x ∂d.measure = ∫ x, D x ∂d.measure := by
  let : IsProbabilityMeasure e.horizontalMeasure := ⟨e.probability⟩
  let : SFinite (heightVolume T) := ZEnergy.heightVolume_sFinite T
  obtain ⟨p⟩ := ZEnergy.exists_horizontal_period e
  obtain ⟨hg, hg'⟩ := end_pullback e d hgeo hT p hG.integrableOn
  obtain ⟨hd, hd'⟩ := end_pullback e d hgeo hT p hD.integrableOn
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := cuspRegion H e.representative T)
      (f := G) (fun x hx => by_contra fun hn => hx (hGo hn)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := cuspRegion H e.representative T)
      (f := D) (fun x hx => by_contra fun hn => hx (hDo hn)),
    hg', hd', integral_prod_symm _ hg, integral_prod_symm _ hd]
  congr 1
  exact integral_congr_ae (Eventually.of_forall hint)

private theorem smooth_end_green {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : End H m T) (d : VolumeFrame H) (hgeo : Geometry H m) (hT : 2 ≤ T)
    {u v w : OrbitSpace H → ℂ} {g k : OrbitSpace H → Gradient}
    (hu : SmoothTest u) (hv : SmoothTest v)
    (hU : MemLp u 2 d.measure) (hW : MemLp w 2 d.measure)
    (hG : MemLp g 2 d.measure) (hK : MemLp k 2 d.measure)
    (hg : ∀ p : Upper, g (project H p) = smoothGradient d u p)
    (hk : ∀ p : Upper, k (project H p) = smoothGradient d v p)
    (hvs : tsupport v ⊆ cuspRegion H e.representative T)
    (hws : tsupport w ⊆ cuspRegion H e.representative T)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ Set.Ioi T)
    (hval : ∀ z y, v (e.coord (z, y)).val = (φ y.val : ℂ))
    (hlap : ∀ z y, w (e.coord (z, y)).val = (heightLaplacian φ y.val : ℂ)) :
    ⟪hK.toLp k, hG.toLp g⟫_ℂ = l2Pair (hU.toLp u) (hW.toLp w) := by
  let G : OrbitSpace H → ℂ := fun x => ∑ j : Fin 3, g x j * star (k x j)
  let D : OrbitSpace H → ℂ := fun x => u x * star (w x)
  have hGae : (fun x => ⟪(hK.toLp k) x, (hG.toLp g) x⟫_ℂ) =ᵐ[d.measure] G := by
    filter_upwards [hK.coeFn_toLp, hG.coeFn_toLp] with x hx hx'
    rw [hx, hx', PiLp.inner_apply]
    rfl
  have hDae : (fun x => ⟪(hW.toLp w) x, (hU.toLp u) x⟫_ℂ) =ᵐ[d.measure] D := by
    filter_upwards [hW.coeFn_toLp, hU.coeFn_toLp] with x hx hx'
    rw [hx, hx']
    rfl
  have hGo : Function.support G ⊆ cuspRegion H e.representative T := by
    intro x hx
    by_contra hn
    obtain ⟨p, rfl⟩ := Quot.exists_rep x
    have hnt : project H p ∉ tsupport v := fun h => hn (hvs h)
    exact hx (by simp [G, hk, gradient_zero_off_support d v p hnt])
  have hDo : Function.support D ⊆ cuspRegion H e.representative T := by
    intro x hx
    by_contra hn
    exact hx (by simp [D, image_eq_zero_of_notMem_tsupport (fun ht => hn (hws ht))])
  rw [l2Pair, L2.inner_def, L2.inner_def, integral_congr_ae hGae, integral_congr_ae hDae]
  refine end_integral_eq e d hgeo hT
    ((L2.integrable_inner (𝕜 := ℂ) _ _).congr hGae)
    ((L2.integrable_inner (𝕜 := ℂ) _ _).congr hDae) hGo hDo ?_
  intro z
  obtain ⟨a, rfl⟩ := (QuotientAddGroup.mk'_surjective e.lattice) z
  have hnonneg : 0 ≤ T := by linarith
  let F := liftScalar u ∘ liftEndHeight e a
  have hF : ContDiffOn ℝ 1 F (Set.Ioi T) := by
    intro y hy
    have hy₀ : 0 < y := hnonneg.trans_lt hy
    have hact := liftEndHeight_contDiffAt e a y hy₀
    have hyp : liftEndHeight e a y ∈ Hyperbolic.upper := act_upper _ hy₀
    have hup : IsOpen Hyperbolic.upper := isOpen_lt continuous_const (continuous_apply 2)
    exact (((hu.2.contDiffAt (hup.mem_nhds hyp)).comp y hact).of_le (by simp)).contDiffWithinAt
  have hGval (y : Set.Ioi T) : G (e.coord (QuotientAddGroup.mk a, y)).val =
      (y.val : ℂ)^2 * deriv F y.val * ((deriv φ y.val : ℝ) : ℂ) := by
    let p : Upper := ⟨![a.re, a.im, y.val], hnonneg.trans_lt y.property⟩
    let q : Upper := ⟨integralAction e.representative p.val, act_upper _ p.property⟩
    have hcoord : (e.coord (QuotientAddGroup.mk a, y)).val = project H q := by
      simpa [p, Hyperbolic.horizontal] using e.coord_lift p y.property q rfl
    rw [hcoord]
    simp only [G, hg q, hk q]
    exact end_gradient_pair e d hu hv hφ hval a y hnonneg
  have hDval (y : Set.Ioi T) : D (e.coord (QuotientAddGroup.mk a, y)).val =
      F y.val * (heightLaplacian φ y.val : ℂ) := by
    let p : Upper := ⟨![a.re, a.im, y.val], hnonneg.trans_lt y.property⟩
    let q : Upper := ⟨integralAction e.representative p.val, act_upper _ p.property⟩
    have hcoord : (e.coord (QuotientAddGroup.mk a, y)).val = project H q := by
      simpa [p, Hyperbolic.horizontal] using e.coord_lift p y.property q rfl
    rw [show D (e.coord (QuotientAddGroup.mk a, y)).val =
      u (e.coord (QuotientAddGroup.mk a, y)).val * star (w (e.coord (QuotientAddGroup.mk a, y)).val)
      from rfl, hlap, hcoord]
    simp [show F y.val = u (project H q) by
      change liftScalar u q.val = _; simp [liftScalar, q.property]]
  change (∫ y : Set.Ioi T, G (e.coord (QuotientAddGroup.mk a, y)).val
    ∂ZEnergyCuspMeasureSpec.heightVolume T) =
      ∫ y : Set.Ioi T, D (e.coord (QuotientAddGroup.mk a, y)).val
        ∂ZEnergyCuspMeasureSpec.heightVolume T
  rw [integral_congr_ae (Eventually.of_forall hGval),
    integral_congr_ae (Eventually.of_forall hDval)]
  exact height_green_integral hnonneg hF hφ hcφ hsφ

/-- The Green identity on a cusp for compactly supported height tests.
The identity extends from smooth graphs to the energy space by closure. -/
private theorem end_energy_green {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : End H m T) (d : VolumeFrame H) (hgeo : Geometry H m) (hT : 2 ≤ T)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ Set.Ioi T) :
    ∃ (v : EnergySpace d) (ψ η : OrbitSpace H → ℂ) (hη : MemLp η 2 d.measure),
      Represents v ψ ∧
      tsupport ψ ⊆ cuspRegion H e.representative T ∧ tsupport η ⊆ cuspRegion H e.representative T ∧
      (∀ z y, ψ (e.coord (z, y)).val = (φ y.val : ℂ)) ∧
      (∀ z y, η (e.coord (z, y)).val = (heightLaplacian φ y.val : ℂ)) ∧
      ∀ h : EnergySpace d, energyPair h v =
        l2Pair (scalarMap d h) (scalarMap d v) + l2Pair (scalarMap d h) (hη.toLp η) := by
  let Hφ : ℝ → ℂ := fun y => (φ y : ℂ)
  let HΔ : ℝ → ℂ := fun y => (heightLaplacian φ y : ℂ)
  have hs₁ : tsupport Hφ ⊆ tsupport φ :=
    tsupport_comp_subset (map_zero Complex.ofRealHom) φ
  have hs₂ : tsupport HΔ ⊆ tsupport φ :=
    (tsupport_comp_subset (map_zero Complex.ofRealHom) (heightLaplacian φ)).trans
      (heightLaplacian_support φ)
  obtain ⟨ψ, hψ, hval, hsψ⟩ := end_height_smooth_test hgeo.2.2.1 e Hφ
    (Complex.ofRealCLM.contDiff.comp hφ)
    (hcφ.of_isClosed_subset isClosed_closure hs₁) (hs₁.trans hsφ)
  obtain ⟨η, hηs, hlap, hsη⟩ := end_height_smooth_test hgeo.2.2.1 e HΔ
    (Complex.ofRealCLM.contDiff.comp (heightLaplacian_smooth hφ))
    (hcφ.of_isClosed_subset isClosed_closure hs₂) (hs₂.trans hsφ)
  have hη := ZEnergy.smoothTest_scalar_memLp hgeo.2.2.1 d hηs
  obtain ⟨k, hψL, hk, hkv⟩ := ZEnergy.smooth_graph H m hgeo d ψ hψ
  let v₀ : Ambient d := WithLp.toLp 2 (hψL.toLp ψ, hk.toLp k)
  have hv₀ : SmoothGraph d v₀ := ⟨ψ, k, hψL, hk, hψ, hkv, rfl⟩
  let v : EnergySpace d := ⟨v₀, (Submodule.le_topologicalClosure _)
    (Submodule.subset_span hv₀)⟩
  refine ⟨v, ψ, η, hη, hψL.coeFn_toLp, hsψ, hsη, hval, hlap, ?_⟩
  intro h
  let G : Ambient d →L[ℂ] ℂ := (innerSL ℂ (hk.toLp k)).comp (WithLp.sndL 2 ℂ _ _)
  let D : Ambient d →L[ℂ] ℂ := (innerSL ℂ (hη.toLp η)).comp (WithLp.fstL 2 ℂ _ _)
  have hcl : IsClosed {x : Ambient d | G x = D x} := isClosed_eq G.continuous D.continuous
  have hs : {x : Ambient d | SmoothGraph d x} ⊆ {x : Ambient d | G x = D x} := by
    rintro x ⟨u, g, hu, hg, hus, hgu, rfl⟩
    exact smooth_end_green e d hgeo hT hus hψ hu hη hg hk hgu hkv hsψ hsη hφ hcφ
      hsφ hval hlap
  have hmem : h.val ∈ closure {x : Ambient d | SmoothGraph d x} := by
    rw [← ZEnergy.energySubmodule_eq_closure]
    exact h.property
  have hp := closure_minimal hs hcl hmem
  change l2Pair (scalarMap d h) (scalarMap d v) + G h.val =
    l2Pair (scalarMap d h) (scalarMap d v) + D h.val
  exact congrArg (fun z => l2Pair (scalarMap d h) (scalarMap d v) + z) hp

/-- Solve the adjoint test equation below the height where the mean vanishes. -/
private theorem height_test_solution {T Y : ℝ} (hT : 0 < T)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ Set.Ioi T) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Set.Ioi T ∧
      Set.EqOn (fun y => (8 / 9 : ℝ) * φ y - heightLaplacian φ y) η (Set.Ioo T Y) := by
  let f := η ∘ Real.exp
  have hf : ContDiff ℝ ∞ f := hη.comp Real.contDiff_exp
  have hfs : tsupport f ⊆ Real.log '' tsupport η := by
    have hK := hcη.image_of_continuousOn (Real.continuousOn_log.mono fun x hx =>
      (show 0 < x from lt_trans hT (hsη hx)).ne')
    apply closure_minimal _ hK.isClosed
    intro t ht
    exact ⟨Real.exp t, subset_tsupport _ ht, Real.log_exp t⟩
  have hfc : HasCompactSupport f :=
    (hcη.image_of_continuousOn (Real.continuousOn_log.mono fun x hx =>
      (show 0 < x from lt_trans hT (hsη hx)).ne')).of_isClosed_subset isClosed_closure hfs
  have hfsub : tsupport f ⊆ Set.Ioi (Real.log T) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hfs hx
    exact Real.log_lt_log hT (hsη hy)
  obtain ⟨ψ, hψ, hcψ, hsψ, hψeq⟩ :=
    firstOrder_test_solution (r := (2 / 3 : ℝ)) (b := Real.log Y) hf hfc hfsub
  obtain ⟨ξ, hξ, hcξ, hsξ, hξeq⟩ :=
    firstOrder_test_solution (r := (4 / 3 : ℝ)) (b := Real.log Y) hψ hcψ hsψ
  let K := Real.exp '' tsupport ξ
  have hK : IsCompact K := hcξ.image Real.continuous_exp
  have hKsub : K ⊆ Set.Ioi T := by
    rintro _ ⟨t, ht, rfl⟩
    have hlt : Real.log T < t := hsξ ht
    exact (Real.log_lt_iff_lt_exp hT).mp hlt
  let φ : ℝ → ℝ := fun y => if T < y then ξ (Real.log y) else 0
  have hs : Function.support φ ⊆ K := by
    intro y hy
    have hn : φ y ≠ 0 := hy
    have hyT : T < y := by
      by_contra hh
      exact hn (ite_eq_right hh)
    refine ⟨Real.log y, subset_tsupport _ ?_, Real.exp_log (hT.trans hyT)⟩
    simpa [φ, hyT] using hn
  have hsc : tsupport φ ⊆ K := closure_minimal hs hK.isClosed
  have hloc (y : ℝ) (hy : T < y) : φ =ᶠ[𝓝 y] (ξ ∘ Real.log) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact ite_eq_left ht
  have hφ : ContDiff ℝ ∞ φ := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : T < y
    · exact (hξ.contDiffAt.comp y (Real.contDiffAt_log.mpr (hT.trans hy).ne')).congr_of_eventuallyEq (hloc y hy)
    · have hky : y ∉ K := fun hy' => hy (hKsub hy')
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hky] with t ht
      by_contra hz
      exact ht (hs hz)
  refine ⟨φ, hφ, hK.of_isClosed_subset isClosed_closure hsc, hsc.trans hKsub, ?_⟩
  intro y hy
  have hyT : T < y := hy.1
  have hyp : 0 < y := hT.trans hyT
  have hlog : Real.log y < Real.log Y := Real.log_lt_log hyp hy.2
  have hder (t : ℝ) (ht : T < t) : HasDerivAt φ (deriv ξ (Real.log t) / t) t := by
    have hd := (hξ.differentiable (by simp) (Real.log t)).hasDerivAt
    simpa only [div_eq_mul_inv] using
      (hd.comp t (Real.hasDerivAt_log (hT.trans ht).ne')).congr_of_eventuallyEq (hloc t ht)
  have hξ₁ := (contDiff_infty_iff_deriv.mp hξ).2
  have hraw := (((hξ₁.differentiable (by simp) (Real.log y)).hasDerivAt.comp y
    (Real.hasDerivAt_log hyp.ne')).div (hasDerivAt_id y) hyp.ne')
  have hdder : HasDerivAt (deriv φ)
      ((deriv (deriv ξ) (Real.log y) * y⁻¹ * y - deriv ξ (Real.log y)) / y^2) y := by
    have hh : deriv φ =ᶠ[𝓝 y] (deriv ξ ∘ Real.log / id) := by
      filter_upwards [Ioi_mem_nhds hyT] with t ht
      exact (hder t ht).deriv
    simpa only [id_eq, Function.comp_apply, mul_one] using hraw.congr_of_eventuallyEq hh
  have hEq : firstOrder (4 / 3 : ℝ) ξ =ᶠ[𝓝 (Real.log y)] ψ := by
    filter_upwards [Iio_mem_nhds hlog] with t ht
    exact hξeq ht
  have hfactor : firstOrder (2 / 3 : ℝ) (firstOrder (4 / 3 : ℝ) ξ) (Real.log y) =
      η y := by
    unfold firstOrder at ⊢
    change deriv (firstOrder (4 / 3 : ℝ) ξ) (Real.log y) -
      (2 / 3 : ℝ) * firstOrder (4 / 3 : ℝ) ξ (Real.log y) = _
    rw [hEq.deriv_eq, hEq.eq_of_nhds]
    change firstOrder (2 / 3 : ℝ) ψ (Real.log y) = _
    rw [hψeq hlog]
    exact congrArg η (Real.exp_log hyp)
  rw [← hfactor]
  change (8 / 9 : ℝ) * φ y - heightLaplacian φ y =
    firstOrder (2 / 3 : ℝ) (firstOrder (4 / 3 : ℝ) ξ) (Real.log y)
  unfold heightLaplacian firstOrder
  rw [hdder.deriv, (hder y hyT).deriv,
    show φ y = ξ (Real.log y) from ite_eq_left hyT,
    deriv_fun_sub (hξ₁.differentiable (by simp) _) ((hξ.differentiable (by simp) _).const_mul _),
    deriv_const_mul _ (hξ.differentiable (by simp) _)]
  field_simp
  ring



open private height_density_measurable from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyCuspMeasure

private theorem heightVolume_finite {T : ℝ} (hT : 0 < T) :
    IsFiniteMeasure (heightVolume T) := by
  apply (integrable_const_iff_isFiniteMeasure (c := (1 : ℝ)) one_ne_zero).mp
  unfold heightVolume
  rw [integrable_withDensity_iff_integrable_smul' (height_density_measurable T) (by simp)]
  have hpow := (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp
    (integrableOn_Ioi_rpow_of_lt (a := (-3 : ℝ)) (by norm_num) hT)
  refine hpow.congr (Eventually.of_forall fun y => ?_)
  have hy : 0 < y.val := hT.trans y.property
  change y.val ^ (-3 : ℝ) = (ENNReal.ofReal (1 / y.val ^ 3)).toReal • (1 : ℝ)
  rw [Real.rpow_neg hy.le, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, mul_one, one_div]
  exact congrArg Inv.inv (by simp)

private theorem height_ae_iff {T : ℝ} (hT : 0 ≤ T) {P : Set.Ioi T → Prop} :
    (∀ᵐ y ∂heightVolume T, P y) ↔
      ∀ᵐ y ∂Measure.comap (Subtype.val : Set.Ioi T → ℝ) volume, P y := by
  unfold heightVolume
  rw [ae_withDensity_iff (height_density_measurable T)]
  refine ⟨fun h => h.mono fun y hy => hy ?_, fun h => h.mono fun _ hy _ => hy⟩
  have hpos : 0 < y.val := hT.trans_lt y.property
  exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)

private theorem ae_zero_of_height_tests {T : ℝ} (hT : 0 ≤ T)
    {f : Set.Ioi T → ℂ} (hf : Integrable f (heightVolume T))
    (htest : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioi T → (∫ y : Set.Ioi T, η y.val • f y ∂heightVolume T) = 0) :
    ∀ᵐ y ∂heightVolume T, f y = 0 := by
  let F := Function.extend (Subtype.val : Set.Ioi T → ℝ) f 0
  have hF (y : Set.Ioi T) : F y.val = f y := Subtype.val_injective.extend_apply _ _ _
  let g : ℝ → ℂ := fun y => (1 / y ^ 3 : ℝ) • F y
  have hgi : IntegrableOn g (Set.Ioi T) := by
    apply (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr
    have hd := (integrable_withDensity_iff_integrable_smul' (height_density_measurable T)
      (by simp)).mp hf
    refine hd.congr (Eventually.of_forall fun y => ?_)
    have hy : 0 < y.val := hT.trans_lt y.property
    change (ENNReal.ofReal (1 / y.val ^ 3)).toReal • f y = (1 / y.val ^ 3 : ℝ) • F y.val
    rw [hF, ENNReal.toReal_ofReal (by positivity)]
  have hz : ∀ᵐ y ∂volume, y ∈ Set.Ioi T → g y = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hgi.locallyIntegrableOn
    intro η hη hcη hsη
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi T)
      (fun y hy => by rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hsη h)), zero_smul])]
    rw [← integral_subtype_comap measurableSet_Ioi (fun y => η y • g y)]
    rw [← htest η hη hcη hsη]
    unfold heightVolume
    rw [integral_withDensity_eq_integral_toReal_smul (height_density_measurable T) (by simp)]
    apply integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hy : 0 < y.val := hT.trans_lt y.property
    change η y.val • ((1 / y.val ^ 3 : ℝ) • F y.val) =
      (ENNReal.ofReal (1 / y.val ^ 3)).toReal • (η y.val • f y)
    rw [hF, ENNReal.toReal_ofReal (by positivity), smul_comm]
  rw [← ae_restrict_iff' measurableSet_Ioi, ae_restrict_iff_subtype measurableSet_Ioi] at hz
  apply (height_ae_iff hT).mpr
  filter_upwards [hz] with y hy
  have hy' : 0 < y.val := hT.trans_lt y.property
  have hg : (1 / y.val ^ 3 : ℝ) • f y = 0 := by simpa only [g, hF] using hy
  exact (smul_eq_zero.mp hg).resolve_left (by positivity)

private theorem radial_pairing {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : End H m T) (d : VolumeFrame H) (hgeo : Geometry H m) (hT : 2 ≤ T)
    (p : Period e) (u v : ScalarL2 d) {ψ : OrbitSpace H → ℂ}
    (hψ : (fun x => v x) =ᵐ[d.measure] ψ)
    (hsψ : tsupport ψ ⊆ cuspRegion H e.representative T)
    (φ : ℝ → ℝ) (hval : ∀ z y, ψ (e.coord (z, y)).val = (φ y.val : ℂ)) :
    let f := fun y : Set.Ioi T => φ y.val • horizontalMean e (fun x => u x) y
    Integrable f (heightVolume T) ∧
      l2Pair u v = p.covolume.toReal • ∫ y : Set.Ioi T, f y ∂heightVolume T := by
  let : IsProbabilityMeasure e.horizontalMeasure := ⟨e.probability⟩
  let : SFinite (heightVolume T) := ZEnergy.heightVolume_sFinite T
  let G := fun x => u x * star (ψ x)
  have hGae : (fun x => ⟪v x, u x⟫_ℂ) =ᵐ[d.measure] G := by
    filter_upwards [hψ] with x hx
    rw [hx]
    rfl
  have hG := (L2.integrable_inner (𝕜 := ℂ) v u).congr hGae
  obtain ⟨hp, hp'⟩ := end_pullback e d hgeo hT p hG.integrableOn
  have hrad (y : Set.Ioi T) :
      (∫ z, (G ∘ cuspMap e) (y, z) ∂e.horizontalMeasure) =
        φ y.val • horizontalMean e (fun x => u x) y := by
    simp only [G, Function.comp_apply, cuspMap, hval, Complex.star_def, Complex.conj_ofReal]
    simp_rw [mul_comm _ (φ y.val : ℂ)]
    rw [integral_const_mul, Complex.real_smul]
    rfl
  refine ⟨hp.integral_prod_left.congr (Eventually.of_forall hrad), ?_⟩
  rw [l2Pair, L2.inner_def, integral_congr_ae hGae,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := cuspRegion H e.representative T) (fun x hx => by
        have hz := image_eq_zero_of_notMem_tsupport (fun hn => hx (hsψ hn))
        simp [G, hz]), hp', integral_prod _ hp, integral_congr_ae (Eventually.of_forall hrad)]

/-- The horizontal mean of a full weak eigenfunction vanishes throughout each
end if it vanishes almost everywhere above the cutoff height. -/
theorem weak_end_means : WeakEndMeansSpec.weakEndMeansStatement := by
  intro H m hgeo T hT d e h hzero heig i
  let E := e.endAt i
  let f := horizontalMean E (fun x => scalarMap d h x)
  change ∀ᵐ y ∂heightVolume T, f y = 0
  have hTp : 0 < T := by linarith
  let : IsFiniteMeasure (heightVolume T) := heightVolume_finite hTp
  let : IsProbabilityMeasure E.horizontalMeasure := ⟨E.probability⟩
  obtain ⟨p⟩ := ZEnergy.exists_horizontal_period E
  have hp := period_area p
  let R := cuspRegion H E.representative T
  have hv := ZEnergy.cusp_volume E d p hgeo hT
  let μ := (heightVolume T).prod E.horizontalMeasure
  let : IsFiniteMeasure (d.measure.restrict R) := by
    change IsFiniteMeasure (d.measure.restrict (cuspRegion H E.representative T))
    rw [← hv]
    have : IsFiniteMeasure (p.covolume • μ) := ⟨by
      rw [Measure.smul_apply]
      exact ENNReal.mul_lt_top hp.2 (measure_lt_top μ _)⟩
    exact Measure.isFiniteMeasure_map (p.covolume • μ) (cuspMap E)
  have hu : IntegrableOn (fun x => scalarMap d h x) R d.measure :=
    ((Lp.memLp (scalarMap d h)).restrict R).integrable (by norm_num)
  have hf : Integrable f (heightVolume T) :=
    (end_pullback E d hgeo hT p hu).1.integral_prod_left
  apply ae_zero_of_height_tests hTp.le hf
  intro η hη hcη hsη
  obtain ⟨φ, hφ, hcφ, hsφ, hsolve⟩ :=
    height_test_solution hTp (Y := 2 * T) hη hcη hsη
  obtain ⟨v, ψ, w, hw, hvψ, hsψ, hsw, hψval, hwval, hgreen⟩ :=
    end_energy_green E d hgeo hT hφ hcφ hsφ
  obtain ⟨hiφ, hpairφ⟩ := radial_pairing E d hgeo hT p (scalarMap d h) (scalarMap d v)
    hvψ hsψ φ hψval
  obtain ⟨hiΔ, hpairΔ⟩ := radial_pairing E d hgeo hT p (scalarMap d h) (hw.toLp w)
    hw.coeFn_toLp hsw (heightLaplacian φ) hwval
  rw [Complex.real_smul] at hpairφ hpairΔ
  have heq := heig v
  unfold WeakEquation at heq
  rw [hgreen h, show eigenvalue criticalParameter = (8 / 9 : ℂ) by
    norm_num [eigenvalue, ZContinuationCutoffSpec.eigenvalue, criticalParameter],
    show l2Pair (0 : ScalarL2 d) (scalarMap d v) = 0 by simp [l2Pair], hpairφ, hpairΔ] at heq
  have hc : (p.covolume.toReal : ℂ) ≠ 0 := by
    exact_mod_cast (ENNReal.toReal_pos hp.1.ne' hp.2.ne).ne'
  have hrel :
      (8 / 9 : ℂ) * (∫ y : Set.Ioi T, φ y.val • f y ∂heightVolume T) -
        (∫ y : Set.Ioi T, heightLaplacian φ y.val • f y ∂heightVolume T) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hc
    linear_combination -heq
  have htestφ : (∫ y : Set.Ioi T, ((8 / 9 : ℝ) * φ y.val - heightLaplacian φ y.val) • f y
      ∂heightVolume T) = 0 := by
    simp_rw [sub_smul, mul_smul]
    have hiφ' : Integrable (fun y : Set.Ioi T => φ y.val • f y) (heightVolume T) := hiφ
    have hiΔ' : Integrable (fun y : Set.Ioi T => heightLaplacian φ y.val • f y)
        (heightVolume T) := hiΔ
    change (∫ y : Set.Ioi T, ((8 / 9 : ℝ) • (fun y : Set.Ioi T => φ y.val • f y)) y -
      heightLaplacian φ y.val • f y ∂heightVolume T) = 0
    rw [integral_sub (hiφ'.smul (8 / 9 : ℝ)) hiΔ']
    simp only [Pi.smul_apply]
    rw [integral_smul (μ := heightVolume T) (8 / 9 : ℝ)
      (fun y : Set.Ioi T => φ y.val • f y), Complex.real_smul]
    push_cast
    exact hrel
  have htail : ∀ᵐ y ∂(heightVolume T).restrict {y | 2 * T < y.val}, f y = 0 := by
    rw [ZEnergy.height_null T hT]
    exact hzero i
  have htail' : ∀ᵐ y ∂heightVolume T, 2 * T < y.val → f y = 0 :=
    (ae_restrict_iff' (s := {y : Set.Ioi T | 2 * T < y.val})
      (measurable_subtype_coe measurableSet_Ioi)).mp htail
  have hboundary : ∀ᵐ y ∂heightVolume T, y.val ≠ 2 * T := by
    apply (height_ae_iff hTp.le).mpr
    exact (ae_restrict_iff_subtype measurableSet_Ioi).mp
      (ae_mono Measure.restrict_le_self (volume.ae_ne (2 * T)))
  rw [← htestφ]
  apply integral_congr_ae
  filter_upwards [htail', hboundary] with y hy hy'
  rcases lt_or_gt_of_ne hy' with hlt | hgt
  · exact congrArg (fun t : ℝ => t • f y) (hsolve ⟨y.property, hlt⟩).symm
  · simp [hy hgt]

end
end LocalUniformity.Eisenstein.WeakEndMeans
