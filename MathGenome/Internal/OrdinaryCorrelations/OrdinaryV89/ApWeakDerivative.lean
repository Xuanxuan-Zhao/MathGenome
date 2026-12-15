import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApWeakDerivative
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

namespace OrdinaryV89.ApWeakDerivative

open Set Filter MeasureTheory Function
open scoped ContDiff Topology Interval

variable {𝕜 : Type*} [RCLike 𝕜]
variable {I : Set ℝ} {v g : ℝ → 𝕜}

private theorem tsupport_clm_comp {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : A →L[ℝ] B) (φ : ℝ → A) :
    tsupport (L ∘ φ) ⊆ tsupport φ :=
  closure_mono fun x hx ↦ fun h ↦ hx (by simp [h])

private theorem deriv_clm_comp {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : A →L[ℝ] B) {φ : ℝ → A} {x : ℝ} (hφ : DifferentiableAt ℝ φ x) :
    deriv (L ∘ φ) x = L (deriv φ x) :=
  (L.hasFDerivAt.comp_hasDerivAt x hφ.hasDerivAt).deriv

private theorem encloseCompact (hI : IsOpen I) (hord : OrdConnected I)
    {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) (hsub : K ⊆ I) :
    ∃ l r : ℝ, l < r ∧ K ⊆ Ioo l r ∧ Icc l r ⊆ I := by
  obtain ⟨m, hm⟩ := hK.exists_isLeast hne
  obtain ⟨M, hM⟩ := hK.exists_isGreatest hne
  obtain ⟨l', u', ⟨hl', hu'⟩, H⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hI.mem_nhds (hsub hm.1))
  obtain ⟨l, hll', hlm⟩ := exists_between hl'
  obtain ⟨l'', u'', ⟨hl'', hu''⟩, H'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hI.mem_nhds (hsub hM.1))
  obtain ⟨r, hMr, hru''⟩ := exists_between hu''
  exact ⟨l, r, hlm.trans ((hM.2 hm.1).trans_lt hMr),
    fun x hx ↦ ⟨hlm.trans_le (hm.2 hx), (hM.2 hx).trans_lt hMr⟩,
    hord.out (H ⟨hll', hlm.trans hu'⟩) (H' ⟨hl''.trans hMr, hru''⟩)⟩

private theorem encloseTest (hI : IsOpen I) (hord : OrdConnected I) {a : ℝ} (ha : a ∈ I)
    {φ : ℝ → 𝕜} (hφ : HasCompactSupport φ) (hs : tsupport φ ⊆ I) :
    ∃ l r : ℝ, l < r ∧ (insert a (tsupport φ)) ⊆ Ioo l r ∧ Icc l r ⊆ I :=
  encloseCompact hI hord (hφ.insert a) (insert_nonempty _ _) (insert_subset ha hs)

private theorem integrable_test_mul {φ : ℝ → 𝕜} (hc : ContinuousOn φ I) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ I) (hv : LocallyIntegrableOn v I) :
    Integrable (fun x ↦ φ x * v x) := by
  have hi := hv.integrableOn_compact_subset hs hk
  exact (hi.continuousOn_mul (hc.mono hs) hk).integrable_of_forall_notMem_eq_zero
    (fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])

/-- Real-valued tests determine the same weak derivative, including for complex
functions, by decomposing a scalar-valued test into its real and imaginary parts. -/
theorem hasWeakDerivative_iff_realTests (hv : LocallyIntegrableOn v I)
    (hg : LocallyIntegrableOn g I) :
    HasWeakDerivative I v g ↔
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I →
        (∫ x, deriv φ x • v x) = -(∫ x, φ x • g x) := by
  let L : ℝ →L[ℝ] 𝕜 := RCLike.ofRealCLM
  have hreal {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) (x : ℝ) :
      deriv (L ∘ φ) x = L (deriv φ x) := deriv_clm_comp L (hc.differentiable (by simp) x)
  constructor
  · intro h φ hc hk hs
    have hsup := tsupport_clm_comp L φ
    have H := h (L ∘ φ) (L.contDiff.comp hc)
      (hk.of_isClosed_subset (isClosed_tsupport _) hsup) (hsup.trans hs)
    simp_rw [hreal hc] at H
    simpa only [comp_apply, RCLike.real_smul_eq_coe_mul, L, RCLike.ofRealCLM_apply] using H
  · intro h φ hc hk hs
    let R : ℝ → ℝ := (RCLike.reCLM : 𝕜 →L[ℝ] ℝ) ∘ φ
    let J : ℝ → ℝ := (RCLike.imCLM : 𝕜 →L[ℝ] ℝ) ∘ φ
    have hR : ContDiff ℝ ∞ R := (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).contDiff.comp hc
    have hJ : ContDiff ℝ ∞ J := (RCLike.imCLM : 𝕜 →L[ℝ] ℝ).contDiff.comp hc
    have hsR : tsupport R ⊆ tsupport φ := tsupport_clm_comp _ _
    have hsJ : tsupport J ⊆ tsupport φ := tsupport_clm_comp _ _
    have hkR : HasCompactSupport R := hk.of_isClosed_subset (isClosed_tsupport _) hsR
    have hkJ : HasCompactSupport J := hk.of_isClosed_subset (isClosed_tsupport _) hsJ
    have heR := h R hR hkR (hsR.trans hs)
    have heJ := h J hJ hkJ (hsJ.trans hs)
    simp only [RCLike.real_smul_eq_coe_mul] at heR heJ
    have hsplit (x : ℝ) : φ x = L (R x) + L (J x) * RCLike.I := (RCLike.re_add_im _).symm
    have hdsplit (x : ℝ) : deriv φ x = L (deriv R x) + L (deriv J x) * RCLike.I := by
      have hd := hc.differentiable (by simp) x
      change deriv φ x =
        L (deriv ((RCLike.reCLM : 𝕜 →L[ℝ] ℝ) ∘ φ) x) +
          L (deriv ((RCLike.imCLM : 𝕜 →L[ℝ] ℝ) ∘ φ) x) * RCLike.I
      rw [deriv_clm_comp _ hd, deriv_clm_comp _ hd]
      exact (RCLike.re_add_im _).symm
    have htest {u : ℝ → ℝ} {z : ℝ → 𝕜} (hu : Continuous u) (hku : HasCompactSupport u)
        (hsu : tsupport u ⊆ I) (hz : LocallyIntegrableOn z I) :
        Integrable (fun x ↦ L (u x) * z x) :=
      integrable_test_mul (L.continuous.comp hu).continuousOn
        (hku.of_isClosed_subset (isClosed_tsupport _) (tsupport_clm_comp L u))
        ((tsupport_clm_comp L u).trans hsu) hz
    have hiR := htest hR.continuous hkR (hsR.trans hs) hg
    have hiJ := htest hJ.continuous hkJ (hsJ.trans hs) hg
    have hiDR := htest (hR.continuous_deriv (by simp)) hkR.deriv
      (tsupport_deriv_subset.trans (hsR.trans hs)) hv
    have hiDJ := htest (hJ.continuous_deriv (by simp)) hkJ.deriv
      (tsupport_deriv_subset.trans (hsJ.trans hs)) hv
    have hdecomp (x : ℝ) :
        deriv φ x * v x = L (deriv R x) * v x + (L (deriv J x) * v x) * RCLike.I := by
      rw [hdsplit]
      ring
    have hdecomp' (x : ℝ) :
        φ x * g x = L (R x) * g x + (L (J x) * g x) * RCLike.I := by
      rw [hsplit]
      ring
    simp_rw [hdecomp, hdecomp']
    rw [integral_add hiDR (hiDJ.mul_const _), integral_add hiR (hiJ.mul_const _),
      integral_mul_const, integral_mul_const]
    change (∫ x, (↑(deriv R x) : 𝕜) * v x) + (∫ x, (↑(deriv J x) : 𝕜) * v x) * RCLike.I =
      -((∫ x, (↑(R x) : 𝕜) * g x) + (∫ x, (↑(J x) : 𝕜) * g x) * RCLike.I)
    rw [heR, heJ]
    ring

private theorem integral_deriv_test {φ : ℝ → 𝕜} (hc : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) : (∫ x, deriv φ x) = 0 := by
  obtain ⟨l, r, hlr, hs, -⟩ :=
    encloseTest isOpen_univ ordConnected_univ (mem_univ 0) hk (subset_univ _)
  have hl : l ∉ tsupport φ := fun h ↦ (hs (mem_insert_of_mem _ h)).1.false
  have hr : r ∉ tsupport φ := fun h ↦ (hs (mem_insert_of_mem _ h)).2.false
  have hd := hc.continuous_deriv (by simp)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc l r)
    (fun x hx ↦ deriv_of_notMem_tsupport (fun h ↦ hx (Ioo_subset_Icc_self
      (hs (mem_insert_of_mem _ h))))),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr.le,
    intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hc.differentiable (by simp) x)
      (hd.intervalIntegrable l r), image_eq_zero_of_notMem_tsupport hr,
    image_eq_zero_of_notMem_tsupport hl, sub_zero]

private theorem exists_test_primitive (hI : IsOpen I) (hord : OrdConnected I) {a : ℝ} (ha : a ∈ I)
    {φ : ℝ → 𝕜} (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ I) (hzero : (∫ x, φ x) = 0) :
    ∃ Φ : ℝ → 𝕜, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧ tsupport Φ ⊆ I ∧ deriv Φ = φ := by
  obtain ⟨l, r, hlr, hsub, hinside⟩ := encloseTest hI hord ha hk hs
  let Φ : ℝ → 𝕜 := fun x ↦ ∫ t in l..x, φ t
  have hD (x : ℝ) : HasDerivAt Φ (φ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.continuous.intervalIntegrable _ _)
      hc.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuous.continuousAt
  have hderiv : deriv Φ = φ := funext fun x ↦ (hD x).deriv
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_infty_iff_deriv.mpr
    ⟨fun x ↦ (hD x).differentiableAt, hderiv ▸ hc⟩
  have hsupport : tsupport Φ ⊆ Icc l r := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra hnx
    have hs' : tsupport φ ⊆ Ioo l r := (subset_insert _ _).trans hsub
    have heq : Φ x = 0 := by
      simp only [mem_Icc, not_and_or, not_le] at hnx
      rcases hnx with hxl | hrx
      · rw [show Φ x = ∫ t in l..x, φ t from rfl, intervalIntegral.integral_of_ge hxl.le,
          setIntegral_eq_zero_of_forall_eq_zero]
        · simp
        · intro t ht
          exact image_eq_zero_of_notMem_tsupport (fun h ↦ (not_lt_of_ge ht.2) (hs' h).1)
      · rw [show Φ x = ∫ t in l..x, φ t from rfl,
          intervalIntegral.integral_of_le (hlr.trans hrx).le,
          setIntegral_eq_integral_of_forall_compl_eq_zero]
        · exact hzero
        · exact fun t ht ↦ image_eq_zero_of_notMem_tsupport (fun h ↦
            ht ⟨(hs' h).1, ((hs' h).2.trans hrx).le⟩)
    exact hx heq
  exact ⟨Φ, hΦ, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsupport,
    hsupport.trans hinside, hderiv⟩

private theorem exists_unit_test (hI : IsOpen I) {a : ℝ} (ha : a ∈ I) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ I ∧
      (∫ x, ψ x) = 1 := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds ha)
  let b : ContDiffBump a :=
    ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, ?_, b.integral_normed⟩
  rw [b.tsupport_normed_eq]
  exact (Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hball

theorem weakDerivativeZero : Spec.weakDerivativeZero := by
  intro 𝕜 _ I v hI hord hv hweak
  by_cases hne : I.Nonempty
  · obtain ⟨a, ha⟩ := hne
    obtain ⟨ψ, hcψ, hkψ, hsψ, hintψ⟩ := exists_unit_test hI ha
    let castTest (φ : ℝ → ℝ) : ℝ → 𝕜 := fun x ↦ RCLike.ofRealCLM (φ x)
    have hcastSupport (φ : ℝ → ℝ) : tsupport (castTest φ) ⊆ tsupport φ :=
      closure_mono fun x hx ↦ by
        change castTest φ x ≠ 0 at hx
        exact fun h ↦ hx (by simp [castTest, h])
    have hcastSmooth {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (castTest φ) :=
      (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).contDiff.comp hc
    have hcastCompact {φ : ℝ → ℝ} (hk : HasCompactSupport φ) :
        HasCompactSupport (castTest φ) :=
      hk.of_isClosed_subset (isClosed_tsupport _) (hcastSupport φ)
    have hcastIntegral {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
        (∫ x, castTest φ x) = RCLike.ofRealCLM (∫ x, φ x) :=
      (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).integral_comp_comm
        (hc.continuous.integrable_of_hasCompactSupport hk)
    let C : 𝕜 := ∫ x, castTest ψ x * v x
    refine ⟨C, (ae_restrict_iff' hI.measurableSet).mpr ?_⟩
    refine (hI.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hv.sub (locallyIntegrableOn_const C)) ?_).mono fun x hx hxI ↦ sub_eq_zero.mp (hx hxI)
    intro φ hc hk hs
    let m : 𝕜 := RCLike.ofRealCLM (∫ x, φ x)
    let χ : ℝ → 𝕜 := castTest φ - fun x ↦ m * castTest ψ x
    have hχc : ContDiff ℝ ∞ χ := (hcastSmooth hc).sub (contDiff_const.mul (hcastSmooth hcψ))
    have hkm : HasCompactSupport (fun x ↦ m * castTest ψ x) :=
      (hcastCompact hkψ).mul_left
    have hχk : HasCompactSupport χ := (hcastCompact hk).sub hkm
    have hms : tsupport (fun x ↦ m * castTest ψ x) ⊆ I :=
      tsupport_mul_subset_right.trans ((hcastSupport ψ).trans hsψ)
    have hχs : tsupport χ ⊆ I := by
      have hsub : tsupport χ ⊆ tsupport (castTest φ) ∪ tsupport (fun x ↦ m * castTest ψ x) := by
        apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
        intro x hx
        by_contra hn
        have hz₁ := image_eq_zero_of_notMem_tsupport (fun h ↦ hn (Or.inl h))
          (f := castTest φ)
        have hz₂ := image_eq_zero_of_notMem_tsupport (fun h ↦ hn (Or.inr h))
          (f := fun x ↦ m * castTest ψ x)
        exact hx (show castTest φ x - m * castTest ψ x = 0 by rw [hz₁, hz₂, sub_zero])
      exact hsub.trans (union_subset ((hcastSupport φ).trans hs) hms)
    have hχzero : (∫ x, χ x) = 0 := by
      rw [show (fun x ↦ χ x) = fun x ↦ castTest φ x - m * castTest ψ x from rfl,
        integral_sub ((hcastSmooth hc).continuous.integrable_of_hasCompactSupport (hcastCompact hk))
          ((contDiff_const.mul (hcastSmooth hcψ)).continuous.integrable_of_hasCompactSupport hkm),
        integral_const_mul, hcastIntegral hc hk, hcastIntegral hcψ hkψ, hintψ]
      simp [m]
    obtain ⟨Φ, hΦc, hΦk, hΦs, hΦd⟩ :=
      exists_test_primitive hI hord ha hχc hχk hχs hχzero
    have htest := hweak Φ hΦc hΦk hΦs
    rw [hΦd] at htest
    have hiv := integrable_test_mul (hcastSmooth hc).continuous.continuousOn (hcastCompact hk)
      ((hcastSupport φ).trans hs) hv
    have hiψ := integrable_test_mul (hcastSmooth hcψ).continuous.continuousOn (hcastCompact hkψ)
      ((hcastSupport ψ).trans hsψ) hv
    have hrel : (∫ x, castTest φ x * v x) = m * C := by
      simp only [Pi.zero_apply, mul_zero, integral_zero, neg_zero] at htest
      simp only [χ, Pi.sub_apply, sub_mul, mul_assoc] at htest
      rw [integral_sub hiv (hiψ.const_mul m), integral_const_mul, sub_eq_zero] at htest
      exact htest
    change (∫ x, φ x • (v x - C)) = 0
    simp_rw [RCLike.real_smul_eq_coe_mul]
    change (∫ x, castTest φ x * (v x - C)) = 0
    simp_rw [mul_sub]
    rw [integral_sub hiv (((hcastSmooth hc).continuous.integrable_of_hasCompactSupport
      (hcastCompact hk)).mul_const C), hrel, integral_mul_const, hcastIntegral hc hk,
      sub_self]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨0, by simp [Filter.EventuallyEq]⟩


private theorem intervalIntegrable_of_mem (hord : OrdConnected I)
    (hg : LocallyIntegrableOn g I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    IntervalIntegrable g volume a b :=
  (hg.integrableOn_compact_subset
    (hord.uIcc_subset ha hb) isCompact_uIcc).intervalIntegrable

private theorem primitive_continuousOn (hI : IsOpen I) (hord : OrdConnected I)
    {a : ℝ} (ha : a ∈ I) (hg : LocallyIntegrableOn g I) :
    ContinuousOn (fun x ↦ ∫ t in a..x, g t) I := by
  intro x hx
  obtain ⟨l, r, hlr, hs, hsub⟩ :=
    encloseCompact hI hord (isCompact_singleton.insert a) (insert_nonempty _ _)
      (insert_subset ha (singleton_subset_iff.mpr hx))
  have hl := hsub (left_mem_Icc.mpr hlr.le)
  have hr := hsub (right_mem_Icc.mpr hlr.le)
  have hai := hs (mem_insert a {x})
  have hxi := hs (mem_insert_of_mem a (mem_singleton x))
  have hcont := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_of_mem hord hg hl hr)
    (by rw [uIcc_of_le hlr.le]; exact Ioo_subset_Icc_self hai)
  rw [uIcc_of_le hlr.le] at hcont
  exact ((hcont x (Ioo_subset_Icc_self hxi)).continuousAt
    (Icc_mem_nhds hxi.1 hxi.2)).continuousWithinAt

theorem weakDerivativePrimitive : Spec.weakDerivativePrimitive := by
  intro 𝕜 _ I g a hI hord ha hg
  refine ⟨(primitive_continuousOn hI hord ha hg).locallyIntegrableOn hI.measurableSet, ?_⟩
  intro φ hc hk hs
  obtain ⟨l, r, hlr, ht, hsub⟩ := encloseTest hI hord ha hk hs
  have ht' : tsupport φ ⊆ Ioo l r := (subset_insert _ _).trans ht
  have hl := hsub (left_mem_Icc.mpr hlr.le)
  have hgK := hg.integrableOn_compact_subset hsub isCompact_Icc
  let μ : Measure ℝ := volume.restrict (Icc l r)
  let F : ℝ → ℝ → 𝕜 := fun x t ↦ (Iic x).indicator g t * deriv φ x
  have hDc := hc.continuous_deriv (by simp)
  have hint : Integrable (uncurry F) (μ.prod μ) := by
    have hb : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    have hprod := (hDc.integrableOn_Icc (μ := volume) (a := l) (b := r)).mul_prod hgK
    convert hprod.indicator hb using 1
    ext p
    by_cases h : p.2 ≤ p.1
    · simp [F, h, mul_comm, uncurry]
    · simp [F, h, uncurry]
  have hleft : ∀ᵐ x ∂μ, (∫ t, F x t ∂μ) =
      deriv φ x * (∫ t in l..x, g t) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := l) (b := r))]
      with x hx
    simp only [F, integral_mul_const]
    change (∫ t, (Iic x).indicator g t ∂(volume.restrict (Icc l r))) * deriv φ x = _
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      show Iic x ∩ Icc l r = Icc l x by
        ext t
        simp only [mem_inter_iff, mem_Iic, mem_Icc]
        constructor
        · exact fun h ↦ ⟨h.2.1, h.1⟩
        · exact fun h ↦ ⟨h.2, h.1, h.2.trans hx.2⟩,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.1, mul_comm]
  have hright : ∀ᵐ t ∂μ, (∫ x, F x t ∂μ) = -(φ t * g t) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := l) (b := r))]
      with t htK
    have hf : (fun x ↦ F x t) = (Ici t).indicator (fun x ↦ g t * deriv φ x) := by
      funext x
      by_cases hx : t ≤ x <;> simp [F, hx]
    have hφr : φ r = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (ht' h).2.false
    rw [hf]
    change (∫ x, (Ici t).indicator (fun x ↦ g t * deriv φ x) x ∂(volume.restrict (Icc l r))) = _
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      show Ici t ∩ Icc l r = Icc t r by
        ext x
        simp only [mem_inter_iff, mem_Ici, mem_Icc]
        constructor
        · exact fun h ↦ ⟨h.1, h.2.2⟩
        · exact fun h ↦ ⟨h.1, htK.1.trans h.1, h.2⟩,
      integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le htK.2,
      intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hc.differentiable (by simp) x)
        (hDc.intervalIntegrable t r), hφr, zero_sub, mul_neg, mul_comm (g t)]
  have hswap := (integral_congr_ae hleft).symm.trans
    ((integral_integral_swap hint).trans (integral_congr_ae hright))
  -- Changing the lower endpoint from l to a adds a constant.
  let Fₐ : ℝ → 𝕜 := fun x ↦ ∫ t in a..x, g t
  let A : 𝕜 := ∫ t in l..a, g t
  have hanchor : ∀ᵐ x ∂μ, deriv φ x * (∫ t in l..x, g t) =
      deriv φ x * A + deriv φ x * Fₐ x := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := l) (b := r))]
      with x hx
    rw [show (∫ t in l..x, g t) = A + Fₐ x from
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_mem hord hg hl ha)
        (intervalIntegrable_of_mem hord hg ha (hsub hx))).symm, mul_add]
  have hzero : (∫ x, deriv φ x ∂μ) = 0 := by
    rw [show (∫ x, deriv φ x ∂μ) = ∫ x, deriv φ x from
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦
        deriv_of_notMem_tsupport (fun h ↦ hx (Ioo_subset_Icc_self (ht' h)))),
      integral_deriv_test hc hk]
  have hA : Integrable (fun x ↦ deriv φ x * A) μ :=
    (hDc.integrableOn_Icc (μ := volume) (a := l) (b := r)).mul_const A
  have hF : Integrable (fun x ↦ deriv φ x * Fₐ x) μ :=
    (hDc.continuousOn.mul ((primitive_continuousOn hI hord ha hg).mono hsub)).integrableOn_Icc
  rw [integral_congr_ae hanchor, integral_add hA hF,
    integral_mul_const, hzero, zero_mul, zero_add, integral_neg] at hswap
  change (∫ x, deriv φ x * Fₐ x) = -(∫ x, φ x * g x)
  have hrestrict₁ : (∫ x, deriv φ x * Fₐ x ∂μ) = ∫ x, deriv φ x * Fₐ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      rw [deriv_of_notMem_tsupport (fun h ↦ hx (Ioo_subset_Icc_self (ht' h))), zero_mul])
  have hrestrict₂ : (∫ x, φ x * g x ∂μ) = ∫ x, φ x * g x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (Ioo_subset_Icc_self (ht' h))), zero_mul])
  rw [← hrestrict₁, ← hrestrict₂]
  exact hswap


theorem weakDerivativeMul : Spec.weakDerivativeMul := by
  intro 𝕜 _ I b v g hI hb hv hg hweak φ hc hk hs
  let τ : ℝ → 𝕜 := φ * b
  have hτs : tsupport τ ⊆ tsupport φ := tsupport_mul_subset_left
  have hτc : ContDiff ℝ ∞ τ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ I
    · exact hc.contDiffAt.mul ((hb x hx).contDiffAt (hI.mem_nhds hx))
    · refine contDiff_const.contDiffAt.congr_of_eventuallyEq (f := fun _ ↦ (0 : 𝕜)) ?_
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds (show x ∉ tsupport φ from
        fun h ↦ hx (hs h))] with y hy
      change φ y * b y = 0
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hτd : ∀ x, deriv τ x = deriv φ x * b x + φ x * deriv b x := by
    intro x
    by_cases hx : x ∈ I
    · exact ((hc.differentiable (by simp) x).hasDerivAt.mul
        (((hb.differentiableOn (by simp)) x hx).differentiableAt (hI.mem_nhds hx)).hasDerivAt).deriv
    · have hn : x ∉ tsupport φ := fun h ↦ hx (hs h)
      rw [deriv_of_notMem_tsupport (fun h ↦ hn (hτs h)), deriv_of_notMem_tsupport hn,
        image_eq_zero_of_notMem_tsupport hn, zero_mul, zero_mul, zero_add]
  have hL := integrable_test_mul
    ((hc.continuous_deriv (by simp)).continuousOn.mul hb.continuousOn)
    hk.deriv.mul_right (tsupport_mul_subset_left.trans (tsupport_deriv_subset.trans hs)) hv
  have hR := integrable_test_mul
    (hc.continuous.continuousOn.mul (hb.continuousOn_deriv_of_isOpen hI (by simp)))
    hk.mul_right (tsupport_mul_subset_left.trans hs) hv
  have hG := integrable_test_mul (hc.continuous.continuousOn.mul hb.continuousOn)
    hk.mul_right (hτs.trans hs) hg
  have heq := hweak τ hτc hk.mul_right (hτs.trans hs)
  have hpoint (x : ℝ) :
      deriv τ x * v x = deriv φ x * (b x * v x) + φ x * deriv b x * v x := by
    rw [hτd, add_mul, mul_assoc (deriv φ x)]
  simp_rw [hpoint] at heq
  change (∫ x, deriv φ x * (b x * v x)) = -(∫ x, φ x * (deriv b x * v x + b x * g x))
  change Integrable (fun x ↦ φ x * deriv b x * v x) at hR
  change Integrable (fun x ↦ φ x * b x * g x) at hG
  have hL' : Integrable (fun x ↦ deriv φ x * (b x * v x)) := by
    simpa only [Pi.mul_apply, mul_assoc] using hL
  simp_rw [mul_add, ← mul_assoc (φ _)]
  rw [integral_add hR hG]
  rw [integral_add hL' hR] at heq
  change (∫ x, deriv φ x * (b x * v x)) + (∫ x, φ x * deriv b x * v x) =
    -(∫ x, φ x * b x * g x) at heq
  calc
    _ = _ := eq_sub_of_add_eq heq
    _ = _ := by abel


theorem HasWeakDerivative.congr {w h : ℝ → 𝕜} (hv : HasWeakDerivative I v g)
    (hI : MeasurableSet I) (hw : v =ᵐ[volume.restrict I] w)
    (hh : g =ᵐ[volume.restrict I] h) : HasWeakDerivative I w h := by
  intro φ hc hk hs
  have he₁ : (fun x ↦ deriv φ x * v x) =ᵐ[volume] fun x ↦ deriv φ x * w x := by
    filter_upwards [(ae_restrict_iff' hI).mp hw] with x hx
    by_cases hxi : x ∈ I
    · rw [hx hxi]
    · rw [deriv_of_notMem_tsupport (fun ht ↦ hxi (hs ht)), zero_mul, zero_mul]
  have he₂ : (fun x ↦ φ x * g x) =ᵐ[volume] fun x ↦ φ x * h x := by
    filter_upwards [(ae_restrict_iff' hI).mp hh] with x hx
    by_cases hxi : x ∈ I
    · rw [hx hxi]
    · rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hxi (hs ht)), zero_mul, zero_mul]
  rw [← integral_congr_ae he₁, ← integral_congr_ae he₂]
  exact hv φ hc hk hs

private theorem weakDerivative_sub {w h : ℝ → 𝕜}
    (hv : LocallyIntegrableOn v I) (hg : LocallyIntegrableOn g I)
    (hw : LocallyIntegrableOn w I) (hh : LocallyIntegrableOn h I)
    (hvg : HasWeakDerivative I v g) (hwh : HasWeakDerivative I w h) :
    HasWeakDerivative I (v - w) (g - h) := by
  intro φ hc hk hs
  have hi := fun {z : ℝ → 𝕜} hz ↦ integrable_test_mul hc.continuous.continuousOn hk hs
    (v := z) hz
  have hi' := fun {z : ℝ → 𝕜} hz ↦ integrable_test_mul
    (hc.continuous_deriv (by simp)).continuousOn hk.deriv (tsupport_deriv_subset.trans hs)
    (v := z) hz
  simp only [Pi.sub_apply, mul_sub]
  rw [integral_sub (hi' hv) (hi' hw), integral_sub (hi hg) (hi hh),
    hvg φ hc hk hs, hwh φ hc hk hs]
  abel

private theorem weakDerivative_add_const (C : 𝕜) (hv : LocallyIntegrableOn v I)
    (hvg : HasWeakDerivative I v g) : HasWeakDerivative I (fun x ↦ C + v x) g := by
  intro φ hc hk hs
  simp_rw [mul_add]
  rw [integral_add
    (((hc.continuous_deriv (by simp)).integrable_of_hasCompactSupport hk.deriv).mul_const C)
    (integrable_test_mul (hc.continuous_deriv (by simp)).continuousOn hk.deriv
      (tsupport_deriv_subset.trans hs) hv),
    integral_mul_const, integral_deriv_test hc hk, zero_mul, zero_add]
  exact hvg φ hc hk hs

private theorem exp_smooth (c : 𝕜) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ NormedSpace.exp (x • c)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((NormedSpace.exp_analytic (𝕂 := ℝ) (x • c)).contDiffAt).comp x
    (contDiff_id.smul contDiff_const).contDiffAt

private theorem exp_deriv (c : 𝕜) (x : ℝ) :
    deriv (fun t : ℝ ↦ NormedSpace.exp (t • c)) x = NormedSpace.exp (x • c) * c := by
  have H := (hasFDerivAt_exp_smul_const (𝕂 := ℝ) c x).hasDerivAt.deriv
  simpa [Algebra.smul_def] using H

private theorem exp_mul_exp_neg (c : 𝕜) (x : ℝ) :
    NormedSpace.exp (x • c) * NormedSpace.exp (x • (-c)) = 1 := by
  rw [← NormedSpace.exp_add, smul_neg, add_neg_cancel, NormedSpace.exp_zero]

theorem firstOrderSolutions : Spec.firstOrderSolutions := by
  intro 𝕜 _ I v f a c hI hord ha hv hf
  let E : ℝ → 𝕜 := fun x ↦ NormedSpace.exp (x • c)
  let N : ℝ → 𝕜 := fun x ↦ NormedSpace.exp (x • (-c))
  let G : ℝ → 𝕜 := fun x ↦ N x * f x
  let P : ℝ → 𝕜 := fun x ↦ ∫ t in a..x, G t
  have hE : ContDiff ℝ ∞ E := exp_smooth c
  have hN : ContDiff ℝ ∞ N := exp_smooth (-c)
  have hG : LocallyIntegrableOn G I := hf.continuousOn_mul hN.continuous.continuousOn hI.isLocallyClosed
  have hEF (x : ℝ) : E x * N x = 1 := exp_mul_exp_neg c x
  obtain ⟨hP, hDP⟩ := weakDerivativePrimitive hI hord ha hG
  constructor
  · intro hD
    have hw : LocallyIntegrableOn (fun x ↦ N x * v x) I :=
      hv.continuousOn_mul hN.continuous.continuousOn hI.isLocallyClosed
    have hCv : LocallyIntegrableOn (fun x ↦ c * v x + f x) I :=
      (hv.continuousOn_mul (g := fun _ ↦ c) continuousOn_const hI.isLocallyClosed).add hf
    have hDw := weakDerivativeMul hI hN.contDiffOn hv hCv hD
    have heq : (fun x ↦ deriv N x * v x + N x * (c * v x + f x)) = G := by
      funext x
      change deriv (fun t : ℝ ↦ NormedSpace.exp (t • (-c))) x * v x +
        N x * (c * v x + f x) = N x * f x
      rw [exp_deriv]
      change (N x * (-c)) * v x + N x * (c * v x + f x) = N x * f x
      ring
    rw [heq] at hDw
    have hd := weakDerivative_sub hw hG hP hG hDw hDP
    rw [sub_self G] at hd
    obtain ⟨C, hC⟩ := weakDerivativeZero hI hord (hw.sub hP) hd
    refine ⟨C, hC.mono fun x hx ↦ ?_⟩
    change N x * v x - P x = C at hx
    have haux := eq_add_of_sub_eq hx
    change v x = E x * (C + P x)
    rw [← haux, ← mul_assoc, hEF, one_mul]
  · rintro ⟨C, hC⟩
    let W : ℝ → 𝕜 := fun x ↦ C + P x
    have hW : LocallyIntegrableOn W I := (locallyIntegrableOn_const C).add hP
    have hDW : HasWeakDerivative I W G := weakDerivative_add_const C hP hDP
    have h := weakDerivativeMul hI hE.contDiffOn hW hG hDW
    have heq : (fun x ↦ deriv E x * W x + E x * G x) =
        fun x ↦ c * (E x * W x) + f x := by
      funext x
      change deriv (fun t : ℝ ↦ NormedSpace.exp (t • c)) x * W x +
        E x * (N x * f x) = c * (E x * W x) + f x
      rw [exp_deriv, ← mul_assoc (E x) (N x), hEF, one_mul]
      change (E x * c) * W x + f x = c * (E x * W x) + f x
      ring
    rw [heq] at h
    exact h.congr hI.measurableSet hC.symm
      (hC.symm.mono fun x hx ↦ by
        change E x * W x = v x at hx
        change c * (E x * W x) + f x = c * v x + f x
        rw [hx])

end OrdinaryV89.ApWeakDerivative
