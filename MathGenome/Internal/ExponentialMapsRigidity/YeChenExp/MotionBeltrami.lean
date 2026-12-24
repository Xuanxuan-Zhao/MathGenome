import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MotionBeltrami
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MotionQC
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Weyl
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff

namespace YeChenExp

open Specs.YeChenExp.Base (planeArea)
open Specs.YeChenExp.Exp (Parameter f)
open Specs.YeChenExp.Field (InvariantCoefficient InvariantLineFieldOn pullback)
open Specs.YeChenExp.Julia (J)
open Specs.YeChenExp.MotionBeltrami (beltramiCoefficient_type
  conformal_exponential_conjugacy_type motion_beltrami_type)
open private ae_precomp from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws
open private wirtinger_source wirtingerBar_source wirtinger_mul_left wirtingerBar_mul_left
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakCoordinates

def beltramiCoefficient : beltramiCoefficient_type :=
  Specs.YeChenExp.MotionBeltrami.beltramiCoefficient

private theorem expFamily_hasDeriv (c z : ℂ) : HasDerivAt (f c) (f c z) z :=
  (Complex.hasDerivAt_exp z).const_mul c

private theorem expFamily_ne_zero (c : Parameter) (z : ℂ) : f c z ≠ 0 :=
  mul_ne_zero c.property (Complex.exp_ne_zero z)

private theorem expFamily_range (c : Parameter) : range (f c) = ({0} : Set ℂ)ᶜ := by
  ext w
  change (∃ z, f c z = w) ↔ w ≠ 0
  constructor
  · rintro ⟨z, rfl⟩
    exact expFamily_ne_zero c z
  · intro hw
    refine ⟨Complex.log (w / c), ?_⟩
    change (c : ℂ) * Complex.exp (Complex.log (w / c)) = w
    rw [Complex.exp_log (div_ne_zero hw c.property), mul_comm, div_mul_cancel₀ _ c.property]

theorem conformal_exponential_conjugacy : conformal_exponential_conjugacy_type := by
  intro c d H hhol hconj
  obtain ⟨b, s, hs, haff⟩ := entire_univalent_affine H ⟨hhol, H.injective.injOn⟩
  have hzero : H 0 = 0 := by
    by_contra hm
    have hw : H 0 ∈ range (f d) := by rw [expFamily_range]; exact hm
    obtain ⟨w, hw⟩ := hw
    obtain ⟨z, rfl⟩ := H.surjective w
    exact expFamily_ne_zero c z (H.injective ((hconj z).trans hw))
  have hb : b = 0 := by simpa [hzero] using (haff 0).symm
  simp only [hb, zero_add] at haff
  have heq : (fun z => s * f c z) = (fun z => f d (s * z)) := by
    funext z
    simpa only [haff] using hconj z
  have heval : s * (c : ℂ) = d := by
    simpa [Specs.YeChenExp.Exp.f] using congrFun heq 0
  have hleft := (expFamily_hasDeriv c 0).const_mul s
  have hright := (expFamily_hasDeriv d (s * 0)).comp 0 ((hasDerivAt_id (0 : ℂ)).const_mul s)
  change HasDerivAt (fun z => f d (s * z)) (f d (s * 0) * (s * 1)) 0 at hright
  rw [← heq] at hright
  have heval' : s * (c : ℂ) = (d : ℂ) * s := by
    simpa [Specs.YeChenExp.Exp.f] using hleft.unique hright
  have hs1 : s = 1 := by
    apply mul_left_cancel₀ d.property
    rw [← heval', heval, mul_one]
  exact ⟨Subtype.ext (by simpa [hs1] using heval), fun z => by simp [haff, hs1]⟩

private theorem weak_dbar_zero_of_gradient {u dx dy : ℂ → ℂ}
    (hg : HasWeakGradientOn univ u dx dy)
    (hzero : ∀ᵐ z ∂planeArea, wirtingerBar (dx z) (dy z) = 0) :
    HasWeakDbarOn univ u 0 := by
  obtain ⟨_, _, _, hx, hy⟩ := hg
  have hu := locallyIntegrableOn_univ.mp hx.2.1
  have hdx := locallyIntegrableOn_univ.mp hx.2.2.1
  have hdy := locallyIntegrableOn_univ.mp hy.2.2.1
  refine ⟨isOpen_univ, hx.2.1, locallyIntegrable_zero.locallyIntegrableOn _, ?_⟩
  intro φ hφ
  have hint {g : ℂ → ℂ} (hg : LocallyIntegrable g planeArea)
      {v : ℂ → ℂ} (hv : Continuous v) (hcv : HasCompactSupport v) :
      Integrable (fun z => g z * v z) planeArea :=
    hg.integrable_smul_right_of_hasCompactSupport hv hcv
  have h1 := hx.2.2.2 φ hφ
  have h2 := hy.2.2.2 φ hφ
  simp only [Measure.restrict_univ] at h1 h2 ⊢
  have hcol (e : ℂ) : Integrable (fun z => u z * fderiv ℝ φ z e) planeArea := by
    apply hint hu ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact hφ.2.1.fderiv_apply ℝ e
  have hpair : (∫ z, wirtingerBar (dx z) (dy z) * φ z ∂planeArea) =
      -(∫ z, u z * wirtingerBar (fderiv ℝ φ z 1) (fderiv ℝ φ z Complex.I) ∂planeArea) := by
    simp only [wirtingerBar, Specs.YeChenExp.WeakData.wirtingerBar]
    conv_lhs =>
      arg 2
      ext z
      rw [show (dx z + Complex.I * dy z) / 2 * φ z =
        (dx z * φ z + Complex.I * (dy z * φ z)) / 2 by ring]
    conv_rhs =>
      arg 1
      arg 2
      ext z
      rw [show u z * ((fderiv ℝ φ z 1 + Complex.I * fderiv ℝ φ z Complex.I) / 2) =
        (u z * fderiv ℝ φ z 1 + Complex.I * (u z * fderiv ℝ φ z Complex.I)) / 2 by ring]
    rw [integral_div, integral_div,
      integral_add (hint hdx hφ.1.continuous hφ.2.1)
        ((hint hdy hφ.1.continuous hφ.2.1).const_mul _),
      integral_add (hcol 1) ((hcol Complex.I).const_mul _), integral_const_mul,
      integral_const_mul, h1, h2]
    ring
  rw [← hpair]
  apply integral_congr_ae
  filter_upwards [hzero] with z hz
  simp [hz]

private theorem expFamily_nonconstant (c : Parameter) (x : ℂ) :
    ∃ y : ℂ, f c y ≠ f c x := by
  by_contra! h
  have heq : f c = fun _ => f c x := funext h
  have hd := expFamily_hasDeriv c x
  rw [heq] at hd
  exact expFamily_ne_zero c x (hd.unique (hasDerivAt_const x (f c x)))

private def realColumns (x y : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight x + Complex.imCLM.smulRight y

private theorem conjugacy_wirtinger_ratio (c d : Parameter)
    {u : ℂ → ℂ} (hconj : ∀ z, u (f c z) = f d (u z))
    {z x y X Y : ℂ} (h₁ : HasFDerivAt u (realColumns x y) z)
    (h₂ : HasFDerivAt u (realColumns X Y) (f c z)) :
    wirtingerBar X Y / wirtinger X Y * (starRingEnd ℂ (f c z) / f c z) =
      wirtingerBar x y / wirtinger x y := by
  let a := f c z
  let b := f d (u z)
  have hsrc := h₂.comp z ((expFamily_hasDeriv c z).restrictScalars (𝕜 := ℝ))
  have hd : HasFDerivAt (f d) _ (u z) :=
    (expFamily_hasDeriv d (u z)).restrictScalars (𝕜 := ℝ)
  have htgt := hd.comp z h₁
  rw [show u ∘ f c = f d ∘ u from funext hconj] at hsrc
  have hcol (e : ℂ) :
      WeakCoordinates.columns X Y (a * e) = b * WeakCoordinates.columns x y e := by
    have he := DFunLike.congr_fun (hsrc.unique htgt) e
    change WeakCoordinates.columns X Y (e * a) = WeakCoordinates.columns x y e * b at he
    rw [mul_comm e a, mul_comm (WeakCoordinates.columns x y e) b] at he
    exact he
  have hcol₁ := hcol 1
  have hcol₂ := hcol Complex.I
  have hl : WeakCoordinates.columns x y 1 = x := by
    simp [WeakCoordinates.columns, Specs.YeChenExp.WeakCoordinates.columns]
  have hr : WeakCoordinates.columns x y Complex.I = y := by
    simp [WeakCoordinates.columns, Specs.YeChenExp.WeakCoordinates.columns]
  rw [mul_one, hl] at hcol₁
  rw [hr] at hcol₂
  have hp := congrArg₂ wirtinger hcol₁ hcol₂
  have hq := congrArg₂ wirtingerBar hcol₁ hcol₂
  rw [wirtinger_source, wirtinger_mul_left] at hp
  rw [wirtingerBar_source, wirtingerBar_mul_left] at hq
  change wirtingerBar X Y / wirtinger X Y * (starRingEnd ℂ a / a) =
    wirtingerBar x y / wirtinger x y
  rw [← mul_div_mul_comm, hq, hp, mul_div_mul_comm, div_self (expFamily_ne_zero d _), one_mul]

theorem motion_beltrami : motion_beltrami_type := by
  intro a r c d h H hc hd hcd hm hJ
  obtain ⟨K, hK, hk, hqc⟩ := motion_quasiconformal a r c h H hc hm
    {↑d} isCompact_singleton (singleton_subset_iff.mpr hd)
  obtain ⟨e, he, _, _, dx, dy, hg, hdist⟩ := hqc d (mem_singleton _)
  let k := (K - 1) / (K + 1)
  let u := H d
  let β := beltramiCoefficient dx dy
  have heu : (e : ℂ → ℂ) = u := funext he
  have hu : Continuous u := heu ▸ e.continuous
  have hconj : ∀ z, u (f c z) = f d (u z) := (hm.2.2.1 d hd).2.2.2
  have hinj : Topology.IsOpenEmbedding (fun z : (univ : Set ℂ) => u z) := by
    rw [← heu]
    exact e.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  have ha : ∀ᵐ z ∂planeArea, HasFDerivAt u (realColumns (dx z) (dy z)) z := by
    simpa only [Measure.restrict_univ, realColumns] using ae_homeomorphism_hasFDerivAt hinj hg
  have hhol : D12Complex.HolomorphicOn univ (f c) :=
    ⟨isOpen_univ, fun z _ => (expFamily_hasDeriv c z).differentiableAt⟩
  have hnc : ∀ x ∈ univ, ∃ y ∈ connectedComponentIn univ x, f c y ≠ f c x := by
    intro x _
    simpa [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] using
      expFamily_nonconstant c x
  have hpre : ∀ᵐ z ∂planeArea, HasFDerivAt u (realColumns (dx (f c z)) (dy (f c z))) (f c z) := by
    have ha' : ∀ᵐ z ∂planeArea.restrict univ, HasFDerivAt u (realColumns (dx z) (dy z)) z := by
      simpa only [Measure.restrict_univ] using ha
    simpa only [Measure.restrict_univ] using ae_precomp hhol hnc
      MeasurableSet.univ.nullMeasurableSet (mapsTo_univ _ _) ha'
  have hinv : InvariantCoefficient (f c) β := by
    filter_upwards [ha, hpre] with z hz hz'
    change β (f c z) * (starRingEnd ℂ (deriv (f c) z) / deriv (f c) z) = β z
    rw [(expFamily_hasDeriv c z).deriv]
    exact conjugacy_wirtinger_ratio c d hconj hz hz'
  have hx := (locallyIntegrableOn_univ.mp hg.2.2.2.1.2.2.1).aestronglyMeasurable.aemeasurable
  have hy := (locallyIntegrableOn_univ.mp hg.2.2.2.2.2.2.1).aestronglyMeasurable.aemeasurable
  have hiy := aemeasurable_const.mul hy (f := fun _ : ℂ => Complex.I)
  have hmeas : IsMeasurableBeltrami β :=
    ((hx.add hiy).div aemeasurable_const).div ((hx.sub hiy).div aemeasurable_const)
  have heqn : ∀ᵐ z ∂planeArea,
      wirtingerBar (dx z) (dy z) = β z * wirtinger (dx z) (dy z) := by
    filter_upwards [hdist] with z hz
    let p := wirtinger (dx z) (dy z)
    let q := wirtingerBar (dx z) (dy z)
    change q = q / p * p
    by_cases hp : p = 0
    · have hq : q = 0 := by
        change ‖q‖ ≤ k * ‖p‖ at hz
        simpa [hp, norm_le_zero_iff] using hz
      simp [hp, hq]
    · rw [div_mul_cancel₀ _ hp]
  have hbound : BeltramiBound β k := by
    have hk₀ : 0 ≤ k := div_nonneg (sub_nonneg.mpr hK) (by linarith)
    filter_upwards [hdist] with z hz
    change ‖wirtingerBar (dx z) (dy z) / wirtinger (dx z) (dy z)‖ ≤ k
    rw [norm_div]
    by_cases hp : ‖wirtinger (dx z) (dy z)‖ = 0
    · simpa [hp] using hk₀
    · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp))).mpr hz
  have hnonzero : ¬ β =ᵐ[planeArea] 0 := by
    intro hzero
    have hw : HasWeakDbarOn univ u 0 := by
      apply weak_dbar_zero_of_gradient hg
      filter_upwards [heqn, hzero] with z hz hz₀
      simpa [show β z = 0 from hz₀] using hz
    have hh : D12Complex.HolomorphicOn univ e := by
      rw [heu]
      exact Weyl.holomorphic_of_continuous hu.continuousOn hw
    exact hcd (conformal_exponential_conjugacy c d e hh
      (fun z => by simpa only [he] using hconj z)).1
  refine ⟨k, dx, dy, hk, hg, hmeas, hbound, heqn, hnonzero, hinv, ?_⟩
  apply normalize_invariant (J c) (f c) β hhol (expFamily_nonconstant c) hmeas hnonzero ?_ hinv
  simp [hJ]

end YeChenExp
