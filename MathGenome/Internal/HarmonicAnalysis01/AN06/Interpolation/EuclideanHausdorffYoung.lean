import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.EuclideanHausdorffYoung
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.L1Fourier
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.Plancherel
import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.RieszThorin
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Tactic.Linarith

/-! Hausdorff–Young for the Euclidean Fourier transform. -/

open MeasureTheory
open scoped ENNReal FourierTransform

namespace AN06.Interpolation.EuclideanHausdorffYoung

open AN06.Fourier
open Specs.AN06.Interpolation.EuclideanHausdorffYoung
open ExpandedFA.Interpolation.RieszThorinSpec (EndpointBound Interpolates)

noncomputable section

private abbrev FourierClass (d : ℕ) := (Euclidean d →ₘ[volume] ℂ)

private abbrev oneDomain (d : ℕ) := Lp.LpSubmodule ℂ ℂ 1 (volume : Measure (Euclidean d))
private abbrev twoDomain (d : ℕ) := Lp.LpSubmodule ℂ ℂ 2 (volume : Measure (Euclidean d))

set_option backward.isDefEq.respectTransparency false in
/-- The integral action with domain the L¹ subspace of the a.e. quotient. -/
private def integralPartial (d : ℕ) : FourierClass d →ₗ.[ℂ] FourierClass d where
  domain := oneDomain d
  toFun :=
    { toFun := fun f => AEEqFun.mk (Real.Lp.fourierTransformCLM (Euclidean d) ℂ f)
        (Real.Lp.fourierTransform f).continuous.aestronglyMeasurable
      map_add' := by
        intro f g
        simp only [map_add]
        exact (AEEqFun.mk_add_mk _ _ _ _).symm
      map_smul' := by
        intro c f
        simp only [map_smul]
        exact (AEEqFun.smul_mk _ _ _).symm }

private def plancherelPartial (d : ℕ) : FourierClass d →ₗ.[ℂ] FourierClass d :=
  ⟨twoDomain d, (twoDomain d).subtype.comp (l2Fourier d).toLinearMap⟩

private theorem integralPartial_apply (d : ℕ) (f : FourierLp d 1) :
    integralPartial d f =ᵐ[volume] integralFourier f :=
  AEEqFun.coeFn_mk _ _

private theorem endpoints_agree {d : ℕ} (hd : 1 ≤ d)
    (f : (integralPartial d).domain) (g : (plancherelPartial d).domain)
    (hfg : (f : FourierClass d) = g) : integralPartial d f = plancherelPartial d g := by
  have hgf : (g : Euclidean d → ℂ) =ᵐ[volume] f := by
    rw [hfg]
  have hg : MemLp (g : Euclidean d → ℂ) 2 volume := Lp.memLp (g : L2 d)
  have hLp : hg.toLp (g : Euclidean d → ℂ) = (g : L2 d) := Lp.toLp_coeFn g hg
  have hFourier := AN06.Fourier.Plancherel.integral_compatibility hd _ hg
    ((L1.integrable_coeFn (f : FourierLp d 1)).congr hgf.symm)
  rw [hLp] at hFourier
  have hae : integralFourier (f : Euclidean d → ℂ) =ᵐ[volume]
      integralFourier (g : Euclidean d → ℂ) :=
    Filter.Eventually.of_forall (Real.fourier_congr_ae hgf.symm)
  apply AEEqFun.ext
  exact (integralPartial_apply d f).trans (hae.trans hFourier.symm)

/-- Extend by linearity using compatibility on the overlap of the two domains. -/
private def sumFourier {d : ℕ} (hd : 1 ≤ d) : FourierSum d →ₗ[ℂ] FourierClass d :=
  ((integralPartial d).sup (plancherelPartial d) (endpoints_agree hd)).toFun

private theorem sumFourier_integral {d : ℕ} (hd : 1 ≤ d) (f : FourierSum d)
    (hf : Integrable (f : FourierClass d) volume) :
    sumFourier hd f =ᵐ[volume] integralFourier (f : FourierClass d) := by
  let g : FourierLp d 1 := ⟨f, (memLp_one_iff_integrable.mpr hf).eLpNorm_lt_top⟩
  have he : integralPartial d g = sumFourier hd f :=
    (LinearPMap.left_le_sup _ _ (endpoints_agree hd)).2 (x := g) (y := f) rfl
  rw [← he]
  exact integralPartial_apply d g

private theorem sumFourier_plancherel {d : ℕ} (hd : 1 ≤ d) (f : L2 d)
    (hf : (f : FourierClass d) ∈ FourierSum d) :
    sumFourier hd ⟨f, hf⟩ = (l2Fourier d f : FourierClass d) :=
  ((LinearPMap.right_le_sup _ _ (endpoints_agree hd)).2 (x := f) (y := ⟨f, hf⟩) rfl).symm

private theorem endpoint_one {d : ℕ} (hd : 1 ≤ d) :
    EndpointBound (sumFourier hd) 1 ∞ 1 := by
  intro f hf
  let g : FourierLp d 1 := ⟨f, hf.eLpNorm_lt_top⟩
  have hInt : Integrable (f : FourierClass d) volume := memLp_one_iff_integrable.mp hf
  have ⟨hcont, hpoint, _⟩ := riemann_lebesgue hd (f : FourierClass d) hInt
  have hF := sumFourier_integral hd f hInt
  have hbound : eLpNorm (sumFourier hd f) ∞ volume ≤ eLpNorm (f : FourierClass d) 1 volume := by
    rw [eLpNorm_congr_ae hF, eLpNorm_exponent_top hcont.aestronglyMeasurable]
    have hb : eLpNormEssSup (integralFourier (f : FourierClass d)) volume ≤ ENNReal.ofReal ‖g‖ :=
      eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun x =>
        (hpoint x).trans_eq (L1.norm_eq_integral_norm g).symm)
    rwa [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)] at hb
  exact ⟨hbound.trans_lt hf.eLpNorm_lt_top,
    by simpa only [ENNReal.ofReal_one, one_mul] using hbound⟩

private theorem endpoint_two {d : ℕ} (hd : 1 ≤ d) :
    EndpointBound (sumFourier hd) 2 2 1 := by
  intro f hf
  let g : L2 d := ⟨f, hf.eLpNorm_lt_top⟩
  have he : sumFourier hd f = (l2Fourier d g : FourierClass d) :=
    sumFourier_plancherel hd g f.property
  have heNorm : eLpNorm (l2Fourier d g) 2 volume = eLpNorm g 2 volume := by
    have h := congrArg ENNReal.ofReal ((l2Fourier d).norm_map g)
    simpa only [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)] using h
  rw [he]
  exact ⟨heNorm.trans_lt hf.eLpNorm_lt_top,
    by simpa only [ENNReal.ofReal_one, one_mul] using heNorm.le⟩

private theorem interior_parameter {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    (hl : 1 < p) (hu : p < 2) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ Interpolates 1 2 p θ ∧ Interpolates ∞ 2 q θ := by
  have hfin : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans hl).ne'
  have hlo : (1 / 2 : ℝ) < p⁻¹.toReal := by
    have hinv : (2 : ℝ≥0∞)⁻¹ < p⁻¹ := ENNReal.inv_lt_inv.mpr hu
    have := (ENNReal.toReal_lt_toReal (by norm_num) hfin).mpr hinv
    simpa using this
  have hhi : p⁻¹.toReal < 1 :=
    (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).mpr (ENNReal.inv_lt_one.mpr hl)
  let θ := 2 * (1 - p⁻¹.toReal)
  have hθ₀ : 0 < θ := by dsimp [θ]; linarith
  have hθ₁ : θ < 1 := by dsimp [θ]; linarith
  have hp : Interpolates 1 2 p θ := by
    unfold Interpolates
    apply (ENNReal.toReal_eq_toReal_iff' hfin (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [inv_one, mul_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ₀.le,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hθ₁.le), ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    dsimp [θ]
    rw [ENNReal.toReal_inv]
    ring
  exact ⟨θ, hθ₀, hθ₁, hp,
    ExpandedFA.Interpolation.interpolates_conjugates 1 2 p ∞ 2 q θ hθ₀.le hθ₁.le hp⟩

private theorem estimate_at_endpoint {d : ℕ} (T : FourierSum d →ₗ[ℂ] FourierClass d)
    {p q : ℝ≥0∞} (h : EndpointBound T p q 1)
    (f : FourierLp d p) (hf : (f : FourierClass d) ∈ FourierSum d) :
    MemLp (T ⟨f, hf⟩) q volume ∧ (eLpNorm (T ⟨f, hf⟩) q volume).toReal ≤ ‖f‖ := by
  obtain ⟨hm, hb⟩ := h ⟨f, hf⟩ (Lp.memLp f)
  refine ⟨hm, ?_⟩
  simp only [ENNReal.ofReal_one, one_mul] at hb
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) hb

private theorem sumFourier_bound {d : ℕ} (hd : 1 ≤ d)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hp : p ≤ 2) (f : FourierLp d p) :
    ∃ hf : (f : FourierClass d) ∈ FourierSum d,
      MemLp (sumFourier hd ⟨f, hf⟩) q volume ∧
      (eLpNorm (sumFourier hd ⟨f, hf⟩) q volume).toReal ≤ ‖f‖ := by
  by_cases h₁ : p = 1
  · subst p
    have hq : q = ∞ := ENNReal.HolderConjugate.unique 1 q ∞
    subst q
    exact ⟨le_sup_left (a := oneDomain d) (b := twoDomain d) f.property,
      estimate_at_endpoint _ (endpoint_one hd) f _⟩
  by_cases h₂ : p = 2
  · subst p
    have hq : q = 2 := ENNReal.HolderConjugate.unique 2 q 2
    subst q
    exact ⟨le_sup_right (a := oneDomain d) (b := twoDomain d) f.property,
      estimate_at_endpoint _ (endpoint_two hd) f _⟩
  obtain ⟨θ, hθ₀, hθ₁, hdom, hcod⟩ :=
    interior_parameter (q := q) (lt_of_le_of_ne Fact.out (Ne.symm h₁)) (lt_of_le_of_ne hp h₂)
  obtain ⟨hf, hm, hb⟩ := AN06.Interpolation.riesz_thorin
    (volume : Measure (Euclidean d)) (volume : Measure (Euclidean d))
    1 2 ∞ 2 p q θ 1 1 hθ₀ hθ₁ zero_le_one zero_le_one hdom hcod
    (sumFourier hd) (endpoint_one hd) (endpoint_two hd) f
  exact ⟨hf, hm, by simpa using hb⟩

/-- Restrict the common Fourier action to each pair of conjugate exponents. -/
theorem euclidean_hausdorff_young : Statement := by
  intro d hd
  let lift (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
      (hp : p ≤ 2) : FourierLp d p →ₗ[ℂ] FourierLp d q :=
    { toFun := fun f =>
        let h := sumFourier_bound hd p q hp f
        ⟨sumFourier hd ⟨f, h.choose⟩, h.choose_spec.1.eLpNorm_lt_top⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        exact (sumFourier hd).map_add
          ⟨f, (sumFourier_bound hd p q hp f).choose⟩
          ⟨g, (sumFourier_bound hd p q hp g).choose⟩
      map_smul' := by
        intro c f
        apply Subtype.ext
        exact (sumFourier hd).map_smul c ⟨f, (sumFourier_bound hd p q hp f).choose⟩ }
  have hnorm (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
      (hp : p ≤ 2) (f : FourierLp d p) : ‖lift p q hp f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul]
    exact (sumFourier_bound hd p q hp f).choose_spec.2
  refine ⟨{ onSum := sumFourier hd
            integral_eq := sumFourier_integral hd
            plancherel_eq := sumFourier_plancherel hd
            operator := fun p q _ _ _ hp => (lift p q hp).mkContinuous 1 (hnorm p q hp)
            norm_le := ?_
            agrees_on_sum := ?_ }⟩
  · intro p q _ _ _ hp
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · intro p q _ _ _ hp f
    exact ⟨(sumFourier_bound hd p q hp f).choose, rfl⟩

theorem integral_agreement : IntegralAgreement := by
  intro d F p q _ _ _ hp f hf hInt
  obtain ⟨hs, hF⟩ := F.agrees_on_sum p q hp (hf.toLp f)
  have hae : ((hf.toLp f : FourierClass d) : Euclidean d → ℂ) =ᵐ[volume] f := hf.coeFn_toLp
  rw [show (F.operator p q hp (hf.toLp f) : Euclidean d → ℂ) =
      ((F.operator p q hp (hf.toLp f) : FourierClass d) : Euclidean d → ℂ) from rfl, hF]
  exact (F.integral_eq ⟨hf.toLp f, hs⟩ (hInt.congr hae.symm)).trans
    (Filter.Eventually.of_forall (Real.fourier_congr_ae hae))

theorem endpoints : Endpoints := by
  intro d F h₁ h₂
  constructor
  · intro f
    obtain ⟨hf, hF⟩ := F.agrees_on_sum 1 ∞ h₁ f
    change ((F.operator 1 ∞ h₁ f : FourierClass d) : Euclidean d → ℂ) =ᵐ[volume] integralFourier f
    rw [hF]
    exact F.integral_eq ⟨f, hf⟩ (L1.integrable_coeFn f)
  · intro f
    obtain ⟨hf, hF⟩ := F.agrees_on_sum 2 2 h₂ f
    exact Subtype.ext (hF.trans (F.plancherel_eq f hf))

theorem intersection_compatibility : IntersectionCompatibility := by
  intro d F p q r s _ _ _ _ _ _ hp hr f g hfg
  obtain ⟨hf, hF⟩ := F.agrees_on_sum p q hp f
  obtain ⟨hg, hG⟩ := F.agrees_on_sum r s hr g
  have he : (⟨f, hf⟩ : FourierSum d) = ⟨g, hg⟩ := Subtype.ext (AEEqFun.ext hfg)
  change ((F.operator p q hp f : FourierClass d) : Euclidean d → ℂ) =ᵐ[volume]
    ((F.operator r s hr g : FourierClass d) : Euclidean d → ℂ)
  rw [hF, hG, he]

end

end AN06.Interpolation.EuclideanHausdorffYoung
