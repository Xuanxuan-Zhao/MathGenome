import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtDeformations
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtLinearQC
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Deform
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Limits
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

open Filter MeasureTheory Set
open scoped Topology Asymptotics

noncomputable section

namespace YeChenII.RtDeformations

open DiskSpec CoefficientSpec DegreeDefsSpec RatdefsSpec LimitSpec
open RtTranslationsSpec RtLinearQCSpec QcIntegrationSpec MobiusSpec RtDeformationsSpec

open private linearMap linearMap_apply linear_injective from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtLinearQC
open private rat_coefficient_context from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Field

private theorem det_continuous :
    Continuous (fun p : ℂ × ℂ => translationDet p.1 p.2) :=
  (Complex.continuous_re.comp continuous_fst |>.mul
    (Complex.continuous_im.comp continuous_snd)).sub
    (Complex.continuous_im.comp continuous_fst |>.mul
      (Complex.continuous_re.comp continuous_snd))

private theorem independent_of_det_ne_zero {B C : ℂ} (h : translationDet B C ≠ 0) :
    TranslationDirectionsIndependent B C := by
  apply LinearIndependent.pair_iff.mpr
  intro s t he
  have hr : s * B.re + t * C.re = 0 := by
    simpa [Complex.real_smul, Complex.mul_re] using congrArg Complex.re he
  have hi : s * B.im + t * C.im = 0 := by
    simpa [Complex.real_smul, Complex.mul_im] using congrArg Complex.im he
  have hs : s * translationDet B C = 0 := calc
    _ = (s * B.re + t * C.re) * C.im - (s * B.im + t * C.im) * C.re := by
      unfold translationDet
      ring
    _ = 0 := by rw [hr, hi]; ring
  have ht : t * translationDet B C = 0 := calc
    _ = B.re * (s * B.im + t * C.im) - B.im * (s * B.re + t * C.re) := by
      unfold translationDet
      ring
    _ = 0 := by rw [hr, hi]; ring
  exact ⟨(mul_eq_zero.mp hs).resolve_right h, (mul_eq_zero.mp ht).resolve_right h⟩

theorem short_direction_limits : short_direction_limits_type := by
  intro u δ D b c
  dsimp only
  intro hd hb hc hdet
  let F := freeFilter u
  let : F.NeBot := u.val.neBot
  let x := fun n => b n / (‖b n‖ : ℂ)
  let y := fun n => c n / (D n : ℂ)
  have hD (n : ℕ) : 0 < D n := (hd n).1.trans_le (hd n).2
  have hbn : ∀ᶠ n in F, ‖b n‖ ≠ 0 :=
    hb.2.1.mono fun _ h => ne_of_gt h
  obtain ⟨M, _, hM⟩ := hc.1.2.exists_pos
  have hy : ∀ᶠ n in F, y n ∈ Metric.closedBall 0 M := by
    filter_upwards [hM.bound] with n hn
    rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (hD n).le]
    exact (div_le_iff₀ (hD n)).2 (by simpa [Real.norm_of_nonneg (hD n).le] using hn)
  have hx : ∀ᶠ n in F, x n ∈ Metric.sphere 0 1 := by
    filter_upwards [hbn] with n hn
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖b n / (‖b n‖ : ℂ)‖ = 1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg (b n)), div_self hn]
  obtain ⟨B, hB, hBx⟩ := YeChenII.compactUltralimit u.val _ _
    (isCompact_sphere (0 : ℂ) 1) hx
  obtain ⟨C, _, hCy⟩ := YeChenII.compactUltralimit u.val _ _
    (isCompact_closedBall (0 : ℂ) M) hy
  have hBC : translationDet B C ≠ 0 := by
    obtain ⟨P, hP₀, hP⟩ := hb.1.2.exists_pos
    obtain ⟨Q, hQ₀, hQ⟩ := hdet.2.2.exists_pos
    have ht := det_continuous.continuousAt.tendsto.comp (hBx.prodMk_nhds hCy)
    have ht' : Tendsto (fun n => |translationDet (x n) (y n)|) F
        (𝓝 |translationDet B C|) :=
      continuous_abs.continuousAt.tendsto.comp ht
    have hlow : ∀ᶠ n in F, 1 / (P * Q) ≤ |translationDet (x n) (y n)| := by
      filter_upwards [hP.bound, hQ.bound, hbn] with n hp hq hn
      have he : translationDet (x n) (y n) =
          translationDet (b n) (c n) / (‖b n‖ * D n) := by
        simp only [x, y, translationDet, Complex.div_ofReal_re, Complex.div_ofReal_im]
        ring
      have hδ := (hd n).1
      have hdp := mul_pos hδ (hD n)
      rw [he, abs_div, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hD n).le)]
      rw [le_div_iff₀ (mul_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)) (hD n)),
        div_mul_eq_mul_div, one_mul, div_le_iff₀ (mul_pos hP₀ hQ₀)]
      have hp' : ‖b n‖ ≤ P * δ n := by
        simpa [Real.norm_of_nonneg hδ.le] using hp
      have hq' : δ n * D n ≤ Q * |translationDet (b n) (c n)| := by
        simpa [Real.norm_of_nonneg hdp.le, Real.norm_eq_abs] using hq
      calc
        ‖b n‖ * D n ≤ (P * δ n) * D n :=
          mul_le_mul_of_nonneg_right hp' (hD n).le
        _ = P * (δ n * D n) := mul_assoc ..
        _ ≤ P * (Q * |translationDet (b n) (c n)|) :=
          mul_le_mul_of_nonneg_left hq' hP₀.le
        _ = |translationDet (b n) (c n)| * (P * Q) := by ring
    have hlim := ge_of_tendsto ht' hlow
    exact abs_pos.mp ((div_pos one_pos (mul_pos hP₀ hQ₀)).trans_le hlim)
  refine ⟨B, C, by simpa [Metric.mem_sphere, dist_zero_right] using hB, hBC,
    independent_of_det_ne_zero hBC, hBx, hCy, ?_⟩
  · have hu : ∀ᶠ n in F, δ n / D n ∈ Icc 0 1 :=
      Eventually.of_forall fun n => ⟨div_nonneg (hd n).1.le (hD n).le,
        (div_le_one (hD n)).2 (hd n).2⟩
    obtain ⟨s, hs, ht⟩ := YeChenII.compactUltralimit u.val _ _ isCompact_Icc hu
    by_cases hzero : s = 0
    · left
      exact ⟨Eventually.of_forall hD, Asymptotics.isLittleO_of_tendsto
        (fun n hn => ((hD n).ne' hn).elim) (hzero ▸ ht)⟩
    · right
      have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hzero)
      refine ⟨⟨Eventually.of_forall hD, Asymptotics.IsBigO.of_bound 1
        (Eventually.of_forall fun n => by
          rw [Real.norm_of_nonneg (hd n).1.le, Real.norm_of_nonneg (hD n).le, one_mul]
          exact (hd n).2)⟩,
        Eventually.of_forall (fun n => (hd n).1), Asymptotics.IsBigO.of_bound (2 / s) ?_⟩
      filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self hspos))] with n hn
      have hn' := (lt_div_iff₀ (hD n)).1 hn
      rw [Real.norm_of_nonneg (hD n).le, Real.norm_of_nonneg (hd n).1.le]
      apply le_of_lt
      rw [div_mul_eq_mul_div, lt_div_iff₀ hspos]
      linarith

private theorem linear_det (a b z w : ℂ) :
    translationDet (realLinearFormula a b z) (realLinearFormula a b w) =
      (‖a‖ ^ 2 - ‖b‖ ^ 2) * translationDet z w := by
  simp only [realLinearFormula, translationDet, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem transverse_linear_model : transverse_linear_model_type := by
  intro B C short l hdet hl
  have hequiv {a b : ℂ} (h : ‖b‖ < ‖a‖) :
      ∃ L : ℂ ≃L[ℝ] ℂ, ∀ z, L z = realLinearFormula a b z :=
    ⟨(LinearEquiv.ofInjectiveEndo (linearMap a b).toLinearMap
      (linear_injective h)).toContinuousLinearEquiv, linearMap_apply a b⟩
  have hC : C ≠ 0 := by
    rintro rfl
    exact hdet (by simp [translationDet])
  cases short
  · let s := translationDet B C
    let W := ((-Real.sign s / (l : ℝ) : ℝ) : ℂ) * Complex.I
    let d := B * star C - star B * C
    have hd : d ≠ 0 := by
      intro h
      have hi := congrArg Complex.im h
      simp only [d, Complex.sub_im, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.zero_im] at hi
      apply hdet
      unfold translationDet
      linarith
    let a := (W * star C - star B) / d
    let b := (B - W * C) / d
    have hB : realLinearFormula a b B = W := by
      dsimp [a, b, realLinearFormula]
      field_simp
      dsimp [d]
      ring
    have hC' : realLinearFormula a b C = 1 := by
      dsimp [a, b, realLinearFormula]
      field_simp
      dsimp [d]
      ring
    have hl' : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    have hs : s ≠ 0 := hdet
    have he := linear_det a b B C
    rw [hB, hC'] at he
    have ht : translationDet W 1 = Real.sign s / (l : ℝ) := by
      simp [translationDet, W, Complex.mul_im, neg_div]
    rw [ht] at he
    change Real.sign s / (l : ℝ) = (‖a‖ ^ 2 - ‖b‖ ^ 2) * s at he
    have hab : ‖b‖ < ‖a‖ := by
      by_contra! h
      have hsq : ‖a‖ ^ 2 - ‖b‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg a]
      rcases lt_or_gt_of_ne hs with hneg | hpos
      · rw [Real.sign_of_neg hneg] at he
        exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hsq hneg.le))
          (he ▸ div_neg_of_neg_of_pos (by norm_num) hl')
      · rw [Real.sign_of_pos hpos] at he
        exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hsq hpos.le))
          (he ▸ div_pos one_pos hl')
    obtain ⟨L, hL⟩ := hequiv hab
    exact ⟨a, b, L, hab, hL, (hL _).trans hC', (hL _).trans hB⟩
  · have hab : ‖(0 : ℂ)‖ < ‖C⁻¹‖ := by simp [norm_pos_iff, hC]
    obtain ⟨L, hL⟩ := hequiv hab
    have he (z : ℂ) : L z = z / C := by
      rw [hL, realLinearFormula, zero_mul, add_zero, div_eq_mul_inv, mul_comm]
    exact ⟨C⁻¹, 0, L, hab, hL, by rw [he, div_self hC], he⟩

theorem critical_markings : critical_markings_type := by
  classical
  intro d hd f
  obtain ⟨x, y, hxy, hx, hy⟩ := YeChenII.rat_exists_two_critical hd f
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset ({x, y} : Finset S)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  let p : MobiusTriple := ⟨(x, y, z), hxy, Ne.symm hz.1, Ne.symm hz.2⟩
  let q : MobiusTriple := ⟨(sphereInfty, sphereFinite 0, sphereFinite 1),
    (OnePoint.coe_ne_infty (0 : ℂ)).symm, (OnePoint.coe_ne_infty (1 : ℂ)).symm,
    fun h => zero_ne_one (congrArg DiskSpec.finiteChart h)⟩
  exact ⟨p, q, hx, hy, rfl, rfl⟩

private theorem invariant_of_ae_scalar {d : ℕ} (f : Rat d) {μ β : SphereCoefficient univ}
    {t : ℂ} (hinv : sphereCoefficientInvariant f.val μ)
    (hβ : (β : S → ℂ) =ᵐ[sphericalArea.restrict univ] (fun x => t * μ x)) :
    sphereCoefficientInvariant f.val β := by
  obtain ⟨hf, hnf⟩ := rat_coefficient_context f
  have hh := YeChenII.coefficientPull_ae (M := .sphere) (N := .sphere)
    hf hnf isOpen_univ (mapsTo_univ _ _) hβ
  change CoefficientSpec.sphereBeltramiPull f.val μ =ᵐ[_] (μ : S → ℂ) at hinv
  rw [← YeChenII.coefficientPull_coordinates.2.2] at hinv
  change CoefficientSpec.sphereBeltramiPull f.val β =ᵐ[_] (β : S → ℂ)
  rw [← YeChenII.coefficientPull_coordinates.2.2]
  exact hh.trans (by
    filter_upwards [hβ, hinv] with x hx he
    change (t * μ (f.val x)) * _ = β x
    rw [hx, mul_assoc]
    exact congrArg (t * ·) he)

private theorem locally_l1_congr {F : Filter ℕ} {U : ℕ → Set ℂ}
    {f g : ℕ → ℂ → ℂ} {c : ℂ → ℂ}
    (h : CoefficientTendstoLocallyL1 F U f univ c)
    (he : ∀ n, g n =ᵐ[planeArea.restrict (U n)] f n) :
    CoefficientTendstoLocallyL1 F U g univ c := by
  refine ⟨h.1, fun K hK hKU => ?_⟩
  obtain ⟨hc, hi, ht⟩ := h.2 K hK hKU
  have hae : ∀ᶠ n in F, g n =ᵐ[planeArea.restrict K] f n :=
    (h.1 K hK hKU).mono fun n hn => (he n).filter_mono
      (ae_mono (Measure.restrict_mono hn le_rfl))
  refine ⟨hc, (hi.and hae).mono (fun _ ⟨hn, heq⟩ => hn.congr heq.symm), ?_⟩
  exact ht.congr' (hae.mono fun n hn =>
    (integral_congr_ae (hn.mono fun z hz => congrArg (fun w : ℂ => ‖w - c z‖) hz)).symm)

theorem marked_deformation : marked_deformation_type := by
  intro d f μ p t hp₀ hp₁ hμ hinv ht
  let points : Fin 3 → S := ![p.val.1, p.val.2.1, p.val.2.2]
  have hp : Function.Injective points := by
    obtain ⟨h₀, h₁, h₂⟩ := p.property
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [points]
  let β : SphereCoefficient univ := t • μ
  have hβ : (β : S → ℂ) =ᵐ[sphericalArea.restrict univ] (fun x => t * μ x) :=
    AEEqFun.coeFn_smul t μ
  have hβ' : (β : S → ℂ) =ᵐ[sphericalArea] (fun x => t * μ x) := by
    simpa only [Measure.restrict_univ] using hβ
  have hbound : ∀ᵐ x ∂sphericalArea, ‖β x‖ ≤ ‖t‖ := by
    filter_upwards [hβ', hμ] with x hx hm
    rw [hx, norm_mul]
    simpa using mul_le_mul_of_nonneg_left hm (norm_nonneg t)
  have hβinv := invariant_of_ae_scalar f hinv hβ
  obtain ⟨H, hH, _⟩ := YeChenII.normalized_beltrami _ points points β ht hp hp hbound
  obtain ⟨_, g, hg, hdeg⟩ := YeChenII.invariant_beltrami_rational_conjugate ht hbound hH hβinv
  have hfix₀ : H p.val.1 = p.val.1 := hH.1.2.2 0
  have hfix₁ : H p.val.2.1 = p.val.2.1 := hH.1.2.2 1
  refine ⟨β, H, g, hβ', hH, hg, hdeg, ?_, ?_, ?_⟩
  · exact ⟨trivial, by rw [← hfix₀, hdeg]; exact hp₀.2⟩
  · exact ⟨trivial, by rw [← hfix₁, hdeg]; exact hp₁.2⟩
  · rintro rfl
    exact YeChenII.normalized_zero_beltrami (p := points) (by
      have hz : (0 : ℂ) • μ = 0 := zero_smul ℂ μ
      simpa only [β, hz] using hH)


open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem expanding_normalization {F : Filter ℕ} (V : ℕ → Set ℂ) (Q : ℕ → ℂ → ℂ)
    (hV : EventuallyContainsCompacts F V univ) (hQ : ∀ n, UnivalentOn (V n) (Q n))
    (h₀ : ∀ n, Q n 0 = 0) (h₁ : ∀ n, deriv (Q n) 0 = 1) :
    TendstoLocallyUniformlyOn F dist V Q univ id ∧
    TendstoLocallyUniformlyOn F dist V (fun n => deriv (Q n)) univ (fun _ => 1) ∧
    TendstoLocallyUniformlyOn F dist (fun n => Q n '' V n)
      (fun n => chartInverse (V n) (Q n)) univ id := by
  obtain ⟨C, hC, hKoebe⟩ := YeChenII.koebeHalfDiskQuotients
  have hball (R : ℝ) : ∀ᶠ n in F, Metric.closedBall (0 : ℂ) R ⊆ V n :=
    hV _ (isCompact_closedBall _ _) (subset_univ _)
  have hbound (K : Set ℂ) (hK : IsCompact K) :
      ∃ R > (1 : ℝ), K ⊆ Metric.closedBall (0 : ℂ) R := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    exact ⟨max R 2, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right _ _), hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  have hrestrict {R : ℝ} {n : ℕ} (hsub : Metric.closedBall 0 R ⊆ V n) :
      UnivalentOn (disk 0 R) (Q n) :=
    ⟨holomorphic_restrict (M := .plane) (N := .plane) (hQ n).1 Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans hsub), (hQ n).2.mono
      (Metric.ball_subset_closedBall.trans hsub)⟩
  have himage (R : ℝ) (hR : 0 < R) :
      ∀ᶠ n in F, Metric.closedBall 0 R ⊆ Q n '' Metric.ball 0 (8 * R) ∧
        Metric.ball 0 (8 * R) ⊆ V n := by
    filter_upwards [hball (8 * R)] with n hn
    refine ⟨?_, Metric.ball_subset_closedBall.trans hn⟩
    have h := YeChenII.quarter (Q n) 0 (8 * R) (by positivity) (hrestrict hn)
    rw [h₀ n, h₁ n, norm_one] at h
    apply Subset.trans _ h
    exact Metric.closedBall_subset_ball (by linarith)
  have hests (K : Set ℂ) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in F, ∀ z ∈ K, dist (Q n z) z < ε ∧ dist (deriv (Q n) z) 1 < ε := by
    obtain ⟨R, hR, hKR⟩ := hbound K hK
    let T := 2 * R + (C * R * R + C * R) / ε + 1
    have hpos : 0 < T := by dsimp [T]; positivity
    have hRT : R ≤ T / 2 := by dsimp [T]; linarith [show 0 ≤ (C * R * R + C * R) / ε by positivity]
    have heT : C * R * R + C * R < ε * T := by
      dsimp [T]
      rw [mul_add, mul_add, mul_div_cancel₀ _ hε.ne']
      linarith [mul_pos hε (show 0 < 2 * R by positivity)]
    filter_upwards [hball T] with n hn z hz
    have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR hz
    have hzT := Metric.closedBall_subset_closedBall hRT (hKR hz)
    have hZT : (0 : ℂ) ∈ Metric.closedBall 0 (T / 2) := Metric.mem_closedBall_self (by positivity)
    obtain ⟨hd, hf⟩ := hKoebe (Q n) 0 T hpos (hrestrict hn) z hzT 0 hZT
    simp only [h₀ n, h₁ n, sub_zero, div_one] at hd hf
    constructor
    · by_cases hz₀ : z = 0
      · simpa [hz₀, h₀] using hε
      · have hi := hf hz₀
        rw [div_sub' hz₀, mul_one, norm_div] at hi
        have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz₀
        rw [dist_eq_norm]
        apply ((div_le_iff₀ hnz).1 hi).trans_lt
        calc
          C * (‖z‖ / T) * ‖z‖ ≤ C * (R / T) * R :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hzR hpos.le) hC.le) hzR
              (norm_nonneg _) (by positivity)
          _ < ε := by
            rw [← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ hpos]
            nlinarith [mul_pos hC (show 0 < R by linarith)]
    · rw [dist_eq_norm]
      apply hd.trans_lt
      rw [← mul_div_assoc, div_lt_iff₀ hpos]
      exact (mul_le_mul_of_nonneg_left hzR hC.le).trans_lt
        ((lt_add_of_pos_left _ (by positivity : 0 < C * R * R)).trans heT)
  refine ⟨⟨hV, fun K hK _ ε hε => (hests K hK ε hε).mono fun _ h z hz => (h z hz).1⟩,
    ⟨hV, fun K hK _ ε hε => (hests K hK ε hε).mono fun _ h z hz => (h z hz).2⟩, ?_⟩
  constructor
  · intro K hK _
    obtain ⟨R, hR, hKR⟩ := hbound K hK
    exact (himage R (by linarith)).mono fun n hn => hKR.trans (hn.1.trans (image_mono hn.2))
  · intro K hK _ ε hε
    obtain ⟨R, hR, hKR⟩ := hbound K hK
    filter_upwards [himage R (by linarith),
      hests _ (isCompact_closedBall (0 : ℂ) (8 * R)) ε hε] with n hn he z hz
    obtain ⟨w, hw, hq⟩ := hn.1 (hKR hz)
    rw [← hq]
    change dist (Function.invFunOn (Q n) (V n) (Q n w)) (Q n w) < ε
    rw [(hQ n).2.leftInvOn_invFunOn (hn.2 hw), dist_comm]
    exact (he w (Metric.ball_subset_closedBall hw)).1

private theorem inverse_image_bound {F : Filter ℕ} [F.NeBot] {U : ℕ → Set ℂ}
    {A : ℕ → ℂ → ℂ} {L : ℂ ≃L[ℝ] ℂ} (u v : ℕ → ℂ)
    (hU : EventuallyContainsCompacts F U univ)
    (hA : TendstoLocallyUniformlyOn F dist (fun n => A n '' U n)
      (fun n => chartInverse (U n) (A n)) univ L.symm) :
    ∀ R C₀ : ℝ, 2 ≤ R → (∀ᶠ n in F, ‖u n‖ + ‖v n‖ ≤ C₀) →
      let K := 3 + C₀ + (R + 1) * ‖L.symm.toContinuousLinearMap‖
      ∀ᶠ n in F, disk 0 K ⊆ U n ∧ ∀ z ∈ Metric.closedBall 0 R,
        z ∈ A n '' U n ∧ chartInverse (U n) (A n) z ∈ disk 0 K ∧
        chartInverse (U n) (A n) z + u n ∈ disk 0 K ∧
        chartInverse (U n) (A n) z + v n ∈ disk 0 K := by
  intro R C₀ hR hC
  let K := 3 + C₀ + (R + 1) * ‖L.symm.toContinuousLinearMap‖
  have hball := isCompact_closedBall (0 : ℂ) R
  filter_upwards [hU (Metric.closedBall 0 K) (isCompact_closedBall _ _) (subset_univ _),
    hA.1 _ hball (subset_univ _), hA.2 _ hball (subset_univ _) 1 zero_lt_one, hC]
    with n hn hdom herr hc
  refine ⟨Metric.ball_subset_closedBall.trans hn, fun z hz => ⟨hdom hz, ?_⟩⟩
  have hnormz : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hLin : ‖L.symm z‖ ≤ ‖L.symm.toContinuousLinearMap‖ * R :=
    (L.symm.toContinuousLinearMap.le_opNorm z).trans
      (mul_le_mul_of_nonneg_left hnormz (norm_nonneg _))
  let x := chartInverse (U n) (A n) z
  have he : ‖x - L.symm z‖ < 1 := by simpa [x, dist_eq_norm] using herr z hz
  have hx : ‖x‖ < 1 + ‖L.symm.toContinuousLinearMap‖ * R :=
    (norm_le_norm_sub_add x (L.symm z)).trans_lt (add_lt_add_of_lt_of_le he hLin)
  have hu := norm_add_le x (u n)
  have hv := norm_add_le x (v n)
  have hnon := norm_nonneg L.symm.toContinuousLinearMap
  have hu₀ := norm_nonneg (u n)
  have hv₀ := norm_nonneg (v n)
  change x ∈ Metric.ball 0 K ∧ x + u n ∈ Metric.ball 0 K ∧ x + v n ∈ Metric.ball 0 K
  simp only [Metric.mem_ball, dist_zero_right]
  dsimp [K]
  rw [add_mul]
  exact ⟨by linarith, by linarith, by linarith⟩


open D12Complex (SphereCoordinate sphereCoordinate)
open TransitionSpec QcSpec

open private markedTriple_injective extended_ae from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtLinearQC
open private finiteEmbedding ae_sphericalArea_of_ae_finite from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Weak
open private sphere_chart_quasiMeasurePreserving from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.QcPass

private theorem extended_bound {r : ℝ} {t : ℂ} {ν : PlaneCoefficient (disk 0 r)}
    (hν : ∀ᵐ z ∂(planeArea.restrict (disk 0 r)), ‖ν z‖ ≤ 1) :
    ∀ᵐ x ∂sphericalArea, ‖extendedCoefficient r t ν x‖ ≤ ‖t‖ := by
  apply ae_sphericalArea_of_ae_finite
  have h := (ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 hν
  filter_upwards [(sphere_chart_quasiMeasurePreserving .finite).ae (extended_ae r t ν), h]
    with z hz hb
  change extendedCoefficient r t ν (sphereFinite z) = _ at hz
  rw [hz]
  change ‖Function.extend sphereFinite _ _ (sphereFinite z)‖ ≤ ‖t‖
  rw [finiteEmbedding.injective.extend_apply]
  by_cases hm : z ∈ disk 0 r
  · rw [indicator_of_mem hm, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb hm)
  · rw [indicator_of_notMem hm, norm_zero]
    exact norm_nonneg _

private theorem filtered_integrations {F : Filter ℕ} [F.NeBot]
    (a b C : ℂ) (L : ℂ ≃L[ℝ] ℂ) (r : ℕ → ℝ) (ν : ∀ n, PlaneCoefficient (disk 0 (r n)))
    (hab : ‖b‖ < ‖a‖) (hLC : L C = 1) (hL : ∀ z, L z = realLinearFormula a b z)
    (hb : ∀ n, ∀ᵐ z ∂(planeArea.restrict (disk 0 (r n))), ‖ν n z‖ ≤ 1)
    (hν : CoefficientTendstoLocallyL1 F (fun n => disk 0 (r n)) (fun n z => ν n z)
      univ (fun _ => 1)) :
    ∃ J : ℕ → S ≃ₜ S,
      (∀ n, NormalizedBeltramiSolution (markedTriple C) (markedTriple 1)
        (extendedCoefficient (r n) (b / a) (ν n)) (J n)) ∧
      TendstoLocallyUniformlyOn F dist (fun _ => univ)
        (fun n z => finiteChart (J n (sphereFinite z))) univ L ∧
      TendstoLocallyUniformlyOn F dist (fun _ => univ)
        (fun n z => finiteChart ((J n).symm (sphereFinite z))) univ L.symm := by
  have hC : C ≠ 0 := by
    intro he
    rw [he, map_zero] at hLC
    exact zero_ne_one hLC
  have ht : ‖b / a‖ < 1 := by
    rw [norm_div, div_lt_one (lt_of_le_of_lt (norm_nonneg b) hab)]
    exact hab
  have hex (n : ℕ) := YeChenII.normalized_beltrami _ _ _ _ ht
    (markedTriple_injective hC) (markedTriple_injective (one_ne_zero : (1 : ℂ) ≠ 0))
    (extended_bound (t := b / a) (hb n))
  choose J hJ huniq using hex
  let j := fun n z => finiteChart (J n (sphereFinite z))
  let ji := fun n z => finiteChart ((J n).symm (sphereFinite z))
  -- A frequently failing test would yield a sequence passing every fixed L¹ test.
  have htransfer (P : ℕ → Prop)
      (hP : ∀ σ : ℕ → ℕ,
        CoefficientTendstoLocallyL1 atTop (fun m => disk 0 (r (σ m)))
          (fun m z => ν (σ m) z) univ (fun _ => 1) →
        ∀ᶠ m in atTop, P (σ m)) : ∀ᶠ n in F, P n := by
    by_contra hbad
    have hbad' : ∃ᶠ n in F, ¬ P n := Filter.not_eventually.mp hbad
    let K : ℕ → Set ℂ := fun k => Metric.closedBall 0 (k : ℝ)
    have hK (k : ℕ) : IsCompact (K k) := isCompact_closedBall _ _
    have htest (k : ℕ) : ∃ n, (¬ P n) ∧ K k ⊆ disk 0 (r n) ∧
        IntegrableOn (ν n : ℂ → ℂ) (K k) planeArea ∧
        (∫ z in K k, ‖ν n z - 1‖ ∂planeArea) < 1 / ((k : ℝ) + 1) := by
      obtain ⟨_, hi, ht⟩ := hν.2 (K k) (hK k) (subset_univ _)
      have he := hν.1 _ (hK k) (subset_univ _)
      exact ((hbad'.and_eventually (he.and (hi.and
        (ht.eventually_lt_const (by positivity)))))).exists
    choose σ hσ using htest
    have hc : CoefficientTendstoLocallyL1 atTop (fun m => disk 0 (r (σ m)))
        (fun m z => ν (σ m) z) univ (fun _ => 1) := by
      have hsub (A : Set ℂ) (hA : IsCompact A) : ∀ᶠ m in atTop, A ⊆ K m := by
        obtain ⟨R, hR⟩ := hA.isBounded.subset_closedBall (0 : ℂ)
        obtain ⟨m, hm⟩ := exists_nat_ge R
        exact eventually_atTop.2 ⟨m, fun n hn =>
          hR.trans (Metric.closedBall_subset_closedBall (hm.trans (by exact_mod_cast hn)))⟩
      refine ⟨fun A hA _ => (hsub A hA).mono fun m hm => hm.trans (hσ m).2.1,
        fun A hA _ => ⟨integrableOn_const (hs := hA.measure_lt_top.ne),
          (hsub A hA).mono (fun m hm => (hσ m).2.2.1.mono_set hm), ?_⟩⟩
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat
      · exact Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _
      · filter_upwards [hsub A hA] with m hm
        have hone : IntegrableOn (fun _ : ℂ => (1 : ℂ)) (K m) planeArea :=
          integrableOn_const (hs := (hK m).measure_lt_top.ne)
        have hi := ((hσ m).2.2.1.sub hone).norm
        exact (setIntegral_mono_set hi (Eventually.of_forall fun _ => norm_nonneg _)
          (Eventually.of_forall hm)).trans (hσ m).2.2.2.le
    obtain ⟨m, hm⟩ := (hP σ hc).exists
    exact (hσ m).1 hm
  have hseq (σ : ℕ → ℕ)
      (hc : CoefficientTendstoLocallyL1 atTop (fun m => disk 0 (r (σ m)))
        (fun m z => ν (σ m) z) univ (fun _ => 1)) (K : Set ℂ) (hK : IsCompact K) :
      TendstoUniformlyOn (fun m => j (σ m)) L atTop K ∧
        TendstoUniformlyOn (fun m => ji (σ m)) L.symm atTop K := by
    obtain ⟨E, J', hE, hEf, hJ', _, _, hlim⟩ :=
      YeChenII.RtLinearQC.linear_solution_limit a b C (fun m => r (σ m)) (fun m => ν (σ m)) hab hC
        ((hL C).symm.trans hLC) (fun m => hb (σ m)) hc
    have he (m : ℕ) : J' m = J (σ m) := huniq (σ m) _ (hJ' m)
    have hinv (z : ℂ) : finiteChart (E.symm (sphereFinite z)) = L.symm z := by
      have hl := hEf (L.symm z)
      rw [← hL, L.apply_symm_apply] at hl
      change DiskSpec.finiteChart (E.symm (DiskSpec.sphereFinite z)) = L.symm z
      rw [← hl, E.symm_apply_apply]
      rfl
    have hL' : (L : ℂ → ℂ) = realLinearFormula a b := funext hL
    have hinv' : (fun z => DiskSpec.finiteChart (E.symm (DiskSpec.sphereFinite z))) =
        (L.symm : ℂ → ℂ) := funext hinv
    simpa only [he, ← hL', hinv', j, ji] using hlim K hK
  refine ⟨J, hJ, ⟨fun _ _ _ => Eventually.of_forall fun _ => subset_univ _, ?_⟩,
    ⟨fun _ _ _ => Eventually.of_forall fun _ => subset_univ _, ?_⟩⟩
  · intro K hK _ ε hε
    apply htransfer
    intro σ hσ
    exact (Metric.tendstoUniformlyOn_iff.1 (hseq σ hσ K hK).1 ε hε).mono
      fun _ h z hz => by simpa [dist_comm] using h z hz
  · intro K hK _ ε hε
    apply htransfer
    intro σ hσ
    exact (Metric.tendstoUniformlyOn_iff.1 (hseq σ hσ K hK).2 ε hε).mono
      fun _ h z hz => by simpa [dist_comm] using h z hz

open GermSpec (Model Holomorphic ComponentwiseNonconstant)
open private weak_eq_congr_coefficient nonconstant_plane_source_of_inj
  conformal_weak_precomp inverse_coordinate_target inverse_coordinate_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Deform
open private equation_congr from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak
open private restricted_coefficient_chart_ae chart_open_source from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Transition
open private coordinate_inv_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify

private theorem finite_roundtrip {x : S} (h : x ≠ sphereInfty) :
    sphereFinite (finiteChart x) = x := by
  induction x using OnePoint.rec with
  | infty => exact (h rfl).elim
  | coe z => rfl

private theorem finite_reciprocal_coordinate :
    finiteChart ∘ (sphereCoordinate .reciprocal).symm = fun z : ℂ => z⁻¹ := by
  funext z
  change finiteChart (D12Complex.infinityParametrization z) = z⁻¹
  by_cases hz : z = 0
  · subst z
    rw [D12Complex.infinityParametrization_zero, inv_zero]
    rfl
  · rw [D12Complex.infinityParametrization_ne_zero _ hz]
    rfl

private theorem lifted_plane_solution {U : Set ℂ} {β : SphereCoefficient univ}
    {g : ℂ → S} (hg : PlaneSphereWeakBeltrami U
      (fun z => β (sphereFinite z)) g) :
    SphereWeakBeltrami (sphereFinite '' U) (restrictCoefficient β (sphereFinite '' U))
      (g ∘ finiteChart) := by
  let W := sphereFinite '' U
  have hW : IsOpen W := OnePoint.isOpenEmbedding_coe.isOpenMap U hg.1
  have hfin : MapsTo finiteChart W U := by rintro _ ⟨z, hz, rfl⟩; exact hz
  have hcont : ContinuousOn (g ∘ finiteChart) W :=
    hg.2.1.comp (D12Complex.continuousOn_finiteCoordinate.mono
      (by rintro _ ⟨z, hz, rfl⟩; exact OnePoint.coe_ne_infty z)) hfin
  refine ⟨hW, hcont, fun c d => ?_⟩
  let D := sphereMapCoordinateDomain W (g ∘ finiteChart) c d
  let T := finiteChart ∘ (sphereCoordinate c).symm
  have hD : IsOpen D := by
    have hS : IsOpen (sourceCoordinateDomain W c) := by
      change IsOpen ((sphereCoordinate c).target ∩ (sphereCoordinate c).symm ⁻¹' W)
      rw [inverse_coordinate_target, univ_inter]
      exact hW.preimage (coordinate_inv_continuous c)
    exact (hcont.comp (coordinate_inv_continuous c).continuousOn
      (fun _ hz => hz.2)).isOpen_inter_preimage hS (chart_open_source d)
  have hc (z : ℂ) (hz : z ∈ D) : (sphereCoordinate c).symm z ∈ W := hz.1.2
  have hre (z : ℂ) (hz : z ∈ D) : sphereFinite (T z) = (sphereCoordinate c).symm z :=
    finite_roundtrip (by
      obtain ⟨w, _, he⟩ := hc z hz
      rw [← he]
      exact OnePoint.coe_ne_infty w)
  have hm : MapsTo T D (U ∩ g ⁻¹' (sphereCoordinate d).source) :=
    fun z hz => ⟨hfin (hc z hz), hz.2⟩
  have hT : DiskSpec.HolomorphicOn D T := by
    refine ⟨hD, fun z hz => ?_⟩
    cases c with
    | finite => exact differentiableAt_id
    | reciprocal =>
      have he : T = fun z : ℂ => z⁻¹ := finite_reciprocal_coordinate
      rw [he]
      have hn : z ≠ 0 := by
        intro he
        subst z
        obtain ⟨w, _, hw⟩ := hc 0 hz
        change sphereFinite w = D12Complex.infinityParametrization 0 at hw
        rw [D12Complex.infinityParametrization_zero] at hw
        exact OnePoint.coe_ne_infty w hw
      exact (hasDerivAt_inv hn).differentiableAt
  have hi : InjOn T D := fun z hz w hw he =>
    (sphereCoordinate c).symm.injOn hz.1.1 hw.1.1
      ((hre z hz).symm.trans ((congrArg sphereFinite he).trans (hre w hw)))
  have hw := conformal_weak_precomp hT hi hm (hg.2.2 d)
  have he : EqOn (sphereCoefficientIn c β)
      (planeBeltramiPull T (fun z => β (sphereFinite z))) D := by
    intro z hz
    cases c with
    | finite =>
      change β (sphereFinite z) = beltramiPullValue (deriv id z) (β (sphereFinite z))
      simp [deriv_id, CoefficientSpec.beltramiPullValue]
    | reciprocal =>
      have he : T = fun z : ℂ => z⁻¹ := finite_reciprocal_coordinate
      change beltramiPullValue (-(z ^ 2)⁻¹) (β (sphereFinite z⁻¹)) =
        beltramiPullValue (deriv T z) (β (sphereFinite (T z)))
      rw [he, deriv_inv]
  exact weak_eq_congr_coefficient (equation_congr (fun _ _ => rfl) he hw)
    (restricted_coefficient_chart_ae β hW c hD inter_subset_left).symm

private theorem locally_uniform_comp {F : Filter ℕ} {U V : ℕ → Set ℂ}
    {f g : ℕ → ℂ → ℂ} {f₀ g₀ : ℂ → ℂ}
    (hf : TendstoLocallyUniformlyOn F dist U f univ f₀)
    (hg : TendstoLocallyUniformlyOn F dist V g univ g₀)
    (hf₀ : UniformContinuous f₀) (hg₀ : Continuous g₀) :
    TendstoLocallyUniformlyOn F dist (fun n => compDomain (V n) (g n) (U n))
      (fun n => f n ∘ g n) univ (f₀ ∘ g₀) := by
  have hbounded (K : Set ℂ) (hK : IsCompact K) :
      ∃ B : Set ℂ, IsCompact B ∧ ∀ᶠ n in F, MapsTo (g n) K B := by
    obtain ⟨R, hR⟩ := (hK.image hg₀).isBounded.subset_closedBall (0 : ℂ)
    refine ⟨Metric.closedBall 0 (R + 1), isCompact_closedBall _ _, ?_⟩
    filter_upwards [hg.2 K hK (subset_univ _) 1 zero_lt_one] with n hn z hz
    have he := hn z hz
    have hr := Metric.mem_closedBall.mp (hR (mem_image_of_mem g₀ hz))
    exact Metric.mem_closedBall.mpr ((dist_triangle (g n z) (g₀ z) 0).trans
      (by linarith))
  constructor
  · intro K hK _
    obtain ⟨B, hB, hmap⟩ := hbounded K hK
    filter_upwards [hmap, hf.1 B hB (subset_univ _), hg.1 K hK (subset_univ _)]
      with n hmn hBn hKn z hz
    exact ⟨hKn hz, hBn (hmn hz)⟩
  · intro K hK _ ε hε
    obtain ⟨B, hB, hmap⟩ := hbounded K hK
    obtain ⟨δ, hδ, he⟩ := Metric.uniformContinuous_iff.1 hf₀ (ε / 2) (by positivity)
    filter_upwards [hmap, hf.2 B hB (subset_univ _) (ε / 2) (by positivity),
      hg.2 K hK (subset_univ _) δ hδ] with n hn hfn hgn z hz
    have h₁ := hfn (g n z) (hn hz)
    have h₂ := he (hgn z hz)
    change dist (f n (g n z)) (f₀ (g₀ z)) < ε
    exact (dist_triangle _ (f₀ (g n z)) _).trans_lt (by linarith)

private theorem locally_uniform_congr {F : Filter ℕ} {U V : ℕ → Set ℂ}
    {f g : ℕ → ℂ → ℂ} {f₀ : ℂ → ℂ}
    (hf : TendstoLocallyUniformlyOn F dist U f univ f₀)
    (hsub : ∀ n, U n ⊆ V n) (he : ∀ n, EqOn (g n) (f n) (U n)) :
    TendstoLocallyUniformlyOn F dist V g univ f₀ := by
  refine ⟨fun K hK hKU => (hf.1 K hK hKU).mono fun n hn => hn.trans (hsub n), ?_⟩
  intro K hK hKU ε hε
  filter_upwards [hf.1 K hK hKU, hf.2 K hK hKU ε hε] with n hKn hn z hz
  simpa only [he n (hKn hz)] using hn z hz


theorem phase_normalization : phase_normalization_type := by
  intro d hd F f μ phase r Y hμ
  dsimp only
  intro hY hlim
  let μ₁ : SphereCoefficient univ := (phase : ℂ) • μ
  have he : (μ₁ : S → ℂ) =ᵐ[sphericalArea.restrict univ]
      (fun x => (phase : ℂ) * μ x) := AEEqFun.coeFn_smul _ _
  have he' : (μ₁ : S → ℂ) =ᵐ[sphericalArea] (fun x => (phase : ℂ) * μ x) := by
    simpa only [Measure.restrict_univ] using he
  refine ⟨μ₁, he', ?_, invariant_of_ae_scalar f hμ.1.2.1 he, ?_⟩
  · have hnorm : ∀ᵐ x ∂sphericalArea, ‖μ x‖ = 0 ∨ ‖μ x‖ = 1 := by
      have hh : ∀ᵐ x ∂sphericalArea.restrict univ, ‖μ x‖ = 0 ∨ ‖μ x‖ = 1 := hμ.2
      simpa only [Measure.restrict_univ] using hh
    filter_upwards [he', hnorm] with x hx hm
    rw [hx, norm_mul, phase.property, one_mul]
    rcases hm with h | h <;> simp [h]
  · apply locally_l1_congr hlim
    intro n
    have hp := YeChenII.coefficientPull_ae (M := .plane) (N := .sphere) (hY n).1
      (nonconstant_plane_source_of_inj (N := .sphere) Metric.isOpen_ball (hY n).2)
      isOpen_univ (mapsTo_univ _ _) he
    rw [YeChenII.coefficientPull_coordinates.2.1, YeChenII.coefficientPull_coordinates.2.1] at hp
    exact hp

open private univalent_deriv_ne from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe

set_option maxHeartbeats 1000000 in
theorem fixed_deformation_coordinates : fixed_deformation_coordinates_type := by
  intro d F hF f μ p q r Y u v a b C L hp₀ hp₁ hq₀ hq₁ hμ hinv hab hLC hL
  dsimp only
  intro hY hμlim
  let U := fun n => disk 0 (r n)
  let t := b / a
  have ht : ‖t‖ < 1 := (norm_div b a).trans_lt
    ((div_lt_one (lt_of_le_of_lt (norm_nonneg b) hab)).2 hab)
  obtain ⟨β, H, g, hβ, hH, hg, hdeg, hg₀, hg₁, hzero⟩ :=
    marked_deformation f μ p t hp₀ hp₁ hμ hinv ht
  have hYn (n : ℕ) : DiskSpec.PlaneSphereUnivalentOn (U n) (Y n) := (hY n).2.1
  have hYo (n : ℕ) : IsOpen (U n) := Metric.isOpen_ball
  have hYnc (n : ℕ) : ComponentwiseNonconstant (U n) (Y n) :=
    nonconstant_plane_source_of_inj (N := .sphere) (hYo n) (hYn n).2
  have hmeas (n : ℕ) := YeChenII.coefficientPull_measurable (M := .plane) (N := .sphere) (hYn n).1
  let ν (n : ℕ) : PlaneCoefficient (U n) :=
    AEEqFun.mk (planeSphereBeltramiPull (Y n) μ) (by
      change AEStronglyMeasurable (CoefficientSpec.planeSphereBeltramiPull (Y n) μ) _
      rw [← YeChenII.coefficientPull_coordinates.2.1]
      have hm := ((μ.measurable.comp_aemeasurable (hmeas n).1).mul
        (hmeas n).2).aestronglyMeasurable
      exact hm.congr (Eventually.of_forall fun z => by
        simp [CoefficientLawsSpec.coefficientPull, CoefficientSpec.beltramiPullValue]))
  have hν (n : ℕ) : (ν n : ℂ → ℂ) =ᵐ[planeArea.restrict (U n)]
      planeSphereBeltramiPull (Y n) μ := AEEqFun.coeFn_mk ..
  have hνb (n : ℕ) : ∀ᵐ z ∂(planeArea.restrict (U n)), ‖ν n z‖ ≤ 1 := by
    have hb' : ∀ᵐ x ∂sphericalArea.restrict univ, ‖μ x‖ ≤ 1 := by simpa using hμ
    have hn := (YeChenII.coefficientPull_norm (M := .plane) (N := .sphere) (μ : S → ℂ)
      (hYn n).1 (hYnc n) isOpen_univ (mapsTo_univ _ _)).2 1 hb'
    rw [YeChenII.coefficientPull_coordinates.2.1] at hn
    filter_upwards [hν n, hn] with z hz he
    simpa [hz] using he
  have hνlim : CoefficientTendstoLocallyL1 F U (fun n z => ν n z) univ (fun _ => 1) := by
    exact locally_l1_congr hμlim hν
  obtain ⟨J, hJ, hjlim, hjilim⟩ := filtered_integrations a b C L r ν hab hLC hL hνb hνlim
  refine ⟨β, H, g, ν, J, hβ, hH, hg, hdeg, hg₀, hg₁, hzero, hν, hJ, hjlim, hjilim, ?_⟩
  let j := fun n z => finiteChart (J n (sphereFinite z))
  let ji := fun n z => finiteChart ((J n).symm (sphereFinite z))
  let V := fun n => j n '' U n
  let M := mobiusNormalization p q
  let Z := fun n z => finiteChart (M (H (Y n (ji n z))))
  let P := fun (n : ℕ) z => Z n 0 + deriv (Z n) 0 * z
  let Pinv := fun (n : ℕ) z => (z - Z n 0) / deriv (Z n) 0
  let Q := fun n z => Pinv n (Z n z)
  let A := fun n z => Pinv n (finiteChart (M (H (Y n z))))
  let Ainv := fun n => chartInverse (U n) (A n)
  have hfix0 (n : ℕ) : J n (sphereFinite 0) = sphereFinite 0 := (hJ n).1.2.2 0
  have hjInfty (n : ℕ) : J n sphereInfty = sphereInfty := (hJ n).1.2.2 2
  have hjiInfty (n : ℕ) : (J n).symm sphereInfty = sphereInfty :=
    (J n).toEquiv.symm_apply_eq.mpr (hjInfty n).symm
  have hjf (n : ℕ) (z : ℂ) : sphereFinite (j n z) = J n (sphereFinite z) :=
    finite_roundtrip (fun h => OnePoint.coe_ne_infty z ((J n).injective (h.trans (hjInfty n).symm)))
  have hjif (n : ℕ) (z : ℂ) : sphereFinite (ji n z) = (J n).symm (sphereFinite z) :=
    finite_roundtrip (fun h => OnePoint.coe_ne_infty z
      ((J n).symm.injective (h.trans (hjiInfty n).symm)))
  have hleft (n : ℕ) (z : ℂ) : ji n (j n z) = z := by
    change finiteChart ((J n).symm (sphereFinite (j n z))) = z
    rw [hjf, Homeomorph.symm_apply_apply]
    rfl
  have hright (n : ℕ) (z : ℂ) : j n (ji n z) = z := by
    change finiteChart (J n (sphereFinite (ji n z))) = z
    rw [hjif, Homeomorph.apply_symm_apply]
    rfl
  have hjiV (n : ℕ) (z : ℂ) (hz : z ∈ V n) : ji n z ∈ U n := by
    obtain ⟨w, hw, rfl⟩ := hz
    rwa [hleft]
  have hV₀ (n : ℕ) : 0 ∈ V n := by
    refine ⟨0, Metric.mem_ball_self (hY n).1, ?_⟩
    change finiteChart (J n (sphereFinite 0)) = 0
    rw [hfix0]
    rfl
  have hV : EventuallyContainsCompacts F V univ := by
    have h := locally_uniform_comp
      (f := fun _ z => z) (f₀ := id)
      (show TendstoLocallyUniformlyOn F dist U (fun _ z => z) univ id from
        ⟨hμlim.1, fun K hK hKU ε hε => Eventually.of_forall fun n z hz => by simpa using hε⟩)
      hjilim uniformContinuous_id L.symm.continuous
    intro K hK hKU
    exact (h.1 K hK hKU).mono fun n hn z hz =>
      ⟨ji n z, (hn hz).2, hright n z⟩
  have hH₀ : H p.val.1 = p.val.1 := hH.1.2.2 0
  have hH₁ : H p.val.2.1 = p.val.2.1 := hH.1.2.2 1
  have hM := YeChenII.mobiusNormalization_unique p q
  have hMi := YeChenII.mobiusNormalization_inverse p q
  have hMinj : Function.Injective M := hMi.2.2.1.injective
  have hM₀ : M p.val.1 = sphereInfty := hM.2.1.trans hq₀
  have hM₁ : M p.val.2.1 = sphereFinite 0 := hM.2.2.1.trans hq₁
  have homit (n : ℕ) (z : ℂ) (hz : z ∈ V n) :
      M (H (Y n (ji n z))) ≠ sphereInfty ∧ M (H (Y n (ji n z))) ≠ sphereFinite 0 := by
    have he := (hY n).2.2 (hjiV n z hz)
    refine ⟨fun h => he ?_, fun h => he ?_⟩
    · rw [H.injective ((hMinj (h.trans hM₀.symm)).trans hH₀.symm)]
      exact hp₀
    · rw [H.injective ((hMinj (h.trans hM₁.symm)).trans hH₁.symm)]
      exact hp₁
  have hZhol (n : ℕ) : DiskSpec.HolomorphicOn (V n) (Z n) := by
    let W := sphereFinite '' U n
    let βJ := extendedCoefficient (r n) t (ν n)
    let G := H ∘ Y n
    have hG := YeChenII.beltrami_in_local_coordinate hH.2.2 (hYn n) (mapsTo_univ _ _)
    have heβ : (β : S → ℂ) =ᵐ[sphericalArea.restrict univ] (fun x => t * μ x) := by
      simpa using hβ
    have hβpull := YeChenII.coefficientPull_ae (M := .plane) (N := .sphere)
      (hYn n).1 (hYnc n) isOpen_univ (mapsTo_univ _ _) heβ
    rw [YeChenII.coefficientPull_coordinates.2.1, YeChenII.coefficientPull_coordinates.2.1] at hβpull
    have helic : planeSphereBeltramiPull (Y n) β =ᵐ[planeArea.restrict (U n)]
        (fun z => βJ (sphereFinite z)) := by
      have he := ((sphere_chart_quasiMeasurePreserving .finite).ae
        (extended_ae (r n) t (ν n))).filter_mono (ae_restrict_le (s := U n))
      filter_upwards [hβpull, he, hν n, ae_restrict_mem (hYo n).measurableSet] with z hz hze hn hzU
      change βJ (sphereFinite z) = Function.extend DiskSpec.sphereFinite
        ((U n).indicator (fun z => t * ν n z)) (fun _ => 0) (DiskSpec.sphereFinite z) at hze
      change CoefficientSpec.planeSphereBeltramiPull (Y n) β z = βJ (sphereFinite z)
      rw [hz, hze, finiteEmbedding.injective.extend_apply, indicator_of_mem hzU, hn]
      simp only [CoefficientSpec.planeSphereBeltramiPull, mul_assoc]
    have hGp : PlaneSphereWeakBeltrami (U n) (fun z => βJ (sphereFinite z)) G :=
      ⟨hG.1, hG.2.1, fun e => weak_eq_congr_coefficient (hG.2.2 e)
        (helic.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)))⟩
    have hhol := YeChenII.normalized_beltrami_sphere_transition _ _ _ _ (J n) ht
      (extended_bound (t := t) (hνb n)) (hJ n) W (G ∘ finiteChart) (lifted_plane_solution hGp)
    have hmap : MapsTo sphereFinite (V n) (J n '' W) := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨sphereFinite z, mem_image_of_mem _ hz, (hjf n z).symm⟩
    have hVopen : IsOpen (V n) := by
      have he : V n = sphereFinite ⁻¹' (J n '' W) := by
        ext z
        constructor
        · exact fun hz => hmap hz
        · rintro ⟨_, ⟨w, hw, rfl⟩, he⟩
          exact ⟨w, hw, (congrArg finiteChart he)⟩
      rw [he]
      exact ((J n).isOpenMap W (OnePoint.isOpenEmbedding_coe.isOpenMap _ (hYo n))).preimage
        D12Complex.continuous_sphereFinite
    have hFin := YeChenII.Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
      (holomorphic_restrict (M := .plane) (N := .sphere) (inverse_coordinate_holomorphic .finite)
        hVopen (subset_univ _)) hhol hmap
    have hMZ := YeChenII.Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
      hFin hMi.1 (mapsTo_univ _ _)
    refine ⟨hVopen, fun z hz => ?_⟩
    have hz' := (YeChenII.Germs.holomorphic_iff (M := .plane) (N := .sphere) _ _).1 hMZ
    exact (hz'.2 z hz).2 () .finite trivial (homit n z hz).1 |>.differentiableAt
  have hZinj (n : ℕ) : InjOn (Z n) (V n) := by
    intro z hz w hw he
    have hn := (homit n z hz).1
    have hw' := (homit n w hw).1
    have he' := congrArg sphereFinite he
    change sphereFinite (finiteChart _) = sphereFinite (finiteChart _) at he'
    rw [finite_roundtrip hn, finite_roundtrip hw'] at he'
    exact congrArg (j n) ((hYn n).2 (hjiV n z hz) (hjiV n w hw)
      (H.injective (hMinj he'))) |> fun h => by simpa only [hright] using h
  have hD (n : ℕ) : deriv (Z n) 0 ≠ 0 := by
    obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp (hZhol n).1 0 (hV₀ n)
    exact univalent_deriv_ne hs
      ⟨holomorphic_restrict (M := .plane) (N := .plane) (hZhol n) Metric.isOpen_ball hsub,
        (hZinj n).mono hsub⟩ (Metric.mem_ball_self hs)
  refine ⟨fun n => ⟨⟨hZhol n, hZinj n⟩, hD n, homit n⟩, ?_⟩
  have hQhol (n : ℕ) : UnivalentOn (V n) (Q n) := by
    refine ⟨⟨(hZhol n).1, fun z hz =>
      (((hZhol n).2 z hz).sub_const _).div_const _⟩, ?_⟩
    intro z hz w hw he
    apply hZinj n hz hw
    exact sub_left_inj.mp ((div_left_inj' (hD n)).mp he)
  have hQ₀ (n : ℕ) : Q n 0 = 0 := by simp [Q, Pinv]
  have hQ₁ (n : ℕ) : deriv (Q n) 0 = 1 := by
    rw [((((hZhol n).2 0 (hV₀ n)).hasDerivAt.sub_const _).div_const _).deriv]
    exact div_self (hD n)
  obtain ⟨hQl, hQ'l, hQil⟩ := expanding_normalization V Q hV hQhol hQ₀ hQ₁
  have hAq (n : ℕ) (z : ℂ) : A n z = Q n (j n z) := by simp only [A, Q, Z, hleft]
  have hAi (n : ℕ) : InjOn (A n) (U n) := fun z hz w hw he =>
    congrArg (ji n) ((hQhol n).2 (mem_image_of_mem _ hz) (mem_image_of_mem _ hw)
      ((hAq n z).symm.trans (he.trans (hAq n w)))) |> fun h => by simpa only [hleft] using h
  have hP (n : ℕ) (z : ℂ) : P n (A n z) = finiteChart (M (H (Y n z))) := by
    dsimp [P, A, Pinv]
    rw [mul_div_cancel₀ _ (hD n)]
    ring
  have hAl : TendstoLocallyUniformlyOn F dist U A univ L := by
    have hc := locally_uniform_comp hQl hjlim uniformContinuous_id L.continuous
    exact locally_uniform_congr hc
      (fun n z hz => by simpa only [hleft] using hjiV n (j n z) hz.2)
      (fun n z _ => hAq n z)
  have hAil : TendstoLocallyUniformlyOn F dist (fun n => A n '' U n) Ainv univ L.symm := by
    let qi := fun n => chartInverse (V n) (Q n)
    have hUniform : UniformContinuous (L.symm : ℂ → ℂ) :=
      L.symm.toContinuousLinearMap.uniformContinuous
    have hc := locally_uniform_comp hjilim hQil hUniform continuous_id
    have himg (n : ℕ) : Q n '' V n = A n '' U n := by
      rw [← image_comp]
      exact image_congr (fun z _ => (hAq n z).symm)
    apply locally_uniform_congr hc (fun n => by rw [himg]; exact inter_subset_left)
    intro n z hz
    have hq := Function.invFunOn_pos hz.1
    obtain ⟨w, hw, he⟩ := hq.1
    have heq : A n w = z := by
      rw [hAq, he]
      exact hq.2
    rw [← heq]
    change Function.invFunOn (A n) (U n) (A n w) = ji n (qi n (A n w))
    rw [(hAi n).leftInvOn_invFunOn hw, heq]
    change w = ji n (Function.invFunOn (Q n) (V n) z)
    rw [← he, hleft]
  exact ⟨hQl, hQ'l, fun n => ⟨hAi n, fun z _ => hAq n z, fun z _ => hP n z⟩,
    hAl, hAil, inverse_image_bound u v hμlim.1 hAil⟩

end YeChenII.RtDeformations
