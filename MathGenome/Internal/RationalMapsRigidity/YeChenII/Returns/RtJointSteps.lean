import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtJointSteps
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtDeformations
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue

open Filter MeasureTheory Set Function
open scoped Topology Asymptotics

noncomputable section

namespace YeChenII.RtJointSteps

open DiskSpec CoefficientSpec DegreeDefsSpec RatdefsSpec LimitSpec
open RtTranslationsSpec RtLinearQCSpec QcIntegrationSpec MobiusSpec
open RtJointStepsSpec

private theorem linear_secant {A : ℂ → ℂ} {L : ℂ ≃L[ℝ] ℂ} {x y : ℂ} {e : ℝ}
    (hx : ‖A x - L x‖ ≤ e) (hy : ‖A y - L y‖ ≤ e) :
    ‖(A y - A x) - L (y - x)‖ ≤ 2 * e := by
  rw [map_sub, show A y - A x - (L y - L x) = (A y - L y) - (A x - L x) by ring]
  linarith [norm_sub_le (A y - L y) (A x - L x)]

private theorem holomorphic_secant {A : ℂ → ℂ} {C x y : ℂ} {K e : ℝ}
    (hA : ∀ z ∈ Metric.closedBall 0 (K + 1), DifferentiableAt ℂ A z)
    (he : ∀ z ∈ Metric.closedBall 0 (K + 1), ‖A z - z / C‖ ≤ e)
    (hx : x ∈ Metric.closedBall 0 K) (hy : y ∈ Metric.closedBall 0 K) :
    ‖(A y - A x) - (y - x) / C‖ ≤ e * ‖y - x‖ := by
  let E := fun z => A z - z / C
  have hE (z) (hz : z ∈ Metric.closedBall 0 (K + 1)) : DifferentiableAt ℂ E z :=
    (hA z hz).sub (differentiableAt_id.div_const C)
  have hsub (z) (hz : z ∈ Metric.closedBall (0 : ℂ) K) :
      Metric.closedBall z 1 ⊆ Metric.closedBall 0 (K + 1) := by
    intro w hw
    rw [Metric.mem_closedBall] at hz hw ⊢
    linarith [dist_triangle w z 0]
  -- A unit circle about each point of the smaller disk controls the derivative there.
  have hder (z) (hz : z ∈ Metric.closedBall (0 : ℂ) K) : ‖deriv E z‖ ≤ e := by
    have hcont : DiffContOnCl ℂ E (Metric.ball z 1) :=
      ⟨fun w hw => (hE w (hsub z hz (Metric.ball_subset_closedBall hw))).differentiableWithinAt,
        fun w hw => (hE w (hsub z hz (Metric.closure_ball_subset_closedBall hw))).continuousAt.continuousWithinAt⟩
    simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hcont
      (fun w hw => he w (hsub z hz (Metric.sphere_subset_closedBall hw)))
  have hnorm := (convex_closedBall (0 : ℂ) K).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => hE z (Metric.closedBall_subset_closedBall (by linarith) hz)) hder hx hy
  change ‖A y - y / C - (A x - x / C)‖ ≤ _ at hnorm
  rw [sub_div]
  convert hnorm using 2
  ring

private theorem normalized_linear_step {L : ℂ ≃L[ℝ] ℂ} {r s : ℝ} {B : ℂ}
    (hr : r ≠ 0) (hs : s ≠ 0) :
    L (r • B) / (((r / s : ℝ)) : ℂ) = s • L B := by
  rw [map_smul, Complex.real_smul, Complex.real_smul, Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr hr, Complex.ofReal_ne_zero.mpr hs]

private theorem normalized_quotient_step {r : ℝ} {B C : ℂ} (hr : r ≠ 0) :
    (r • B) / C / (r : ℂ) = B / C := by
  rw [Complex.real_smul, mul_div_assoc, mul_comm]
  exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hr)

private theorem norm_normalized_sub {x y v : ℂ} {η : ℝ} (hη : 0 < η) :
    ‖x / (η : ℂ) - v‖ ≤ ‖x - y‖ / η + ‖y / (η : ℂ) - v‖ := by
  have he : x / (η : ℂ) - v = (x - y) / (η : ℂ) + (y / (η : ℂ) - v) := by
    rw [sub_div]
    ring
  rw [he]
  simpa only [norm_div, Complex.norm_real, Real.norm_of_nonneg hη.le] using
    norm_add_le ((x - y) / (η : ℂ)) (y / (η : ℂ) - v)

private theorem step_asymptotics {F : Filter ℕ} {U : ℕ → Set ℂ}
    {A I : ℕ → ℂ → ℂ} {L : ℂ ≃L[ℝ] ℂ} {ρ : ℕ → ℝ}
    {Bn Cn : ℕ → ℂ} {B C : ℂ} {short : Bool} {l : ℕ}
    (hl : 1 ≤ l) (hρ : ∀ᶠ n in F, 0 < ρ n)
    (hBn : Tendsto Bn F (𝓝 B)) (hCn : Tendsto Cn F (𝓝 C))
    (hBn₁ : ∀ᶠ n in F, ‖Bn n‖ ≤ 1)
    (hLC : L C = 1)
    (hL : if short then ∀ z, L z = z / C
      else L B = (l : ℝ)⁻¹ • stepDirection short B C)
    (hA : TendstoLocallyUniformlyOn F dist U A univ L)
    (hHol : short = true → ∀ n z, z ∈ U n → DifferentiableAt ℂ (A n) z)
    (hLower : short = false → ∃ m > (0 : ℝ), ∀ᶠ n in F, m ≤ ρ n)
    (R K : ℝ)
    (hArg : ∀ᶠ n in F, ∀ z ∈ Metric.closedBall 0 R,
      A n (I n z) = z ∧ I n z ∈ Metric.closedBall 0 K ∧
      I n z + ρ n • Bn n ∈ Metric.closedBall 0 K ∧ I n z + Cn n ∈ Metric.closedBall 0 K) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in F, 0 < stepScale short l (ρ n) ∧
      ∀ z ∈ Metric.closedBall 0 R,
        ‖(A n (I n z + ρ n • Bn n) - z) / (stepScale short l (ρ n) : ℂ) -
          stepDirection short B C‖ < ε ∧
        ‖A n (I n z + Cn n) - (z + 1)‖ < ε := by
  intro ε hε
  have hG : ∀ᶠ n in F, ∀ z ∈ Metric.closedBall 0 R,
      ‖A n (I n z + Cn n) - (z + 1)‖ < ε := by
    have hCn' : Tendsto (fun n => L (Cn n)) F (𝓝 (1 : ℂ)) :=
      hLC ▸ L.continuous.continuousAt.tendsto.comp hCn
    filter_upwards [hArg, hA.2 _ (isCompact_closedBall 0 K) (subset_univ _) (ε / 8) (by positivity),
      (Metric.tendsto_nhds.1 hCn') (ε / 2) (by positivity)] with n hn he hc z hz
    obtain ⟨hI, hx, _, hy⟩ := hn z hz
    simp only [dist_eq_norm] at he hc
    have herr := linear_secant (L := L) (le_of_lt (he _ hx)) (le_of_lt (he _ hy))
    rw [add_sub_cancel_left, hI] at herr
    have hh := norm_add_le (A n (I n z + Cn n) - z - L (Cn n)) (L (Cn n) - 1)
    rw [show A n (I n z + Cn n) - z - L (Cn n) + (L (Cn n) - 1) =
      A n (I n z + Cn n) - (z + 1) by ring] at hh
    linarith
  have hl' : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  cases short
  · -- At fixed l the comparable-length step has a positive lower bound m/l.
    obtain ⟨m, hm, hmn⟩ := hLower rfl
    let s := (l : ℝ)
    let v := stepDirection false B C
    have hLin : L B = s⁻¹ • v := hL
    have hDir : Tendsto (fun n => s • L (Bn n)) F (𝓝 v) := by
      have hc : Continuous (fun w : ℂ => s • L w) := L.continuous.const_smul s
      have hh := (hc.continuousAt (x := B)).tendsto.comp hBn
      rw [hLin, smul_smul, mul_inv_cancel₀ (show s ≠ 0 from hl'.ne'), one_smul] at hh
      exact hh
    filter_upwards [hG, hArg, hρ, hmn,
      hA.2 _ (isCompact_closedBall 0 K) (subset_univ _) (ε * (m / s) / 8) (by positivity),
      (Metric.tendsto_nhds.1 hDir) (ε / 2) (by positivity)] with n hg ha hp hm' he hd
    have hη : 0 < ρ n / s := div_pos hp hl'
    refine ⟨hη, fun z hz => ⟨?_, hg z hz⟩⟩
    obtain ⟨hI, hx, hy, _⟩ := ha z hz
    simp only [dist_eq_norm] at he hd
    have herr := linear_secant (L := L) (le_of_lt (he _ hx)) (le_of_lt (he _ hy))
    rw [add_sub_cancel_left, hI] at herr
    have hsmall : ‖A n (I n z + ρ n • Bn n) - z - L (ρ n • Bn n)‖ / (ρ n / s) ≤ ε / 4 := by
      apply (div_le_iff₀ hη).2
      have hbound := mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hl').2 hm')
        (show 0 ≤ ε / 4 by positivity)
      linarith
    have hh := norm_normalized_sub (x := A n (I n z + ρ n • Bn n) - z)
      (y := L (ρ n • Bn n)) (v := v) hη
    rw [normalized_linear_step hp.ne' hl'.ne'] at hh
    change ‖(A n (I n z + ρ n • Bn n) - z) / ((ρ n / s : ℝ) : ℂ) - v‖ < ε
    linarith
  · -- The holomorphic secant estimate bounds the error by a multiple of the step length.
    have hLin : ∀ z, L z = z / C := hL
    have hDir : Tendsto (fun n => Bn n / C) F (𝓝 (B / C)) :=
      hBn.div_const C
    filter_upwards [hG, hArg, hρ, hBn₁,
      hA.1 _ (isCompact_closedBall 0 (K + 1)) (subset_univ _),
      hA.2 _ (isCompact_closedBall 0 (K + 1)) (subset_univ _) (ε / 4) (by positivity),
      (Metric.tendsto_nhds.1 hDir) (ε / 2) (by positivity)] with n hg ha hp hBn' hU he hd
    refine ⟨hp, fun z hz => ⟨?_, hg z hz⟩⟩
    obtain ⟨hI, hx, hy, _⟩ := ha z hz
    simp only [dist_eq_norm, hLin] at he hd
    have herr := holomorphic_secant (fun w hw => hHol rfl n w (hU hw))
      (fun w hw => (he w hw).le) hx hy
    rw [add_sub_cancel_left, hI, norm_smul, Real.norm_of_nonneg hp.le] at herr
    have hsmall : ‖A n (I n z + ρ n • Bn n) - z - (ρ n • Bn n) / C‖ / ρ n ≤ ε / 4 := by
      apply (div_le_iff₀ hp).2
      calc
        _ ≤ ε / 4 * (ρ n * ‖Bn n‖) := herr
        _ ≤ ε / 4 * ρ n := by gcongr; exact mul_le_of_le_one_right hp.le hBn'
    have hh := norm_normalized_sub (x := A n (I n z + ρ n • Bn n) - z)
      (y := (ρ n • Bn n) / C) (v := B / C) hp
    rw [normalized_quotient_step hp.ne'] at hh
    change ‖(A n (I n z + ρ n • Bn n) - z) / (ρ n : ℂ) - B / C‖ < ε
    linarith


open GermSpec (Model)
open private finite_roundtrip from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtDeformations

private theorem fixed_steps {d : ℕ} {F : Filter ℕ} [F.NeBot]
    (f : Rat d) (μ : SphereCoefficient univ)
    (p q : MobiusTriple) (r : ℕ → ℝ) (Y : ℕ → ℂ → S) (h k : ℕ → ℕ)
    (ρ : ℕ → ℝ) (Bn Cn : ℕ → ℂ) (B C : ℂ) (short : Bool) (l : ℕ)
    (hp₀ : p.val.1 ∈ criticalSet univ f.val) (hp₁ : p.val.2.1 ∈ criticalSet univ f.val)
    (hq₀ : q.val.1 = sphereInfty) (hq₁ : q.val.2.1 = sphereFinite 0)
    (hμ : ∀ᵐ x ∂sphericalArea, ‖μ x‖ ≤ 1) (hinv : sphereCoefficientInvariant f.val μ)
    (hY : ∀ n, 0 < r n ∧ PlaneSphereUnivalentOn (disk 0 (r n)) (Y n) ∧
      MapsTo (Y n) (disk 0 (r n)) (criticalSet univ f.val)ᶜ)
    (hμlim : CoefficientTendstoLocallyL1 F (fun n => disk 0 (r n))
      (fun n => planeSphereBeltramiPull (Y n) μ) univ (fun _ => 1))
    (hdet : translationDet B C ≠ 0) (hl : 1 ≤ l)
    (hρ : ∀ᶠ n in F, 0 < ρ n) (hBn : Tendsto Bn F (𝓝 B)) (hCn : Tendsto Cn F (𝓝 C))
    (hBn₁ : ∀ᶠ n in F, ‖Bn n‖ ≤ 1)
    (hLower : short = false → ∃ m > (0 : ℝ), ∀ᶠ n in F, m ≤ ρ n)
    (C₀ : ℝ) (hBound : ∀ᶠ n in F, ‖ρ n • Bn n‖ + ‖Cn n‖ ≤ C₀)
    (hTrans : ∀ K : Set ℂ, IsCompact K → ∀ᶠ n in F, ∀ z ∈ K,
      RatdefsSpec.ratIterate f (h n) (Y n z) = Y n (z + ρ n • Bn n) ∧
      RatdefsSpec.ratIterate f (k n) (Y n z) = Y n (z + Cn n)) :
    ∃ T : StepCharts d, FixedStepLimits F f μ p q r Y h k ρ Bn Cn B C short l T := by
  let U := fun n => disk 0 (r n)
  let u := fun n => ρ n • Bn n
  obtain ⟨a, b, L, hab, hL, hLC, hmodel⟩ :=
    RtDeformations.transverse_linear_model B C short l hdet hl
  have hshort : short = true → b = 0 := by
    intro hs
    have hsim : ∀ z : ℂ, L z = z / C := by simpa [hs] using hmodel
    have he₁ := (hL 1).symm.trans (hsim 1)
    have heI := (hL Complex.I).symm.trans (hsim Complex.I)
    simp [realLinearFormula] at he₁ heI
    have he : (a + b) * Complex.I = a * Complex.I + b * -Complex.I := by
      rw [he₁, mul_comm C⁻¹]
      simpa [mul_neg, div_eq_mul_inv] using heI.symm
    have hbi : b * Complex.I = 0 := by linear_combination he / 2
    exact (mul_eq_zero.mp hbi).resolve_right Complex.I_ne_zero
  have hmodel' : if short then ∀ z, L z = z / C
      else L B = (l : ℝ)⁻¹ • stepDirection short B C := by
    cases short
    · simp only [Bool.false_eq_true, ite_false] at hmodel ⊢
      rw [hmodel]
      simp only [stepDirection, Bool.false_eq_true, ite_false, div_eq_mul_inv,
        Complex.ofReal_mul, Complex.ofReal_inv, Complex.real_smul]
      ring
    · exact hmodel
  obtain ⟨β, H, g, ν, J, hβ, hH, hg, hdeg, hg₀, hg₁, hzero, hν, hJ,
      hjlim, hjilim, hZ, hQl, hQ'l, hA, hAl, hAil, hK⟩ :=
    RtDeformations.fixed_deformation_coordinates F f μ p q r Y u Cn a b C L
      hp₀ hp₁ hq₀ hq₁ hμ hinv hab hLC hL hY hμlim
  let T : StepCharts d := ⟨a, b, L, β, H, g, J⟩
  let A := T.Smap p q Y
  let I := T.Sinv p q Y r
  let M := mobiusNormalization p q
  have hM := YeChenII.mobiusNormalization_unique p q
  have hMi := YeChenII.mobiusNormalization_inverse p q
  have hFin (n z) (hz : z ∈ U n) : M (H (Y n z)) ≠ sphereInfty := by
    intro he
    have hh : H p.val.1 = p.val.1 := hH.1.2.2 0
    have hm : M p.val.1 = sphereInfty := hM.2.1.trans hq₀
    have hx := H.injective ((hMi.2.2.1.injective (he.trans hm.symm)).trans hh.symm)
    exact (hY n).2.2 hz (hx ▸ hp₀)
  have hDJ (n : ℕ) : deriv (T.Z p q Y n) 0 ≠ 0 := (hZ n).2.1
  have hA₀ (n : ℕ) : A n 0 = 0 := by
    have hj₀ : J n (sphereFinite 0) = sphereFinite 0 := (hJ n).1.2.2 0
    have hji₀ := (J n).symm_apply_eq.mpr hj₀.symm
    simp only [A, StepCharts.Smap, StepCharts.Pinv, StepCharts.Z, T, hji₀]
    change (finiteChart (M (H (Y n 0))) - finiteChart (M (H (Y n 0)))) / _ = 0
    simp
  have hHol (hs : short = true) (n z) (hz : z ∈ U n) : DifferentiableAt ℂ (A n) z := by
    have hId : (H : S → S) = id := hzero (by rw [hshort hs, zero_div])
    have hMZ := YeChenII.Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
      ((hY n).2.1.1) hMi.1 (mapsTo_univ _ _)
    have hz' := (YeChenII.Germs.holomorphic_iff (M := .plane) (N := .sphere) _ _).1 hMZ
    have hfinite : M (Y n z) ≠ sphereInfty := by simpa [hId] using hFin n z hz
    have hd' := (hz'.2 z hz).2 () .finite trivial hfinite |>.differentiableAt
    change DifferentiableAt ℂ
      (fun w => (finiteChart (M (H (Y n w))) - T.Z p q Y n 0) / deriv (T.Z p q Y n) 0) z
    rw [hId]
    exact (hd'.sub_const _).div_const _
  have hIter : Semiconj H f.val g.val := by
    intro x
    rw [hg]
    simp
  have hReturn (n j : ℕ) (z x w : ℂ) (hx : x ∈ U n) (hw : w ∈ U n)
      (hAx : A n x = z) (hf : RatdefsSpec.ratIterate f j (Y n x) = Y n w) :
      T.returnPoint p q Y j n z ≠ sphereInfty ∧
      T.returnMap p q Y j n z = A n w := by
    have hcoord : mobiusNormalization q p (sphereFinite (T.P p q Y n z)) = H (Y n x) := by
      rw [← hAx]
      have ht : T.P p q Y n (A n x) = finiteChart (M (H (Y n x))) := (hA n).2.2 x hx
      rw [ht, finite_roundtrip (hFin n x hx)]
      exact hMi.2.2.1 _
    have hret : T.returnPoint p q Y j n z = M (H (Y n w)) := by
      change M ((g.val^[j]) (mobiusNormalization q p (sphereFinite (T.P p q Y n z)))) = _
      rw [hcoord]
      exact congrArg M (((hIter.iterate_right j) (Y n x)).symm.trans (congrArg H hf))
    exact ⟨hret ▸ hFin n w hw, by rw [StepCharts.returnMap, hret]; rfl⟩
  have hData (R : ℝ) (hR : 2 ≤ R) :
      let K := 3 + C₀ + (R + 1) * ‖L.symm.toContinuousLinearMap‖
      ∀ᶠ n in F, ∀ z ∈ Metric.closedBall 0 R,
        A n (I n z) = z ∧ I n z ∈ Metric.closedBall 0 K ∧
        I n z + u n ∈ Metric.closedBall 0 K ∧ I n z + Cn n ∈ Metric.closedBall 0 K ∧
        T.returnPoint p q Y (h n) n z ≠ sphereInfty ∧
        T.returnPoint p q Y (k n) n z ≠ sphereInfty ∧
        T.returnMap p q Y (h n) n z = A n (I n z + u n) ∧
        T.returnMap p q Y (k n) n z = A n (I n z + Cn n) := by
    let K := 3 + C₀ + (R + 1) * ‖L.symm.toContinuousLinearMap‖
    filter_upwards [hK R C₀ hR hBound, hTrans (Metric.closedBall 0 K) (isCompact_closedBall _ _)]
      with n hn ht z hz
    obtain ⟨hz', hx, hu, hv⟩ := hn.2 z hz
    have hAx : A n (I n z) = z := (Function.invFunOn_pos hz').2
    have hx' := Metric.ball_subset_closedBall hx
    have he := ht (I n z) hx'
    obtain ⟨hh₁, hh₂⟩ := hReturn n (h n) z (I n z) _ (hn.1 hx) (hn.1 hu) hAx he.1
    obtain ⟨hk₁, hk₂⟩ := hReturn n (k n) z (I n z) _ (hn.1 hx) (hn.1 hv) hAx he.2
    exact ⟨hAx, hx', Metric.ball_subset_closedBall hu, Metric.ball_subset_closedBall hv,
      hh₁, hk₁, hh₂, hk₂⟩
  refine ⟨T, hab, hL, hLC, ?_, hβ, hH, hg, hdeg, hg₀, hg₁, hzero, ⟨ν, hν, hJ⟩,
    fun n => ⟨(hA n).1, hA₀ n, hDJ n⟩, hAl, hAil, hK, ?_, ?_⟩
  · cases short
    · exact hmodel'
    · exact ⟨hshort rfl, hmodel'⟩
  · intro R hR
    exact (hData R hR).mono fun n hn z hz => (hn z hz).2.2.2.2
  · intro R hR ε hε
    let K := 3 + C₀ + (R + 1) * ‖L.symm.toContinuousLinearMap‖
    have hArg : ∀ᶠ n in F, ∀ z ∈ Metric.closedBall 0 R,
        A n (I n z) = z ∧ I n z ∈ Metric.closedBall 0 K ∧
        I n z + u n ∈ Metric.closedBall 0 K ∧ I n z + Cn n ∈ Metric.closedBall 0 K :=
      (hData R hR).mono fun n hn z hz =>
        let hh := hn z hz
        ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩
    have hasym := step_asymptotics (A := A) (I := I) (short := short) hl hρ hBn hCn hBn₁
      hLC hmodel' hAl hHol hLower R K hArg ε hε
    filter_upwards [hData R hR, hasym] with n hd ha
    refine ⟨ha.1, fun z hz => ?_⟩
    have hh := (hd z hz).2.2.2.2
    rw [hh.2.2.1, hh.2.2.2]
    exact ha.2 z hz


private theorem transverse_direction {B C : ℂ} (hdet : translationDet B C ≠ 0) (short : Bool) :
    (stepDirection short B C).im ≠ 0 := by
  cases short
  · change (((( -Real.sign (translationDet B C) : ℝ) : ℂ) * Complex.I).im) ≠ 0
    simp [Complex.mul_im, Real.sign_eq_zero_iff, hdet]
  · have hC : C ≠ 0 := by rintro rfl; exact hdet (by simp [translationDet])
    have hn : Complex.normSq C ≠ 0 := by simpa using hC
    change (B / C).im ≠ 0
    rw [Complex.div_im, ← sub_div]
    apply div_ne_zero _ hn
    intro he
    apply hdet
    unfold translationDet
    linarith

private theorem ratio_smul (b : ℂ) (D : ℝ) :
    (‖b‖ / D) • (b / (‖b‖ : ℂ)) = b / (D : ℂ) := by
  by_cases hb : b = 0
  · simp [hb]
  · rw [Complex.real_smul, Complex.ofReal_div]
    have hn : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb)
    by_cases hD : D = 0
    · simp [hD]
    · have hD' : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
      field_simp

set_option maxHeartbeats 1200000 in
theorem joint_transverse_steps : joint_transverse_steps_type := by
  classical
  intro d hd outer inner f μ r Y h k δ D b c
  dsimp only
  intro hμ hinv hY hμlim hb hc hdet hTrans
  let F := freeFilter inner
  let U := fun n => disk 0 (r n)
  let ρ := fun n => ‖b n‖ / D n
  let Bn := fun n => b n / (‖b n‖ : ℂ)
  let Cn := fun n => c n / (D n : ℂ)
  let : F.NeBot := inner.val.neBot
  have hlength (n : ℕ) : 0 < δ n ∧ δ n ≤ D n := (hY n).2.2.2.2.2
  have hD (n : ℕ) : 0 < D n := (hlength n).1.trans_le (hlength n).2
  have hbn : ∀ᶠ n in F, 0 < ‖b n‖ := hb.2.1
  have hρ : ∀ᶠ n in F, 0 < ρ n := hbn.mono (fun n hn => div_pos hn (hD n))
  have hBn₁ : ∀ᶠ n in F, ‖Bn n‖ ≤ 1 := by
    filter_upwards [hbn] with n hn
    simp [Bn, Complex.norm_real, hn.ne']
  obtain ⟨B, C, hB, hBC, hInd, hBn, hCn, hCases⟩ :=
    RtDeformations.short_direction_limits inner δ D b c hlength hb hc hdet
  have hcases : ∃ short : Bool,
      (if short then ScaleIsLittleO F δ D else ScalesComparable F δ D) ∧
      (short = true → Tendsto ρ F (𝓝 0)) ∧
      (short = false → ∃ m > (0 : ℝ), ∀ᶠ n in F, m ≤ ρ n) := by
    rcases hCases with hs | hc'
    · refine ⟨true, hs, fun _ => ?_, by simp⟩
      exact (Asymptotics.isLittleO_iff_tendsto (fun n hn => ((hD n).ne' hn).elim)).mp
        (hb.1.2.trans_isLittleO hs.2)
    · refine ⟨false, hc', by simp, fun _ => ?_⟩
      obtain ⟨M, hM, hbound⟩ := (hc'.2.2.trans hb.2.2).exists_pos
      refine ⟨1 / M, by positivity, ?_⟩
      filter_upwards [hbound.bound] with n hn
      have he : D n ≤ M * ‖b n‖ := by simpa [Real.norm_of_nonneg (hD n).le] using hn
      dsimp [ρ]
      rw [div_le_div_iff₀ hM (hD n), one_mul, mul_comm]
      exact he
  obtain ⟨short, hcase, hshort, hLower⟩ := hcases
  obtain ⟨M, hM, hMb⟩ := hb.1.2.exists_pos
  obtain ⟨N, hN, hNc⟩ := hc.1.2.exists_pos
  have hρM : ∀ᶠ n in F, ρ n ≤ M := by
    filter_upwards [hMb.bound] with n hn
    apply (div_le_iff₀ (hD n)).2
    have he : ‖b n‖ ≤ M * δ n := by
      simpa [Real.norm_of_nonneg (hlength n).1.le] using hn
    exact he.trans (mul_le_mul_of_nonneg_left (hlength n).2 hM.le)
  have hBound : ∀ᶠ n in F, ‖ρ n • Bn n‖ + ‖Cn n‖ ≤ M + N := by
    filter_upwards [hρ, hρM, hBn₁, hNc.bound] with n hp hm hb₁ hn
    have h₁ : ‖ρ n • Bn n‖ ≤ M := by
      rw [norm_smul, Real.norm_of_nonneg hp.le]
      exact (mul_le_of_le_one_right hp.le hb₁).trans hm
    have h₂ : ‖Cn n‖ ≤ N := by
      dsimp [Cn]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hD n).le, div_le_iff₀ (hD n)]
      simpa [Real.norm_of_nonneg (hD n).le] using hn
    linarith
  obtain ⟨p, q, hp₀, hp₁, hq₀, hq₁⟩ := RtDeformations.critical_markings hd f
  have hFixed (l : ℕ) (hl : 1 ≤ l) :
      ∃ T : StepCharts d, FixedStepLimits F f μ p q r Y h k ρ Bn Cn B C short l T := by
    apply fixed_steps f μ p q r Y h k ρ Bn Cn B C short l hp₀ hp₁ hq₀ hq₁ hμ hinv
      (fun n => ⟨(hY n).1, (hY n).2.1, (hY n).2.2.1⟩) hμlim hBC hl hρ hBn hCn hBn₁
      hLower (M + N) hBound
    intro K hK
    filter_upwards [hTrans K hK] with n hn z hz
    simpa only [ρ, Bn, Cn, ratio_smul] using (hn z hz).2.2.2
  choose t ht using hFixed
  let T := fun l => if hl : 1 ≤ l then t l hl else t 1 le_rfl
  have hT (l : ℕ) (hl : 1 ≤ l) : FixedStepLimits F f μ p q r Y h k ρ Bn Cn B C short l (T l) := by
    simpa only [T, dite_eq_left hl] using ht l hl
  refine ⟨p, q, B, C, short, T, hp₀, hp₁, hq₀, hq₁, hB, hBC, hInd, hBn, hCn, hcase, hT,
    transverse_direction hBC short, ?_, ?_⟩
  · apply Metric.tendsto_nhds.2
    intro ε hε
    apply Filter.eventually_curry_iff.2
    cases short
    · obtain ⟨N₀, hN₀⟩ := exists_nat_gt (M / ε)
      have hlarge : ∀ᶠ l in freeFilter outer, N₀ ≤ l ∧ 1 ≤ l :=
        outer.property ((eventually_ge_atTop N₀).and (eventually_ge_atTop 1))
      filter_upwards [hlarge] with l hl
      have hl₁ : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
      have hl₂ : M / ε < (l : ℝ) := hN₀.trans_le (by exact_mod_cast hl.1)
      have he := (div_lt_iff₀ hε).mp hl₂
      filter_upwards [hρ, hρM] with n hp hm
      change dist (ρ n / (l : ℝ)) 0 < ε
      rw [dist_zero_right, Real.norm_of_nonneg (div_nonneg hp.le hl₁.le), div_lt_iff₀ hl₁, mul_comm]
      exact hm.trans_lt he
    · exact Eventually.of_forall fun _ => (Metric.tendsto_nhds.1 (hshort rfl)) ε hε
  · intro R hR ε hε
    apply Filter.eventually_curry_iff.2
    have hlarge : ∀ᶠ l in freeFilter outer, 1 ≤ l := outer.property (eventually_ge_atTop 1)
    filter_upwards [hlarge] with l hl
    have hfix := hT l hl
    unfold FixedStepLimits at hfix
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfin, hstep⟩ := hfix
    filter_upwards [hfin R hR, hstep R hR ε hε] with n hf hs
    exact ⟨hs.1, fun z hz => ⟨(hf z hz).1, (hf z hz).2.1, (hs.2 z hz).1, (hs.2 z hz).2⟩⟩

end YeChenII.RtJointSteps
