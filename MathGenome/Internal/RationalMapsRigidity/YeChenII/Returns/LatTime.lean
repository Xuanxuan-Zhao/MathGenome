import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.LatTime
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtOrder
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtChooseBasis
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCoincidence
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtOrder
open Filter Set MeasureTheory Metric
open scoped Topology

namespace YeChenII.LatTime

open DiskSpec (S disk UnitPhase sphericalArea planeArea sphereInfty PlaneSphereUnivalentOn)
open CoefficientSpec FieldsSpec LimitSpec RatdefsSpec
open RtTranslationsSpec (RecordedTranslation translationDet TranslationDirectionsIndependent)
open GermSpec (Holomorphic)

open private componentwiseNonconstant_of_injOn from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private rat_componentwiseNonconstant from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram

private theorem phase_ae (s : ℂ) (μ : SphereCoefficient univ) :
    ((s • μ : SphereCoefficient univ) : S → ℂ) =ᵐ[sphericalArea] fun x => s * μ x := by
  change ((s • μ : SphereCoefficient univ) : S → ℂ) =ᵐ[sphericalArea] s • (μ : S → ℂ)
  exact ae_mono (by rw [Measure.restrict_univ]) (AEEqFun.coeFn_smul s μ)

private theorem phase_normalized {d : ℕ} {hd : 2 ≤ d} {f : Rat d}
    {μ : SphereCoefficient univ} (hμ : NormalizedJuliaField hd f μ)
    {s : ℂ} (hs : ‖s‖ = 1) : NormalizedJuliaField hd f (s • μ) := by
  have hphase := phase_ae s μ
  have hmap : QuasiMeasurePreserving f.val sphericalArea sphericalArea := by
    have hp := Null.pullback_area (M := .sphere) (N := .sphere)
      (rat_holomorphic f) (rat_componentwiseNonconstant f) sphereInfty
    rw [piecewise_univ, Measure.restrict_univ] at hp
    exact hp
  have hInv := hμ.1.2.1
  change sphereBeltramiPull f.val μ =ᵐ[sphericalArea.restrict univ] (μ : S → ℂ) at hInv
  have hInv' : sphereBeltramiPull f.val μ =ᵐ[sphericalArea] (μ : S → ℂ) :=
    ae_mono (by rw [Measure.restrict_univ]) hInv
  refine ⟨⟨⟨1, ?_⟩, ?_, ?_⟩, ?_⟩
  · have hnorm := hμ.2
    change ∀ᵐ x ∂sphericalArea.restrict univ, ‖μ x‖ = 0 ∨ ‖μ x‖ = 1 at hnorm
    have hn' := ae_mono (show sphericalArea ≤ sphericalArea.restrict univ by rw [Measure.restrict_univ]) hnorm
    filter_upwards [hphase, hn'] with x hx hn
    rw [hx, norm_mul, hs, one_mul]
    rcases hn with hn | hn <;> simp [hn]
  · change sphereBeltramiPull f.val (s • μ : SphereCoefficient univ) =ᵐ[sphericalArea.restrict univ]
      ((s • μ : SphereCoefficient univ) : S → ℂ)
    apply ae_restrict_of_ae
    filter_upwards [hphase, hmap.tendsto_ae.eventually hphase, hInv'] with x hx hfx hi
    change (s • μ : SphereCoefficient univ) (f.val x) = s * μ (f.val x) at hfx
    change μ (f.val x) * sphereBeltramiFactor f.val x = μ x at hi
    simp only [sphereBeltramiPull, CoefficientSpec.sphereBeltramiPull, hfx, hx, mul_assoc, hi]
  · filter_upwards [ae_restrict_of_ae hphase, hμ.1.2.2] with x hx hz
    simp [hx, hz]
  · change ∀ᵐ x ∂sphericalArea.restrict univ,
      ‖(s • μ : SphereCoefficient univ) x‖ = 0 ∨ ‖(s • μ : SphereCoefficient univ) x‖ = 1
    filter_upwards [ae_restrict_of_ae hphase, hμ.2] with x hx hn
    rwa [hx, norm_mul, hs, one_mul]

private theorem phase_pull_limit {l : Filter ℕ} {ρ : ℕ → ℝ} {Z : ℕ → ℂ → S}
    {μ : SphereCoefficient univ} (s : ℂ)
    (hZ : ∀ᶠ n in l, PlaneSphereUnivalentOn (disk 0 (ρ n)) (Z n))
    (hlim : CoefficientTendstoLocallyL1 l (fun n => disk 0 (ρ n))
      (fun n => planeSphereBeltramiPull (Z n) (fun x => s * μ x)) univ (fun _ => 1)) :
    CoefficientTendstoLocallyL1 l (fun n => disk 0 (ρ n))
      (fun n => planeSphereBeltramiPull (Z n) (s • μ : SphereCoefficient univ)) univ
      (fun _ => 1) := by
  classical
  refine ⟨hlim.1, ?_⟩
  intro K hK hKu
  have heq : ∀ᶠ n in l,
      planeSphereBeltramiPull (Z n) (s • μ : SphereCoefficient univ) =ᵐ[planeArea.restrict K]
      planeSphereBeltramiPull (Z n) (fun x => s * μ x) := by
    filter_upwards [hZ, hlim.1 K hK hKu] with n hz hk
    let W := disk (0 : ℂ) (ρ n)
    have hopen : IsOpen W := Metric.isOpen_ball
    have hnc := componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere) hopen hz.2
    have hm := (Null.pullback_area (M := .plane) (N := .sphere) hz.1 hnc sphereInfty).tendsto_ae.eventually (phase_ae s μ)
    apply ae_mono (Measure.restrict_mono hk le_rfl)
    filter_upwards [hm, ae_restrict_mem hopen.measurableSet] with z hzm hzw
    change (s • μ : SphereCoefficient univ) (W.piecewise (Z n) (fun _ => sphereInfty) z) =
      s * μ (W.piecewise (Z n) (fun _ => sphereInfty) z) at hzm
    rw [piecewise_eq_of_mem _ _ _ hzw] at hzm
    simp only [planeSphereBeltramiPull, CoefficientSpec.planeSphereBeltramiPull, hzm]
  obtain ⟨hc, hi, ht⟩ := hlim.2 K hK hKu
  refine ⟨hc, ?_, ?_⟩
  · filter_upwards [heq, hi] with n hn hin
    exact hin.congr hn.symm
  · apply (tendsto_congr' _).2 ht
    filter_upwards [heq] with n hn
    exact integral_congr_ae (hn.fun_comp (fun x => ‖x - (1 : ℂ)‖))

private theorem independent_of_det {A B : ℂ} (h : translationDet A B ≠ 0) :
    TranslationDirectionsIndependent A B := by
  change LinearIndependent ℝ ![A, B]
  rw [linearIndependent_fin2]
  change B ≠ 0 ∧ ∀ a : ℝ, a • B ≠ A
  constructor
  · rintro rfl
    exact h (by simp [translationDet, RtTranslationsSpec.translationDet])
  · intro a ha
    subst A
    exact h (by simp [translationDet, RtTranslationsSpec.translationDet, Complex.real_smul, Complex.mul_re, Complex.mul_im]; ring)

private theorem det_sub_zsmul (b c : ℂ) (q : ℤ) :
    translationDet b (c - q • b) = translationDet b c := by
  simp [translationDet, RtTranslationsSpec.translationDet, Complex.sub_re, Complex.sub_im, zsmul_eq_mul, Complex.mul_re, Complex.mul_im]
  ring

private theorem norm_zsmul_complex (a : ℤ) (b : ℂ) : ‖a • b‖ = |(a : ℝ)| * ‖b‖ := by
  rw [zsmul_eq_mul, norm_mul, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]

private theorem compare_scales {l : Filter ℕ} {u v : ℕ → ℝ} {a b : ℝ} (ha : 0 < a)
    (h : ∀ᶠ n in l, 0 < v n ∧ a * v n ≤ u n ∧ u n ≤ b * v n) :
    ScalesComparable l u v := by
  have hu : ∀ᶠ n in l, 0 < u n := h.mono fun n hn => (mul_pos ha hn.1).trans_le hn.2.1
  refine ⟨⟨h.mono fun _ hn => hn.1, Asymptotics.isBigO_iff.mpr ⟨b, ?_⟩⟩,
    ⟨hu, Asymptotics.isBigO_iff.mpr ⟨a⁻¹, ?_⟩⟩⟩
  · filter_upwards [h, hu] with n hn hp
    simpa [Real.norm_of_nonneg hn.1.le, Real.norm_of_nonneg hp.le] using hn.2.2
  · filter_upwards [h, hu] with n hn hp
    rw [Real.norm_of_nonneg hn.1.le, Real.norm_of_nonneg hp.le, inv_mul_eq_div, le_div_iff₀ ha]
    simpa [mul_comm] using hn.2.1

private theorem recorded_step_in_rescaled_chart {d : ℕ} (f : Rat d) {R D : ℝ}
    {Y : ℂ → S} {z₀ b : ℂ} {j : ℤ} (hY : PlaneSphereUnivalentOn (disk 0 R) Y)
    (hD : 0 < D) (hj : 0 ≤ j) (hb : RecordedTranslation f.val R Y j b) {z : ℂ}
    (hz : z₀ + (D : ℂ) * z ∈ disk 0 R) (hz' : z₀ + (D : ℂ) * z + b ∈ disk 0 R) :
    ratIterate f j.toNat (Y (z₀ + (D : ℂ) * z)) = Y (z₀ + (D : ℂ) * (z + b / (D : ℂ))) := by
  have he : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj
  have hb' : RecordedTranslation f.val R Y (j.toNat : ℤ) b := by rwa [he]
  have h := recordedTranslation_full f R Y hY.1 j.toNat b hb' _ hz hz'
  rw [mul_add, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hD.ne'), ← add_assoc]
  exact h

end YeChenII.LatTime

namespace YeChenII

open DiskSpec (S disk UnitPhase PlaneSphereUnivalentOn)
open DegreeDefsSpec (criticalSet)
open CoefficientSpec (planeSphereBeltramiPull CoefficientTendstoLocallyL1 SphereCoefficient)
open LimitSpec
open RatdefsSpec (ratIterate)
open RtTranslationsSpec (RecordedTranslation translationDet TranslationDirectionsIndependent)
open LatTime

open private record_sub_multiple from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtBasis
open private det_abs_le from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtChooseBasis

theorem shortTranslationTimes_conditional
    (order : RtOrderSpec.shortReturnTimeQuotient_type) : LatTimeSpec.shortTranslationTimes_type := by
  classical
  intro d hd f μ U r X p u A B ν hlim hind
  let l := freeFilter U
  have hl : l ≤ atTop := U.property
  let : l.NeBot := inferInstanceAs (NeBot U.val.toFilter)
  obtain ⟨R, Y, A', B', h₀, t₀, b₀, c₀, h, t, b, c, z₀, ρ, M, q, hν, hR, hρ,
    hA, hB, hM, hq, _, hdata, hord, hdecomp, hfield, hsteps⟩ :=
    chooseShortReturnBasis hl hlim hind
  let δ (n : ℕ) := ‖b₀ n‖
  let D (n : ℕ) := ‖c₀ n‖
  let Z (n : ℕ) (z : ℂ) := Y n (z₀ n + (D n : ℂ) * z)
  let W (n : ℕ) := disk (0 : ℂ) (ρ n)
  let Q (n : ℕ) := t n / h n
  let k (n : ℕ) := t n - Q n * h n
  let c' (n : ℕ) := c n - Q n • b n
  have hphase : ‖(star ν : ℂ)‖ = 1 := by simpa using hν
  let M' := max M (max (‖A‖ + 1) (‖B‖ + 1))
  have hcharts : ∀ᶠ n in l, 0 < ρ n ∧ PlaneSphereUnivalentOn (W n) (Z n) ∧
      MapsTo (Z n) (W n) (criticalSet univ f.val)ᶜ := by
    filter_upwards [hdata] with n hn
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrest⟩ := hn
    exact hrest
  have hperiods : ∀ᶠ n in l, PlaneSphereUnivalentOn (disk 0 (R n)) (Y n) ∧
      0 < p n ∧ 0 < u n ∧ ‖A' n‖ ≤ M' ∧ ‖B' n‖ ≤ M' ∧
      translationDet (A' n) (B' n) ≠ 0 ∧
      RecordedTranslation f.val (R n) (Y n) (p n : ℤ) (A' n) ∧
      RecordedTranslation f.val (R n) (Y n) (u n : ℤ) (B' n) := by
    filter_upwards [hdata, Metric.tendsto_nhds.mp hA 1 zero_lt_one,
      Metric.tendsto_nhds.mp hB 1 zero_lt_one, Eventually.of_forall hlim.2.1]
      with n hn ha hb hinput
    rw [dist_eq_norm] at ha hb
    have bound (a x : ℂ) (hx : ‖x - a‖ < 1) : ‖x‖ ≤ ‖a‖ + 1 := by
      simpa [add_comm] using (norm_add_le (x - a) a).trans (add_le_add hx.le (le_refl ‖a‖))
    exact ⟨hn.2.1, hinput.2.2.1, hinput.2.2.2,
      (bound A _ ha).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (bound B _ hb).trans ((le_max_right _ _).trans (le_max_right _ _)),
      hn.2.2.2.2.1, hn.2.2.2.2.2.1, hn.2.2.2.2.2.2.1⟩
  have hquot : ScaleIsBigO l (fun n => (Q n : ℝ) * ‖b n‖) D := by
    apply order f (star ν • μ) (hd := hd) U R ρ δ D Y p u A' B' z₀ b c h t M' q
      (phase_normalized hlim.1 hphase) hR hρ ?_ hord hdecomp
      (phase_pull_limit (star ν) (hcharts.mono fun _ hn => hn.2.1) hfield) ?_
    · filter_upwards [hperiods, hdata, hcharts] with n hp hn hz
      obtain ⟨_, _, _, _, _, _, _, _, hdpos, hδD, hDM, hs, hh, ht, _, hrb, _, hb₁, hb₂,
        _, hc, hdet, _, hz₀, _⟩ := hn
      have hbD : ‖b n‖ ≤ D n := by
        rcases hs with hs | hs
        · exact (congrArg norm hs.2.2.1).le.trans hδD
        · exact (congrArg norm hs.2.2.1).le
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2, hh, ht, hrb, hdpos, hδD, hDM.trans (le_max_left _ _), hb₁, hb₂,
        hbD, hc, hdet, hz₀, hz.2.1, hz.2.2⟩
    · intro K hK
      exact (hsteps K hK).mono fun n hn z hz => (hn z hz).2.2.2
  obtain ⟨L₀, hL₀⟩ := Asymptotics.isBigO_iff.mp hquot.2
  let L := max L₀ 0
  have hL : 0 ≤ L := le_max_right _ _
  have hsize : ∀ᶠ n in l, |(Q n : ℝ)| * ‖b n‖ ≤ L * D n := by
    filter_upwards [hL₀, hquot.1] with n hn hD
    rw [norm_mul, Real.norm_eq_abs (Q n : ℝ), Real.norm_of_nonneg (norm_nonneg (b n)),
      Real.norm_of_nonneg hD.le] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hD.le)
  have hcut (C : ℝ) : ∀ᶠ n in l, C ≤ Real.sqrt (R n) :=
    (Real.tendsto_sqrt_atTop.comp hR).eventually_ge_atTop C
  -- Subtract the quotient multiple within the recorded translation cutoff.
  have hred : ∀ᶠ n in l,
      PlaneSphereUnivalentOn (disk 0 (R n)) (Y n) ∧
      0 < k n ∧ k n < h n ∧ 0 < δ n ∧ δ n ≤ D n ∧ D n ≤ M ∧
      δ n ≤ ‖b n‖ ∧ ‖b n‖ ≤ q * δ n ∧ ‖b n‖ ≤ D n ∧ ‖c' n‖ ≤ (1 + L) * D n ∧
      Real.sqrt 3 / 2 * (δ n * D n) ≤ |translationDet (b n) (c' n)| ∧
      |translationDet (b n) (c' n)| ≤ δ n * D n ∧
      RecordedTranslation f.val (R n) (Y n) (h n) (b n) ∧
      RecordedTranslation f.val (R n) (Y n) (k n) (c' n) ∧ ‖z₀ n‖ ≤ 1 := by
    filter_upwards [hdata, hsize, hR.eventually_gt_atTop 16, hcut ((1 + L) * M)]
      with n hn hs h16 hcutn
    obtain ⟨_, hy, _, _, _, _, _, _, hδ, hδD, hDM, hswap, hh, _, _, hrb, hrc, hδb, hbδ,
      _, hcD, hdl, hdu, hz₀, _⟩ := hn
    have hD : 0 < D n := hδ.trans_le hδD
    have hlen : ‖c n‖ + |(Q n : ℝ)| * ‖b n‖ ≤ (1 + L) * D n := by linarith
    have hrc' : RecordedTranslation f.val (R n) (Y n) (k n) (c' n) :=
      record_sub_multiple f h16 hy hrc hrb (Q n)
        (hlen.trans ((mul_le_mul_of_nonneg_left hDM (by linarith)).trans hcutn))
    have hkn : k n = t n % h n := by
      dsimp [k, Q]
      have e := Int.emod_add_ediv_mul (t n) (h n)
      omega
    have hnonnull : translationDet (b n) (c' n) ≠ 0 := by
      change translationDet (b n) (c n - Q n • b n) ≠ 0
      rw [det_sub_zsmul, ← abs_ne_zero]
      exact ne_of_gt ((by positivity : 0 < Real.sqrt 3 / 2 * δ n * D n).trans_le hdl)
    have hk : 0 < k n := by
      have hk0 := Int.emod_nonneg (t n) hh.ne'
      rw [← hkn] at hk0
      refine lt_of_le_of_ne hk0 ?_
      intro hk
      have hz := recordedTranslation_zero f.val (R n) (Y n) (by linarith)
      have he := recordedTranslation_timeDeterminesVector f (R n) (Y n) h16 hy 0 (c' n) 0
        (hk.symm ▸ hrc') hz
      exact hnonnull (by simp [he, translationDet, RtTranslationsSpec.translationDet])
    have hbD : ‖b n‖ ≤ D n := by
      rcases hswap with hsame | hswap
      · exact (congrArg norm hsame.2.2.1).le.trans hδD
      · exact (congrArg norm hswap.2.2.1).le
    have hc'D : ‖c' n‖ ≤ (1 + L) * D n := by
      change ‖c n - Q n • b n‖ ≤ _
      calc
        _ ≤ ‖c n‖ + ‖Q n • b n‖ := norm_sub_le _ _
        _ ≤ _ := by simpa only [norm_zsmul_complex] using hlen
    have hdet : translationDet (b n) (c' n) = translationDet (b n) (c n) := det_sub_zsmul ..
    exact ⟨hy, hk, hkn ▸ Int.emod_lt_of_pos _ hh, hδ, hδD, hDM, hδb, hbδ, hbD, hc'D,
      by rw [hdet]; simpa [mul_assoc] using hdl, hdet.symm ▸ hdu, hrb, hrc', hz₀⟩
  -- A bounded first time would make the zero-time vector recordable.
  have hhlim : Tendsto (fun n => (h n).toNat) l atTop := by
    apply Filter.tendsto_atTop.mpr
    intro N
    filter_upwards [hred, hR.eventually_gt_atTop 16, hcut (((N : ℝ) + (N : ℝ) * (1 + L)) * M)]
      with n hn h16 hcutn
    obtain ⟨hy, hk, hkh, hδ, hδD, hDM, _, _, hbD, hcD, hdet, _, hrb, hrc, _⟩ := hn
    by_contra! hsmall
    have hh : 0 < h n := hk.trans hkh
    have hhN : (h n : ℝ) ≤ (N : ℝ) := by
      have he := Int.toNat_of_nonneg hh.le
      exact_mod_cast (show h n ≤ (N : ℤ) by omega)
    have hkN : (k n : ℝ) ≤ (N : ℝ) := (by exact_mod_cast hkh.le : (k n : ℝ) ≤ h n).trans hhN
    have hD : 0 < D n := hδ.trans_le hδD
    have hlb : |((-(k n) : ℤ) : ℝ)| * ‖b n‖ ≤ (N : ℝ) * M := by
      rw [Int.cast_neg, abs_neg, abs_of_nonneg (by exact_mod_cast hk.le : 0 ≤ (k n : ℝ))]
      exact mul_le_mul hkN (hbD.trans hDM) (norm_nonneg _) (Nat.cast_nonneg _)
    have hlc : |(h n : ℝ)| * ‖c' n‖ ≤ (N : ℝ) * ((1 + L) * M) := by
      rw [abs_of_nonneg (by exact_mod_cast hh.le : 0 ≤ (h n : ℝ))]
      exact mul_le_mul hhN (hcD.trans (mul_le_mul_of_nonneg_left hDM (by linarith)))
        (norm_nonneg _) (Nat.cast_nonneg _)
    have hcutB : (N : ℝ) * M ≤ Real.sqrt (R n) := by
      apply le_trans _ hcutn
      nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (show 0 ≤ 1 + L by linarith)) hM.le]
    have hz := recordedTranslation_zero f.val (R n) (Y n) (by linarith)
    have hbmult := record_sub_multiple f h16 hy hz hrb (-(k n)) (by simpa using hlb.trans hcutB)
    have hr := record_sub_multiple f h16 hy hbmult hrc (h n) (by
      rw [neg_zsmul, zero_sub, neg_neg, norm_zsmul_complex]
      rw [Int.cast_neg, abs_neg] at hlb
      exact (add_le_add hlb hlc).trans (by convert hcutn using 1; ring))
    have hr₀ : RecordedTranslation f.val (R n) (Y n) 0 (k n • b n - h n • c' n) := by
      convert hr using 1
      · ring
      · simp
    have hw := recordedTranslation_timeDeterminesVector f (R n) (Y n) h16 hy 0 _ 0 hr₀ hz
    have he : translationDet (b n) (k n • b n - h n • c' n) =
        -(h n : ℝ) * translationDet (b n) (c' n) := by
      simp [translationDet, RtTranslationsSpec.translationDet, Complex.sub_re, Complex.sub_im, zsmul_eq_mul,
        Complex.mul_re, Complex.mul_im]
      ring
    have hhreal : (h n : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
    have hnz : translationDet (b n) (c' n) ≠ 0 := by
      rw [← abs_ne_zero]
      exact ne_of_gt ((by positivity : 0 < Real.sqrt 3 / 2 * (δ n * D n)).trans_le hdet)
    have he' : -(h n : ℝ) * translationDet (b n) (c' n) = 0 := by
      rw [← he, hw]
      simp [translationDet, RtTranslationsSpec.translationDet]
    exact (mul_ne_zero (neg_ne_zero.mpr hhreal) hnz) he'
  have hidentities (K : Set ℂ) (hK : IsCompact K) :
      ∀ᶠ n in l, ∀ z ∈ K,
        z ∈ W n ∧ z + b n / (D n : ℂ) ∈ W n ∧ z + c' n / (D n : ℂ) ∈ W n ∧
        ratIterate f (h n).toNat (Z n z) = Z n (z + b n / (D n : ℂ)) ∧
        ratIterate f (k n).toNat (Z n z) = Z n (z + c' n / (D n : ℂ)) := by
    obtain ⟨T, hT⟩ := hK.isBounded.subset_ball (0 : ℂ)
    let Bnd := max T 0 + (1 + L)
    filter_upwards [hred, hR.eventually_gt_atTop (1 + M * Bnd), hρ.eventually_gt_atTop Bnd]
      with n hn hRn hρn z hz
    obtain ⟨hy, hk, hkh, hδ, hδD, hDM, _, _, hbD, hcD, _, _, hrb, hrc, hz₀⟩ := hn
    have hD := hδ.trans_le hδD
    have hzn := mem_ball_zero_iff.mp (hT hz)
    have shift (v : ℂ) (hv : ‖v‖ ≤ (1 + L) * D n) : ‖z + v / (D n : ℂ)‖ ≤ Bnd := by
      have hv' : ‖v / (D n : ℂ)‖ ≤ 1 + L := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hD.le, div_le_iff₀ hD]
        exact hv
      exact (norm_add_le _ _).trans (add_le_add (hzn.le.trans (le_max_left _ _)) hv')
    have affine_mem (x : ℂ) (hx : ‖x‖ ≤ Bnd) : z₀ n + (D n : ℂ) * x ∈ disk 0 (R n) := by
      apply mem_ball_zero_iff.mpr
      calc
        _ ≤ ‖z₀ n‖ + ‖(D n : ℂ) * x‖ := norm_add_le _ _
        _ ≤ 1 + M * Bnd := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hD.le]
          exact add_le_add hz₀ (mul_le_mul hDM hx (norm_nonneg _) hM.le)
        _ < R n := hRn
    have hzb : ‖z‖ ≤ Bnd := by dsimp [Bnd]; linarith [le_max_left T 0]
    have hb' := shift (b n) (hbD.trans (by nlinarith only [mul_nonneg hL hD.le]))
    have hc' := shift (c' n) hcD
    have step {j : ℤ} {v : ℂ} (hj : 0 ≤ j)
        (hr : RecordedTranslation f.val (R n) (Y n) j v)
        (hv : ‖z + v / (D n : ℂ)‖ ≤ Bnd) :
        ratIterate f j.toNat (Z n z) = Z n (z + v / (D n : ℂ)) := by
      apply recorded_step_in_rescaled_chart f hy hD hj hr (affine_mem z hzb)
      have he := affine_mem _ hv
      rw [mul_add, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hD.ne'), ← add_assoc] at he
      exact he
    exact ⟨mem_ball_zero_iff.mpr (hzb.trans_lt hρn), mem_ball_zero_iff.mpr (hb'.trans_lt hρn),
      mem_ball_zero_iff.mpr (hc'.trans_lt hρn), step (hk.trans hkh).le hrb hb', step hk.le hrc hc'⟩
  have hcoinc :=
    recordedTranslation_of_coincidence f hd l R Y p u A' B' M' hR (by
      filter_upwards [hperiods] with n ⟨hy, hp, hu, hA, hB, hdet, ha, hb⟩
      exact ⟨hy, hp, hu, hA, hB, independent_of_det hdet,
        recordedTranslation_full f _ _ hy.1 _ _ ha, recordedTranslation_full f _ _ hy.1 _ _ hb⟩)
  have hrelations (K : ℝ) : ∀ᶠ n in l, ∀ (j : ℕ) (w : ℂ),
      0 < j → j < (h n).toNat → ‖w‖ ≤ K * D n → 0 ∈ W n → w / (D n : ℂ) ∈ W n →
      ratIterate f j (Z n 0) = Z n (w / (D n : ℂ)) →
      ∃ a m : ℤ, w = a • b n + m • c' n ∧ (j : ℤ) = a * ((h n).toNat : ℤ) + m * ((k n).toNat : ℤ) := by
    let Bnd := 1 + (1 + |K|) * M
    have hBnd : 0 ≤ Bnd := by dsimp [Bnd]; positivity
    have hM' : M ≤ Bnd := by dsimp [Bnd]; nlinarith only [mul_nonneg (abs_nonneg K) hM.le]
    have h1 : 1 ≤ Bnd := le_add_of_nonneg_right (by positivity)
    filter_upwards [hred, hcoinc Bnd, hdecomp Bnd hBnd] with n hn hcn hdn
      j w hj hjh hw _ _ he
    obtain ⟨_, hk, hkh, hδ, hδD, hDM, _, _, hbD, _, _, _, hrb, _, hz₀⟩ := hn
    have hD := hδ.trans_le hδD
    have hhcast := Int.toNat_of_nonneg (hk.trans hkh).le
    have hkcast := Int.toNat_of_nonneg hk.le
    have hw' : ‖w‖ ≤ |K| * M :=
      hw.trans (mul_le_mul (le_abs_self K) hDM hD.le (abs_nonneg _))
    have hwB : ‖w‖ ≤ Bnd := by dsimp [Bnd]; linarith
    have hzB : ‖z₀ n + w‖ ≤ Bnd := by
      apply (norm_add_le _ _).trans
      dsimp [Bnd]
      linarith
    change ratIterate f j (Y n (z₀ n + (D n : ℂ) * 0)) =
      Y n (z₀ n + (D n : ℂ) * (w / (D n : ℂ))) at he
    rw [mul_zero, add_zero, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hD.ne')] at he
    have hrec := hcn (h n).toNat j (b n) (z₀ n) (z₀ n + w)
      (hbD.trans (hDM.trans hM')) (hz₀.trans h1) hzB (by rwa [hhcast]) hj hjh he
    rw [add_sub_cancel_left] at hrec
    obtain ⟨a, m, hwa, hja⟩ := hdn (j : ℤ) w hrec hwB
    refine ⟨a + m * Q n, m, ?_, ?_⟩
    · rw [hwa]
      dsimp [c']
      simp only [add_zsmul, smul_sub, mul_smul]
      abel
    · rw [hhcast, hkcast, hja]
      dsimp [k]
      ring
  have hBcomp : ScalesComparable l (fun n => ‖b n‖) δ := by
    apply compare_scales (a := 1) (b := q) zero_lt_one
    filter_upwards [hred] with n hn
    obtain ⟨_, _, _, hδ, _, _, hlo, hhi, _⟩ := hn
    exact ⟨hδ, by simpa using hlo, hhi⟩
  have hCcomp : ScalesComparable l (fun n => ‖c' n‖) D := by
    apply compare_scales (a := Real.sqrt 3 / (2 * q)) (b := 1 + L) (by positivity)
    filter_upwards [hred] with n hn
    obtain ⟨_, _, _, hδ, hδD, _, _, hbδ, _, hcD, hdet, _, _, _, _⟩ := hn
    refine ⟨hδ.trans_le hδD, ?_, hcD⟩
    have he := hdet.trans ((det_abs_le (b n) (c' n)).trans
      (mul_le_mul_of_nonneg_right hbδ (norm_nonneg _)))
    have hqpos : 0 < q := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * q)]
    apply le_of_mul_le_mul_left _ hδ
    calc
      δ n * (Real.sqrt 3 * D n) = 2 * (Real.sqrt 3 / 2 * (δ n * D n)) := by ring
      _ ≤ 2 * (q * δ n * ‖c' n‖) := by linarith
      _ = δ n * (‖c' n‖ * (2 * q)) := by ring
  have hDetcomp : ScalesComparable l (fun n => |translationDet (b n) (c' n)|)
      (fun n => δ n * D n) := by
    apply compare_scales (a := Real.sqrt 3 / 2) (b := 1) (by positivity)
    filter_upwards [hred] with n hn
    obtain ⟨_, _, _, hδ, hδD, _, _, _, _, _, hlo, hhi, _, _, _⟩ := hn
    exact ⟨mul_pos hδ (hδ.trans_le hδD), hlo, by simpa using hhi⟩
  have hDbig : ScaleIsBigO l D (fun _ => (1 : ℝ)) := by
    refine ⟨Eventually.of_forall fun _ => zero_lt_one, Asymptotics.isBigO_iff.mpr ⟨M, ?_⟩⟩
    filter_upwards [hred] with n hn
    obtain ⟨_, _, _, hδ, hδD, hDM, _⟩ := hn
    simpa [Real.norm_of_nonneg (hδ.le.trans hδD)] using hDM
  -- Fill the unused indices from one index in the common large set.
  let P (n : ℕ) := (0 < ρ n ∧ PlaneSphereUnivalentOn (W n) (Z n) ∧
    MapsTo (Z n) (W n) (criticalSet univ f.val)ᶜ) ∧
    (0 < k n ∧ k n < h n ∧ 0 < δ n ∧ δ n ≤ D n)
  have hP : ∀ᶠ n in l, P n := by
    filter_upwards [hcharts, hred] with n hz hn
    exact ⟨hz, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1⟩
  obtain ⟨n₀, hn₀⟩ := hP.exists
  let I (n : ℕ) := if P n then n else n₀
  have hI (n : ℕ) : P (I n) := by
    dsimp [I]
    split <;> assumption
  have hId : I =ᶠ[l] id := hP.mono fun n hn => ite_eq_left hn
  have hIl : Tendsto I l l := (tendsto_congr' hId).2 tendsto_id
  let phase : UnitPhase := ⟨star ν, hphase⟩
  refine ⟨phase, ρ ∘ I, Z ∘ I, (fun n => (h n).toNat) ∘ I, (fun n => (k n).toNat) ∘ I,
    δ ∘ I, D ∘ I, b ∘ I, c' ∘ I, ?_, ?_, hhlim.comp hIl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨⟨hρ, hy, hz⟩, hk, hkh, hδ, hδD⟩ := hI n
    refine ⟨hρ, hy, hz, ?_, ?_, hδ, hδD⟩
    · change 0 < (k (I n)).toNat
      omega
    · change (k (I n)).toNat < (h (I n)).toNat
      omega
  · refine ⟨fun K hK hKu => hIl.eventually (hfield.1 K hK hKu), ?_⟩
    intro K hK hKu
    obtain ⟨hi, he, ht⟩ := hfield.2 K hK hKu
    exact ⟨hi, hIl.eventually he, ht.comp hIl⟩
  · exact ⟨hIl.eventually hDbig.1, hDbig.2.comp_tendsto hIl⟩
  · exact ⟨⟨hIl.eventually hBcomp.1.1, hBcomp.1.2.comp_tendsto hIl⟩,
      ⟨hIl.eventually hBcomp.2.1, hBcomp.2.2.comp_tendsto hIl⟩⟩
  · exact ⟨⟨hIl.eventually hCcomp.1.1, hCcomp.1.2.comp_tendsto hIl⟩,
      ⟨hIl.eventually hCcomp.2.1, hCcomp.2.2.comp_tendsto hIl⟩⟩
  · exact ⟨⟨hIl.eventually hDetcomp.1.1, hDetcomp.1.2.comp_tendsto hIl⟩,
      ⟨hIl.eventually hDetcomp.2.1, hDetcomp.2.2.comp_tendsto hIl⟩⟩
  · exact fun K hK => hIl.eventually (hidentities K hK)
  · exact fun K => hIl.eventually (hrelations K)

end YeChenII

theorem _root_.«YeChenII».«shortTranslationTimes» : _root_.«YeChenII».«LatTimeSpec».«shortTranslationTimes_type» :=
  @_root_.«YeChenII».«shortTranslationTimes_conditional» (@_root_.«YeChenII».«shortReturnTimeQuotient»)
