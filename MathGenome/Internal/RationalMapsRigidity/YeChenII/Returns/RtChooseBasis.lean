import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtChooseBasis
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.LatStraighten
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtBasis
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseGood
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Batteries.Tactic.OpenPrivate

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal Pointwise

noncomputable section

namespace YeChenII.ShortReturnBasis

open DiskSpec RatdefsSpec DegreeDefsSpec CoefficientSpec DynSpec GermSpec
open FieldsSpec RtTranslationsSpec RtBasisSpec

open private componentwiseNonconstant_of_injOn degree_one_of_injOn
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private half_disk_subset shift_half_disk
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtRecord
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem det_ne_of_independent {A B : ℂ} (h : TranslationDirectionsIndependent A B) :
    RtTranslationsSpec.translationDet A B ≠ 0 := by
  intro hz
  change LinearIndependent ℝ ![A, B] at h
  have hlin := Fintype.linearIndependent_iff.mp h
  have hreal : A.re = 0 ∧ B.re = 0 := by
    have hc : ∑ i : Fin 2, (![B.re, -A.re] : Fin 2 → ℝ) i • (![A, B] : Fin 2 → ℂ) i = 0 := by
      rw [Fin.sum_univ_two]
      apply Complex.ext <;>
        simp [Complex.add_re, Complex.add_im] <;>
        unfold RtTranslationsSpec.translationDet at hz <;> nlinarith
    exact ⟨by simpa using hlin _ hc 1, by simpa using hlin _ hc 0⟩
  have hc : ∑ i : Fin 2, (![B.im, -A.im] : Fin 2 → ℝ) i • (![A, B] : Fin 2 → ℂ) i = 0 := by
    rw [Fin.sum_univ_two]
    apply Complex.ext <;> simp [hreal.1, hreal.2, mul_comm B.im A.im]
  have hi : A.im = 0 := by simpa using hlin _ hc 1
  exact h.ne_zero 0 (Complex.ext hreal.1 hi)

private theorem det_abs_le (b c : ℂ) : |RtTranslationsSpec.translationDet b c| ≤ ‖b‖ * ‖c‖ := by
  have he : RtTranslationsSpec.translationDet b c = (star b * c).im := by
    simp [RtTranslationsSpec.translationDet, Complex.mul_im, sub_eq_add_neg]
  rw [he]
  simpa [norm_mul] using Complex.abs_im_le_norm (star b * c)

private theorem avoids_critical_of_recorded {d : ℕ} (f : Rat d) {R : ℝ} {Y : ℂ → S}
    (hR : 16 < R) (hY : PlaneSphereUnivalentOn (disk 0 R) Y)
    {j : ℕ} (hj : 0 < j) {w : ℂ} (hw : RecordedTranslation f.val R Y (j : ℤ) w) :
    MapsTo Y (disk 0 (R / 2)) (criticalSet univ f.val)ᶜ := by
  let U := disk (0 : ℂ) (R / 2)
  have hsub : U ⊆ disk 0 R := half_disk_subset hR
  have hhol : Holomorphic (M := .plane) (N := .sphere) U Y :=
    holomorphic_restrict hY.1 Metric.isOpen_ball hsub
  have hinj : InjOn Y U := hY.2.mono hsub
  have hopen : IsOpen (Y '' U) :=
    Germs.open_image hhol (componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere) Metric.isOpen_ball hinj)
      Metric.isOpen_ball Subset.rfl
  have hit : InjOn (ratIterate f j ∘ Y) U := by
    intro z hz v hv he
    have hzw := shift_half_disk hR hz hw.1
    have hvw := shift_half_disk hR hv hw.1
    have e₁ := recordedTranslation_full f R Y hY.1 j w hw z (hsub hz) hzw
    have e₂ := recordedTranslation_full f R Y hY.1 j w hw v (hsub hv) hvw
    exact add_right_cancel (hY.2 hzw hvw (e₁.symm.trans (he.trans e₂)))
  have hfinj : InjOn f.val (Y '' U) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨v, hv, rfl⟩ he
    apply congrArg Y (hit hz hv ?_)
    change (f.val^[j]) (Y z) = (f.val^[j]) (Y v)
    cases j with
    | zero => omega
    | succ j => simpa only [iterate_succ_apply] using congrArg (f.val^[j]) he
  have hf : Holomorphic (M := .sphere) (N := .sphere) (Y '' U) f.val :=
    holomorphic_restrict (rat_holomorphic f) hopen (subset_univ _)
  intro z hz
  have he := degree_one_of_injOn hf hfinj (mem_image_of_mem Y hz)
  change ¬ (Y z ∈ univ ∧ 1 < localDegree f.val (Y z))
  change localDegree f.val (Y z) = 1 at he
  simp [he]

private theorem tendsto_radius {l : Filter ℕ} {R : ℕ → ℝ}
    (h : LimitSpec.EventuallyContainsCompacts l (fun n => disk 0 (R n)) univ) :
    Tendsto R l atTop := by
  apply Filter.tendsto_atTop.mpr
  intro x
  filter_upwards [h {((max x 0 : ℝ) : ℂ)} isCompact_singleton (subset_univ _)] with n hn
  have hh := hn (mem_singleton (((max x 0 : ℝ) : ℂ)))
  change dist (((max x 0 : ℝ) : ℂ)) 0 < R n at hh
  rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (le_max_right x 0)] at hh
  exact (le_max_left x 0).trans hh.le

private theorem pull_norm_cases {Y : ℂ → S} {U : Set ℂ} {μ : SphereCoefficient univ}
    (ho : IsOpen U) (hY : PlaneSphereUnivalentOn U Y) (hμ : CoefficientSpec.CoefficientNormalized μ) :
    ∀ᵐ z ∂planeArea.restrict U,
      ‖CoefficientSpec.planeSphereBeltramiPull Y μ z‖ = 0 ∨ ‖CoefficientSpec.planeSphereBeltramiPull Y μ z‖ = 1 := by
  classical
  have hhol : Holomorphic (M := .plane) (N := .sphere) U Y := hY.1
  have hnc := componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere) ho hY.2
  have hp := (Null.pullback_area hhol hnc sphereInfty).tendsto_ae.eventually
    (show ∀ᵐ z ∂sphericalArea, ‖μ z‖ = 0 ∨ ‖μ z‖ = 1 from by
      simpa only [CoefficientSpec.CoefficientNormalized, Measure.restrict_univ] using hμ)
  have he := (coefficientPull_norm (M := .plane) (N := .sphere) μ hhol hnc isOpen_univ
    (mapsTo_univ Y U)).1
  rw [coefficientPull_coordinates.2.1] at he
  change ∀ᵐ z ∂planeArea.restrict U, ‖CoefficientSpec.planeSphereBeltramiPull Y μ z‖ = ‖μ (Y z)‖ at he
  change ∀ᵐ z ∂planeArea.restrict U, ‖μ (U.piecewise Y (fun _ => sphereInfty) z)‖ = 0 ∨
    ‖μ (U.piecewise Y (fun _ => sphereInfty) z)‖ = 1 at hp
  filter_upwards [he, hp, ae_restrict_mem ho.measurableSet] with z he hp hz
  rw [piecewise_eq_of_mem U Y _ hz] at hp
  rwa [he]

private theorem pull_zero_of_fatou {d : ℕ} {hd : 2 ≤ d} {f : Rat d}
    {Y : ℂ → S} {U : Set ℂ} {μ : SphereCoefficient univ}
    (ho : IsOpen U) (hY : PlaneSphereUnivalentOn U Y) (hμ : NormalizedJuliaField hd f μ) :
    ∀ᵐ z ∂planeArea.restrict U, Y z ∈ fatouSet f → CoefficientSpec.planeSphereBeltramiPull Y μ z = 0 := by
  classical
  have hf : IsOpen (fatouSet f) := isOpen_sUnion fun _ h => h.1
  have hhol : Holomorphic (M := .plane) (N := .sphere) U Y := hY.1
  have hnc := componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere) ho hY.2
  have hm := (ae_restrict_iff' hf.measurableSet).mp hμ.1.2.2
  have hp := (Null.pullback_area hhol hnc sphereInfty).tendsto_ae.eventually hm
  change ∀ᵐ z ∂planeArea.restrict U, U.piecewise Y (fun _ => sphereInfty) z ∈ fatouSet f →
    μ (U.piecewise Y (fun _ => sphereInfty) z) = 0 at hp
  filter_upwards [hp, ae_restrict_mem ho.measurableSet] with z hp hz hfz
  rw [piecewise_eq_of_mem U Y _ hz] at hp
  simp [CoefficientSpec.planeSphereBeltramiPull, hp hfz]

private theorem small_disk_error {l : Filter ℕ} {R : ℕ → ℝ} {V : ℕ → ℂ → ℂ} {ν : ℂ}
    (hV : CoefficientTendstoLocallyL1 l (fun n => disk 0 (R n)) V univ (fun _ => ν))
    (r : ℝ) :
    (∀ᶠ n in l, IntegrableOn (fun z => ‖V n z - ν‖) (disk 0 r) planeArea) ∧
    Tendsto (fun n => ∫ z in disk 0 r, ‖V n z - ν‖ ∂planeArea) l (𝓝 0) := by
  obtain ⟨hconst, hint, hlim⟩ := hV.2 (Metric.closedBall 0 r) (isCompact_closedBall _ _)
    (subset_univ _)
  have he : ∀ᶠ n in l, IntegrableOn (fun z => ‖V n z - ν‖) (Metric.closedBall 0 r) planeArea :=
    hint.mono fun n hn => (hn.sub hconst).norm
  refine ⟨he.mono fun n hn => hn.mono_set Metric.ball_subset_closedBall, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => integral_nonneg fun _ => norm_nonneg _)
  exact he.mono fun n hn => setIntegral_mono_set hn (ae_of_all _ fun _ => norm_nonneg _)
    (Eventually.of_forall Metric.ball_subset_closedBall)

private theorem unit_disk_area : planeArea.real (disk 0 1) = Real.pi := by
  rw [measureReal_def]
  change (volume (Metric.ball (0 : ℂ) 1)).toReal = _
  rw [Complex.volume_ball]
  simp

private theorem unit_limit_and_julia {l : Filter ℕ} [l.NeBot] {d : ℕ} {hd : 2 ≤ d}
    {f : Rat d} {μ : SphereCoefficient univ} {ν : ℂ} {R : ℕ → ℝ} {Y : ℕ → ℂ → S}
    (hμ : NormalizedJuliaField hd f μ) (hν : ν ≠ 0)
    (hR : Tendsto R l atTop) (hY : ∀ᶠ n in l, PlaneSphereUnivalentOn (disk 0 (R n)) (Y n))
    (hV : CoefficientTendstoLocallyL1 l (fun n => disk 0 (R n))
      (fun n => CoefficientSpec.planeSphereBeltramiPull (Y n) μ) univ (fun _ => ν)) :
    ‖ν‖ = 1 ∧ ∀ᶠ n in l, ((Y n '' disk 0 (R n / 2)) ∩ juliaSet f).Nonempty := by
  obtain ⟨hint, hlim⟩ := small_disk_error hV 1
  have hbase : ∀ᶠ n in l, PlaneSphereUnivalentOn (disk 0 1) (Y n) ∧
      disk (0 : ℂ) 1 ⊆ disk 0 (R n / 2) := by
    filter_upwards [hY, hR.eventually_ge_atTop 2] with n hy hr
    exact ⟨⟨holomorphic_restrict (M := .plane) (N := .sphere) hy.1 Metric.isOpen_ball
        (Metric.ball_subset_ball (by linarith)), hy.2.mono (Metric.ball_subset_ball (by linarith))⟩,
      Metric.ball_subset_ball (by linarith)⟩
  have hfin : planeArea (disk 0 1) ≠ ∞ := (measure_ball_lt_top (μ := volume) (x := (0 : ℂ)) (r := 1)).ne
  have he : ‖ν‖ = 1 := by
    by_contra hne
    let a := min ‖ν‖ |‖ν‖ - 1|
    have ha : 0 < a := lt_min (norm_pos_iff.mpr hν)
      (abs_pos.mpr (sub_ne_zero.mpr hne))
    have hapi := mul_pos ha Real.pi_pos
    have hsmall := hlim.eventually (gt_mem_nhds hapi)
    obtain ⟨n, ⟨hun, _⟩, hi, hs⟩ := (hbase.and (hint.and hsmall)).exists
    have hb : ∀ᵐ z ∂planeArea.restrict (disk 0 1),
        a ≤ ‖CoefficientSpec.planeSphereBeltramiPull (Y n) μ z - ν‖ := by
      filter_upwards [pull_norm_cases Metric.isOpen_ball hun hμ.2] with z hz
      have hz' := abs_norm_sub_norm_le (CoefficientSpec.planeSphereBeltramiPull (Y n) μ z) ν
      rcases hz with hz | hz
      · rw [hz, zero_sub, abs_neg, abs_of_nonneg (norm_nonneg ν)] at hz'
        exact (min_le_left _ _).trans hz'
      · rw [hz, abs_sub_comm] at hz'
        exact (min_le_right _ _).trans hz'
    have hle := integral_mono_ae (integrableOn_const hfin : IntegrableOn (fun _ => a) _ _) hi hb
    rw [setIntegral_const, smul_eq_mul, unit_disk_area, mul_comm Real.pi] at hle
    exact (not_lt_of_ge hle) hs
  refine ⟨he, ?_⟩
  filter_upwards [hbase, hint, hlim.eventually (gt_mem_nhds Real.pi_pos)] with n hn hi hs
  by_contra hJ
  have hFat : ∀ z ∈ disk 0 1, Y n z ∈ fatouSet f := by
    intro z hz
    by_contra hF
    exact hJ ⟨Y n z, mem_image_of_mem _ (hn.2 hz), hF⟩
  have hb : ∀ᵐ z ∂planeArea.restrict (disk 0 1),
      (1 : ℝ) ≤ ‖CoefficientSpec.planeSphereBeltramiPull (Y n) μ z - ν‖ := by
    filter_upwards [pull_zero_of_fatou Metric.isOpen_ball hn.1 hμ,
      ae_restrict_mem (Metric.isOpen_ball : IsOpen (disk 0 1)).measurableSet] with z hz hz'
    simp [hz (hFat z hz'), he]
  have hle := integral_mono_ae (integrableOn_const hfin : IntegrableOn (fun _ => (1 : ℝ)) _ _)
    hi hb
  rw [setIntegral_const, smul_eq_mul, unit_disk_area, mul_one] at hle
  exact (not_lt_of_ge hle) hs

open private excessiveCenters average_le from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseGood

/-- The all-radii error estimate of the good-center argument works along any
filter finer than the ordinary sequential filter. -/
private theorem choose_centers {l : Filter ℕ} (hl : l ≤ atTop) {R : ℕ → ℝ}
    {V : ℕ → ℂ → ℂ} {ν : ℂ}
    (hV : CoefficientTendstoLocallyL1 l (fun n => disk 0 (R n)) V univ (fun _ => ν)) :
    ∃ (z₀ : ℕ → ℂ) (ε : ℕ → ℝ), Tendsto ε l (𝓝 0) ∧
      ∀ᶠ n in l, ‖z₀ n‖ ≤ 1 ∧ 0 < ε n ∧
        ∀ r > 0, disk (z₀ n) r ⊆ disk 0 2 →
          (∫ z in disk (z₀ n) r, ‖V n z - ν‖ ∂planeArea) ≤ ε n * Real.pi * r ^ 2 := by
  classical
  obtain ⟨hint, hlim⟩ := small_disk_error hV 2
  let E (n : ℕ) := ∫ z in disk 0 2, ‖V n z - ν‖ ∂planeArea
  let ε (n : ℕ) := Real.sqrt (E n) + 1 / ((n : ℝ) + 1)
  have hE (n : ℕ) : 0 ≤ E n := integral_nonneg fun _ => norm_nonneg _
  have hε (n : ℕ) : 0 < ε n := by
    dsimp [ε]
    positivity
  have hs : Tendsto (fun n => Real.sqrt (E n)) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hlim
  have hεlim : Tendsto ε l (𝓝 0) := by
    simpa [ε] using hs.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl)
  let g (n : ℕ) := (disk 0 2).indicator (fun z => ‖V n z - ν‖)
  have hbound : ∀ᶠ n in l,
      planeArea (excessiveCenters (g n) (ε n)) ≤ 25 * ENNReal.ofReal (Real.sqrt (E n)) := by
    filter_upwards [hint] with n hi
    have hg : Integrable (g n) planeArea := hi.integrable_indicator Metric.isOpen_ball.measurableSet
    have he := Density.centered_maximal_weak11 hg
      (ae_of_all _ fun z => indicator_nonneg (fun _ _ => norm_nonneg _) z) (ε n) (hε n)
    change planeArea (excessiveCenters (g n) (ε n)) ≤ _ at he
    rw [show (∫ z, g n z ∂planeArea) = E n from
      integral_indicator Metric.isOpen_ball.measurableSet] at he
    refine he.trans ((ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (hε n)).ne' (by simp)).mpr ?_)
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    calc
      E n = Real.sqrt (E n) * Real.sqrt (E n) := by
        rw [← pow_two, Real.sq_sqrt (hE n)]
      _ ≤ Real.sqrt (E n) * ε n :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _)
  have hsmall : ∀ᶠ n in l, 25 * ENNReal.ofReal (Real.sqrt (E n)) < planeArea (disk 0 1) := by
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hs
    have ht' := (ENNReal.Tendsto.const_mul ht (Or.inr (by norm_num : (25 : ℝ≥0∞) ≠ ∞)))
    have hh : Tendsto (fun n => 25 * ENNReal.ofReal (Real.sqrt (E n))) l (𝓝 0) := by
      simpa using ht'
    exact hh.eventually (gt_mem_nhds (show 0 < planeArea (disk 0 1) from
      measure_ball_pos volume (0 : ℂ) (by norm_num)))
  have hex : ∀ᶠ n in l, ∃ z ∈ disk (0 : ℂ) 1, z ∉ excessiveCenters (g n) (ε n) := by
    filter_upwards [hbound, hsmall] with n hb hs
    exact not_subset.mp (fun h => (not_lt_of_ge (measure_mono h)) (hb.trans_lt hs))
  let z₀ (n : ℕ) := if h : ∃ z ∈ disk (0 : ℂ) 1, z ∉ excessiveCenters (g n) (ε n)
    then Classical.choose h else 0
  refine ⟨z₀, ε, hεlim, ?_⟩
  filter_upwards [hex] with n hn
  have hz := Classical.choose_spec hn
  rw [← show z₀ n = Classical.choose hn by simp [z₀, hn]] at hz
  refine ⟨(mem_ball_zero_iff.mp hz.1).le, hε n, ?_⟩
  intro r hr hsub
  have he := average_le (g n) hz.2 hr
  have heq : EqOn (g n) (fun z => ‖V n z - ν‖) (disk (z₀ n) r) :=
    fun z hz => indicator_of_mem (hsub hz) (fun w => ‖V n w - ν‖)
  calc
    _ = ∫ z in disk (z₀ n) r, g n z ∂planeArea :=
      (setIntegral_congr_fun (μ := planeArea)
        (show MeasurableSet (disk (z₀ n) r) from Metric.isOpen_ball.measurableSet) heq).symm
    _ ≤ _ := he

private def affine (a : ℂ) (s : ℝ) (z : ℂ) : ℂ := a + (s : ℂ) * z

private theorem affine_deriv (a : ℂ) (s : ℝ) (z : ℂ) :
    HasDerivAt (affine a s) (s : ℂ) z := by
  exact (hasDerivAt_const_mul (x := z) (s : ℂ)).const_add a

private theorem affine_inj (a : ℂ) {s : ℝ} (hs : 0 < s) : Injective (affine a s) := by
  intro z w he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne') (add_left_cancel he)

private theorem affine_holomorphic (a : ℂ) (s : ℝ) {U : Set ℂ} (hU : IsOpen U) :
    Holomorphic (M := .plane) (N := .plane) U (affine a s) :=
  ⟨hU, fun z _ => (affine_deriv a s z).differentiableAt⟩

private theorem affine_univalent {U W : Set ℂ} {Y : ℂ → S} {a : ℂ} {s : ℝ}
    (hW : IsOpen W) (hs : 0 < s) (hY : PlaneSphereUnivalentOn U Y)
    (hm : MapsTo (affine a s) W U) : PlaneSphereUnivalentOn W (Y ∘ affine a s) :=
  ⟨Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere)
      (affine_holomorphic a s hW) hY.1 hm,
    hY.2.comp (affine_inj a hs).injOn hm⟩

private theorem pull_affine_ae {U W : Set ℂ} {Y : ℂ → S} {μ : S → ℂ} {a : ℂ} {s : ℝ}
    (hW : IsOpen W) (hs : 0 < s) (hY : PlaneSphereHolomorphicOn U Y)
    (hm : MapsTo (affine a s) W U) :
    CoefficientSpec.planeSphereBeltramiPull (Y ∘ affine a s) μ =ᵐ[planeArea.restrict W]
      (CoefficientSpec.planeSphereBeltramiPull Y μ ∘ affine a s) := by
  have h := coefficientPull_comp (M := .plane) (N := .plane) (P := .sphere) μ
    (affine_holomorphic a s hW)
    (componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hW (affine_inj a hs).injOn)
    hY hm
  rw [coefficientPull_coordinates.2.1, coefficientPull_coordinates.1,
    coefficientPull_coordinates.2.1] at h
  refine h.trans (Eventually.of_forall fun z => ?_)
  simp [CoefficientSpec.planeBeltramiPull, CoefficientSpec.beltramiPullValue, (affine_deriv a s z).deriv,
    Complex.ofReal_ne_zero.mpr hs.ne']

private theorem pull_phase_error {Y : ℂ → S} {μ : S → ℂ} {ν : ℂ}
    (hν : ‖ν‖ = 1) (z : ℂ) :
    ‖CoefficientSpec.planeSphereBeltramiPull Y (fun x => star ν * μ x) z - 1‖ =
      ‖CoefficientSpec.planeSphereBeltramiPull Y μ z - ν‖ := by
  have hc : star ν * ν = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, ← Complex.sq_norm, hν]
    norm_num
  rw [← hc]
  conv_lhs =>
    rw [show CoefficientSpec.planeSphereBeltramiPull Y (fun x => star ν * μ x) z =
      star ν * CoefficientSpec.planeSphereBeltramiPull Y μ z by
      simp [CoefficientSpec.planeSphereBeltramiPull, mul_assoc], ← mul_sub, norm_mul, norm_star, hν, one_mul]

private theorem integral_affine_disk (a : ℂ) {s : ℝ} (hs : 0 < s) (L : ℝ) (g : ℂ → ℝ) :
    (∫ z in disk 0 L, g (affine a s z) ∂planeArea) =
      (s ^ 2)⁻¹ * ∫ z in disk a (s * L), g z ∂planeArea := by
  have hsK : s • disk (0 : ℂ) L = disk 0 (s * L) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      apply mem_ball_zero_iff.mpr
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) hs
    · intro hz
      have hz' := mem_ball_zero_iff.mp hz
      refine ⟨s⁻¹ • z, ?_, by exact smul_inv_smul₀ hs.ne' z⟩
      apply mem_ball_zero_iff.mpr
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), inv_mul_lt_iff₀ hs]
      exact hz'
  let e : ℂ ≃ᵐ ℂ := (Homeomorph.addLeft a).toMeasurableEquiv
  have he : e ⁻¹' disk a (s * L) = disk 0 (s * L) := by
    ext z
    change dist (a + z) a < s * L ↔ dist z 0 < s * L
    simp [dist_eq_norm]
  have hmap : Measure.map e (volume : Measure ℂ) = volume := map_add_left_eq_self volume a
  have hadd := setIntegral_map_equiv (μ := volume) e g (disk a (s * L))
  rw [hmap, he] at hadd
  change (∫ z in disk 0 L, g (affine a s z)) =
    (s ^ 2)⁻¹ * ∫ z in disk a (s * L), g z
  have hadd' : (∫ z in disk a (s * L), g z) = ∫ z in disk 0 (s * L), g (a + z) := hadd
  rw [hadd']
  simpa only [affine, Complex.real_smul, Complex.finrank_real_complex, hsK, smul_eq_mul,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg s))] using
    Measure.setIntegral_comp_smul (volume : Measure ℂ) (fun z => g (a + z)) (disk 0 L) hs.ne'

open private pull_aestronglyMeasurable from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport

private theorem pull_integrable_compact {U K : Set ℂ} {Y : ℂ → S}
    (hU : IsOpen U) (hY : PlaneSphereUnivalentOn U Y) (hK : IsCompact K) (hk : K ⊆ U)
    {μ : SphereCoefficient univ} (hμ : CoefficientSpec.CoefficientNormalized μ) {ν : ℂ} (hν : ‖ν‖ = 1) :
    IntegrableOn (CoefficientSpec.planeSphereBeltramiPull Y (fun x => star ν * μ x)) K planeArea := by
  let : IsFiniteMeasure (planeArea.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hm : Measurable (fun x => star ν * μ x) :=
    measurable_const.mul (AEEqFun.measurable μ)
  have hMeas := pull_aestronglyMeasurable (M := .plane) (N := .sphere) hY.1 hk hm
  have hMeas' : AEStronglyMeasurable
      (CoefficientSpec.planeSphereBeltramiPull Y (fun x => star ν * μ x)) (planeArea.restrict K) := by
    have heq := coefficientPull_coordinates.2.1 Y (fun x => star ν * μ x)
    change AEStronglyMeasurable (CoefficientLawsSpec.coefficientPull
      (M := .plane) (N := .sphere) Y (fun x => star ν * μ x)) (planeArea.restrict K) at hMeas
    exact heq ▸ hMeas
  apply Integrable.of_bound hMeas' 1
  have ha := ae_mono (Measure.restrict_mono hk le_rfl) (pull_norm_cases hU hY hμ)
  filter_upwards [ha] with z hz
  rw [show CoefficientSpec.planeSphereBeltramiPull Y (fun x => star ν * μ x) z =
      star ν * CoefficientSpec.planeSphereBeltramiPull Y μ z by simp [CoefficientSpec.planeSphereBeltramiPull, mul_assoc],
    norm_mul, norm_star, hν, one_mul]
  rcases hz with hz | hz <;> simp [hz]

private theorem affine_maps_half {R s ρ : ℝ} {a : ℂ} (hR : 4 < R) (hs : 0 < s)
    (ha : ‖a‖ ≤ 1) (hρ : ρ = R / (4 * s)) :
    MapsTo (affine a s) (disk 0 ρ) (disk 0 (R / 2)) := by
  intro z hz
  have hz' := mem_ball_zero_iff.mp hz
  apply mem_ball_zero_iff.mpr
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hh : s * ‖z‖ < R / 4 := by
    rw [hρ] at hz'
    have hh := (lt_div_iff₀ (by positivity : 0 < 4 * s)).mp hz'
    nlinarith
  linarith

private theorem rescaled_limit {l : Filter ℕ} {Y : ℕ → ℂ → S} {R D ρ : ℕ → ℝ}
    {μ : SphereCoefficient univ} {ν : ℂ} {z₀ : ℕ → ℂ} {ε : ℕ → ℝ} {M : ℝ}
    (hμ : CoefficientSpec.CoefficientNormalized μ) (hν : ‖ν‖ = 1)
    (hρ : Tendsto ρ l atTop) (hε : Tendsto ε l (𝓝 0))
    (hgeo : ∀ᶠ n in l, 4 < R n ∧ 0 < D n ∧ D n ≤ M ∧ ‖z₀ n‖ ≤ 1 ∧
      ρ n = R n / (4 * D n) ∧ PlaneSphereUnivalentOn (disk 0 (R n)) (Y n))
    (hV : CoefficientTendstoLocallyL1 l (fun n => disk 0 (R n))
      (fun n => CoefficientSpec.planeSphereBeltramiPull (Y n) μ) univ (fun _ => ν))
    (hgood : ∀ᶠ n in l, 0 < ε n ∧ ∀ r > 0, disk (z₀ n) r ⊆ disk 0 2 →
      (∫ z in disk (z₀ n) r, ‖CoefficientSpec.planeSphereBeltramiPull (Y n) μ z - ν‖ ∂planeArea) ≤
        ε n * Real.pi * r ^ 2) :
    CoefficientTendstoLocallyL1 l (fun n => disk 0 (ρ n))
      (fun n => CoefficientSpec.planeSphereBeltramiPull (Y n ∘ affine (z₀ n) (D n))
        (fun x => star ν * μ x)) univ (fun _ => 1) := by
  have hcontain : LimitSpec.EventuallyContainsCompacts l (fun n => disk 0 (ρ n)) univ := by
    intro K hK _
    obtain ⟨L, hL⟩ := hK.isBounded.subset_ball (0 : ℂ)
    exact (hρ.eventually_ge_atTop L).mono fun n hn => hL.trans (Metric.ball_subset_ball hn)
  refine ⟨hcontain, ?_⟩
  intro K hK _
  let e (n : ℕ) := affine (z₀ n) (D n)
  let Z (n : ℕ) := Y n ∘ e n
  let V (n : ℕ) := CoefficientSpec.planeSphereBeltramiPull (Y n) μ
  let W (n : ℕ) := disk 0 (ρ n)
  have hmap : ∀ᶠ n in l, MapsTo (e n) (W n) (disk 0 (R n)) := by
    filter_upwards [hgeo] with n ⟨hR, hD, _, hz, hρn, hY⟩
    exact fun z hz' => Metric.ball_subset_ball (by linarith : R n / 2 ≤ R n)
      (affine_maps_half hR hD hz hρn hz')
  have hfin : planeArea K ≠ ∞ := hK.measure_lt_top.ne
  refine ⟨integrableOn_const hfin, ?_, ?_⟩
  · filter_upwards [hgeo, hmap, hcontain K hK (subset_univ _)] with n hg hm hk
    exact pull_integrable_compact Metric.isOpen_ball
      (affine_univalent Metric.isOpen_ball hg.2.1 hg.2.2.2.2.2 hm) hK hk hμ hν
  · obtain ⟨L₀, hL₀⟩ := hK.isBounded.subset_ball (0 : ℂ)
    let L := max L₀ 1
    have hKL : K ⊆ disk 0 L := hL₀.trans (Metric.ball_subset_ball (le_max_left _ _))
    have hLp : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let r := 2 + M * L
    obtain ⟨hint, hlim⟩ := small_disk_error hV r
    let J (n : ℕ) := ∫ z in disk 0 r, ‖V n z - ν‖ ∂planeArea
    have hJ : Tendsto J l (𝓝 0) := hlim
    have hup : Tendsto (fun n => ε n * (Real.pi * L ^ 2) + L ^ 2 * J n) l (𝓝 0) := by
      simpa using (hε.mul_const (Real.pi * L ^ 2)).add (hJ.const_mul (L ^ 2))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun n => integral_nonneg fun _ => norm_nonneg _)
    filter_upwards [hgeo, hmap, hgood, hint, hρ.eventually_gt_atTop L] with n hg hm he hi hr
    rcases hg with ⟨hR, hD, hDM, hz, hρn, hY⟩
    have hLsub : Metric.closedBall (0 : ℂ) L ⊆ W n := by
      intro z hz
      exact (Metric.mem_closedBall.mp hz).trans_lt hr
    have hZd := affine_univalent Metric.isOpen_ball hD hY hm
    have hInt := pull_integrable_compact Metric.isOpen_ball hZd (isCompact_closedBall _ _)
      hLsub hμ hν
    have hI : IntegrableOn (fun z => ‖CoefficientSpec.planeSphereBeltramiPull (Z n)
        (fun x => star ν * μ x) z - 1‖) (Metric.closedBall 0 L) planeArea :=
      (hInt.sub (integrableOn_const (isCompact_closedBall (0 : ℂ) L).measure_lt_top.ne)).norm
    have hmono := setIntegral_mono_set (hI.mono_set Metric.ball_subset_closedBall)
      (ae_of_all _ fun _ => norm_nonneg _) (Eventually.of_forall hKL)
    refine hmono.trans ?_
    have hEq : (∫ z in disk 0 L,
        ‖CoefficientSpec.planeSphereBeltramiPull (Z n) (fun x => star ν * μ x) z - 1‖ ∂planeArea) =
        (D n ^ 2)⁻¹ * ∫ z in disk (z₀ n) (D n * L), ‖V n z - ν‖ ∂planeArea := by
      rw [← integral_affine_disk (z₀ n) hD L (fun z => ‖V n z - ν‖)]
      apply integral_congr_ae
      have hp := ae_mono (Measure.restrict_mono
        (Metric.ball_subset_closedBall.trans hLsub) le_rfl)
        (pull_affine_ae (μ := μ) Metric.isOpen_ball hD hY.1 hm)
      filter_upwards [hp] with z hz
      rw [pull_phase_error hν, hz]
      rfl
    change (∫ z in disk 0 L, ‖CoefficientSpec.planeSphereBeltramiPull (Z n)
      (fun x => star ν * μ x) z - 1‖ ∂planeArea) ≤ _
    rw [hEq]
    by_cases hs : D n * L ≤ 1
    · have hsub : disk (z₀ n) (D n * L) ⊆ disk 0 2 := by
        intro z hz'
        have hdist := Metric.mem_ball.mp hz'
        have hl := dist_triangle z (z₀ n) 0
        simp only [dist_zero_right] at hl
        exact mem_ball_zero_iff.mpr (by linarith)
      have hb := he.2 _ (mul_pos hD hLp) hsub
      have hc := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (sq_nonneg (D n)))
      have hcalc : (D n ^ 2)⁻¹ * (ε n * Real.pi * (D n * L) ^ 2) =
          ε n * (Real.pi * L ^ 2) := by field_simp
      rw [hcalc] at hc
      exact hc.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ =>
        norm_nonneg _)))
    · have hsub : disk (z₀ n) (D n * L) ⊆ disk 0 r := by
        intro z hz'
        have hdist := Metric.mem_ball.mp hz'
        have hl := dist_triangle z (z₀ n) 0
        simp only [dist_zero_right] at hl
        have hle := mul_le_mul_of_nonneg_right hDM hLp.le
        exact mem_ball_zero_iff.mpr (by dsimp [r]; linarith)
      have hbound := setIntegral_mono_set hi (ae_of_all _ fun _ => norm_nonneg _)
        (Eventually.of_forall hsub)
      have hscale : (D n ^ 2)⁻¹ ≤ L ^ 2 := by
        rw [← inv_pow]
        apply pow_le_pow_left₀ (inv_nonneg.mpr hD.le) _ 2
        exact (inv_le_iff_one_le_mul₀ hD).2 (by linarith)
      refine (mul_le_mul hscale hbound (integral_nonneg fun _ => norm_nonneg _) (sq_nonneg _)).trans ?_
      exact le_add_of_nonneg_left (mul_nonneg he.1.le (mul_nonneg Real.pi_pos.le (sq_nonneg _)))

theorem _root_.YeChenII.chooseShortReturnBasis : RtChooseBasisSpec.chooseShortReturnBasis_type := by
  classical
  intro d l _ hl hd f μ r X p u A B ν hlim hind
  obtain ⟨R, C, A', B', hC, _, hA, hB, hEq, hV⟩ := latStraighten hl hlim hind
  let Y (n : ℕ) := X n ∘ C n
  have hY (n : ℕ) : PlaneSphereUnivalentOn (disk 0 (R n)) (Y n) :=
    ⟨Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere)
      (hC n).2.1.1 (hlim.2.1 n).2.1.1 (hC n).2.2,
      (hlim.2.1 n).2.1.2.comp (hC n).2.1.2 (hC n).2.2⟩
  have hR := tendsto_radius hV.1
  have hDlim : Tendsto (fun n => RtTranslationsSpec.translationDet (A' n) (B' n)) l
      (𝓝 (RtTranslationsSpec.translationDet A B)) := by
    unfold RtTranslationsSpec.translationDet
    exact (((Complex.continuous_re.continuousAt.tendsto.comp hA).mul
      (Complex.continuous_im.continuousAt.tendsto.comp hB))).sub
      ((Complex.continuous_im.continuousAt.tendsto.comp hA).mul
        (Complex.continuous_re.continuousAt.tendsto.comp hB))
  have hdet : ∀ᶠ n in l, RtTranslationsSpec.translationDet (A' n) (B' n) ≠ 0 :=
    hDlim.eventually (isOpen_ne.mem_nhds (det_ne_of_independent hind))
  let M := max ‖A‖ ‖B‖ + 1
  have hM : 0 < M := by dsimp [M]; linarith [norm_nonneg A, le_max_left ‖A‖ ‖B‖]
  have hAb : ‖A‖ < M := by dsimp [M]; linarith [le_max_left ‖A‖ ‖B‖]
  have hBb : ‖B‖ < M := by dsimp [M]; linarith [le_max_right ‖A‖ ‖B‖]
  have hsize : ∀ᶠ n in l, ‖A' n‖ ≤ M ∧ ‖B' n‖ ≤ M ∧ M ≤ Real.sqrt (R n) := by
    filter_upwards [hA.norm.eventually (gt_mem_nhds hAb), hB.norm.eventually (gt_mem_nhds hBb),
      hR.eventually_ge_atTop (M ^ 2)] with n ha hb hn
    exact ⟨ha.le, hb.le, (Real.le_sqrt hM.le ((sq_nonneg M).trans hn)).mpr hn⟩
  have hrec : ∀ᶠ n in l,
      RecordedTranslation f.val (R n) (Y n) (p n : ℤ) (A' n) ∧
        RecordedTranslation f.val (R n) (Y n) (u n : ℤ) (B' n) := by
    filter_upwards [hsize, hEq (Metric.closedBall 0 1) (isCompact_closedBall _ _)] with n hs he
    refine ⟨⟨hs.1.trans hs.2.2, p n, Or.inl ⟨rfl, disk 0 1, Metric.isOpen_ball,
      ⟨0, Metric.mem_ball_self zero_lt_one⟩, ?_⟩⟩,
      ⟨hs.2.1.trans hs.2.2, u n, Or.inl ⟨rfl, disk 0 1, Metric.isOpen_ball,
      ⟨0, Metric.mem_ball_self zero_lt_one⟩, ?_⟩⟩⟩
    · intro z hz
      have hh := he z (Metric.ball_subset_closedBall hz)
      exact ⟨hh.1, hh.2.1, hh.2.2.2.1⟩
    · intro z hz
      have hh := he z (Metric.ball_subset_closedBall hz)
      exact ⟨hh.1, hh.2.2.1, hh.2.2.2.2⟩
  obtain ⟨hν, hJ⟩ := unit_limit_and_julia hlim.1 hlim.2.2.2.2.1 hR
    (Eventually.of_forall hY) hV
  have hcrit : ∀ᶠ n in l, MapsTo (Y n) (disk 0 (R n / 2)) (criticalSet univ f.val)ᶜ := by
    filter_upwards [hrec, hR.eventually_gt_atTop 16] with n hr hn
    exact avoids_critical_of_recorded f hn (hY n) (hlim.2.1 n).2.2.1 hr.1
  obtain ⟨h₀, t₀, b₀, c₀, hbasis, hdec⟩ :=
    recordedTranslation_eventuallyShortestBasis l f hd R Y M hR (by
      filter_upwards [hJ, hrec, hsize, hdet] with n hj hr hs ht
      exact ⟨hY n, hj, p n, u n, A' n, B' n, hr.1, hr.2, ht, hs.1, hs.2.1⟩)
  let δ (n : ℕ) := ‖b₀ n‖
  let D (n : ℕ) := ‖c₀ n‖
  let ordered := ∃ L : ℝ, ∀ᶠ n in l, D n ≤ L * δ n
  have hδD : ∀ᶠ n in l, 0 < δ n ∧ δ n ≤ D n ∧ D n ≤ M :=
    hbasis.mono fun _ hh => ⟨hh.2.1, hh.2.2.1, hh.2.2.2.1⟩
  have htimes : ∀ᶠ n in l, h₀ n ≠ t₀ n := by
    filter_upwards [hbasis, hR.eventually_gt_atTop 16] with n hn hRn he
    obtain ⟨_, _, hrb, hrc, hn', _, _⟩ := hn.1
    rw [← he] at hrc
    have hw := recordedTranslation_timeDeterminesVector f (R n) (Y n) hRn (hY n)
      (h₀ n) (b₀ n) (c₀ n) hrb hrc
    exact hn' (by rw [hw]; unfold RtTranslationsSpec.translationDet; ring)
  obtain ⟨q, hq, hqbound⟩ : ∃ q : ℝ, 1 ≤ q ∧ (ordered → ∀ᶠ n in l, D n ≤ q * δ n) := by
    by_cases ho : ordered
    · obtain ⟨L, hL⟩ := ho
      exact ⟨max L 1, le_max_right .., fun _ => (hL.and hδD).mono fun n hn =>
        hn.1.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hn.2.1.le)⟩
    · exact ⟨1, le_rfl, fun h => (ho h).elim⟩
  let swap (n : ℕ) := ordered ∧ h₀ n < t₀ n
  let h (n : ℕ) := if swap n then t₀ n else h₀ n
  let t (n : ℕ) := if swap n then h₀ n else t₀ n
  let b (n : ℕ) := if swap n then c₀ n else b₀ n
  let c (n : ℕ) := if swap n then b₀ n else c₀ n
  have hbounded : ∀ᶠ n in l, swap n → D n ≤ q * δ n := by
    by_cases ho : ordered
    · exact (hqbound ho).mono fun _ hn _ => hn
    · exact Eventually.of_forall fun _ hn => (ho hn.1).elim
  have hbasis' : ∀ᶠ n in l,
      ((h n = h₀ n ∧ t n = t₀ n ∧ b n = b₀ n ∧ c n = c₀ n) ∨
       (h n = t₀ n ∧ t n = h₀ n ∧ b n = c₀ n ∧ c n = b₀ n ∧ t₀ n > h₀ n)) ∧
      0 < h n ∧ 0 < t n ∧ h n ≠ t n ∧
      RecordedTranslation f.val (R n) (Y n) (h n) (b n) ∧
      RecordedTranslation f.val (R n) (Y n) (t n) (c n) ∧
      δ n ≤ ‖b n‖ ∧ ‖b n‖ ≤ q * δ n ∧ D n ≤ q * ‖c n‖ ∧ ‖c n‖ ≤ D n ∧
      Real.sqrt 3 / 2 * δ n * D n ≤ |RtTranslationsSpec.translationDet (b n) (c n)| ∧
      |RtTranslationsSpec.translationDet (b n) (c n)| ≤ δ n * D n := by
    filter_upwards [hbasis, htimes, hbounded] with n hn ht hbd
    obtain ⟨⟨hh, ht', hrb, hrc, _, _, _⟩, hδ, hδDn, hDn, hdetn⟩ := hn
    have hu := det_abs_le (b₀ n) (c₀ n)
    by_cases hs : swap n
    · have hdetSwap : |RtTranslationsSpec.translationDet (c₀ n) (b₀ n)| = |RtTranslationsSpec.translationDet (b₀ n) (c₀ n)| := by
        rw [show RtTranslationsSpec.translationDet (c₀ n) (b₀ n) = -RtTranslationsSpec.translationDet (b₀ n) (c₀ n) by
          unfold RtTranslationsSpec.translationDet; ring, abs_neg]
      simp only [h, t, b, c, ite_eq_left hs, hdetSwap]
      exact ⟨Or.inr ⟨trivial, trivial, trivial, trivial, hs.2⟩, ht', hh, Ne.symm ht, hrc, hrb,
        hδDn, hbd hs, hbd hs, hδDn, hdetn, hu⟩
    · simp only [h, t, b, c, ite_eq_right hs]
      refine ⟨Or.inl ⟨trivial, trivial, trivial, trivial⟩, hh, ht', ht, hrb, hrc, le_rfl, ?_, ?_, le_rfl,
        hdetn, hu⟩
      · simpa using mul_le_mul_of_nonneg_right hq hδ.le
      · simpa using mul_le_mul_of_nonneg_right hq (norm_nonneg (c₀ n))
  obtain ⟨z₀, ε, hε, hz⟩ := choose_centers hl hV
  let ρ (n : ℕ) := R n / (4 * D n)
  have hρ : Tendsto ρ l atTop := by
    apply Filter.tendsto_atTop.mpr
    intro k
    filter_upwards [hR.eventually_ge_atTop (4 * M * max k 0), hδD] with n hr hn
    have hp := hn.1.trans_le hn.2.1
    apply (le_div_iff₀ (by positivity : 0 < 4 * D n)).mpr
    have hmul := mul_le_mul (le_max_left k 0) (show 4 * D n ≤ 4 * M by linarith)
      (by positivity : 0 ≤ 4 * D n) (le_max_right k 0)
    exact hmul.trans (by linarith)
  let W (n : ℕ) := disk 0 (ρ n)
  let Z (n : ℕ) := Y n ∘ affine (z₀ n) (D n)
  have hgeo : ∀ᶠ n in l, 4 < R n ∧ 0 < D n ∧ D n ≤ M ∧ ‖z₀ n‖ ≤ 1 ∧
      ρ n = R n / (4 * D n) ∧ PlaneSphereUnivalentOn (disk 0 (R n)) (Y n) := by
    filter_upwards [hR.eventually_gt_atTop 4, hδD, hz] with n hr hn hz'
    exact ⟨hr, hn.1.trans_le hn.2.1, hn.2.2, hz'.1, rfl, hY n⟩
  have hW : ∀ᶠ n in l, 0 < ρ n ∧ PlaneSphereUnivalentOn (W n) (Z n) ∧
      MapsTo (affine (z₀ n) (D n)) (W n) (disk 0 (R n / 2)) := by
    filter_upwards [hgeo] with n ⟨hr, hd, _, hz, hρn, hy⟩
    have hm := affine_maps_half hr hd hz hρn
    exact ⟨by rw [hρn]; positivity, affine_univalent Metric.isOpen_ball hd hy
      (fun z hz => Metric.ball_subset_ball (by linarith : R n / 2 ≤ R n) (hm hz)), hm⟩
  have hZ := rescaled_limit hlim.1.2 hν hρ hε hgeo hV (hz.mono fun _ hh => hh.2)
  refine ⟨R, Y, A', B', h₀, t₀, b₀, c₀, h, t, b, c, z₀, ρ, M, q,
    hν, hR, hρ, hA, hB, hM, hq, hV, ?_, ?_, ?_, hZ, ?_⟩
  · filter_upwards [hR.eventually_gt_atTop 4, hcrit, hJ, hdet, hrec, hbasis, hbasis', hz, hW]
      with n hr hcr hj hdt hre hba hba' hzn hw
    obtain ⟨hord, hh, ht, hne, hrb, hrc, hb₁, hb₂, hc₁, hc₂, hd₁, hd₂⟩ := hba'
    exact ⟨by linarith, hY n, hcr, hj, hdt, hre.1, hre.2, hba.1, hba.2.1, hba.2.2.1,
      hba.2.2.2.1, hord, hh, ht, hne, hrb, hrc, hb₁, hb₂, hc₁, hc₂, hd₁, hd₂,
      hzn.1, hw.1, hw.2.1, hcr.comp hw.2.2⟩
  · intro ho
    filter_upwards [htimes] with n hn
    by_cases hs : swap n
    · simpa only [t, h, ite_eq_left hs] using hs.2
    · have hh : ¬ h₀ n < t₀ n := fun he => hs ⟨ho, he⟩
      simp only [t, h, ite_eq_right hs]
      omega
  · intro K hK
    filter_upwards [hdec K hK] with n hn j w hr hw
    obtain ⟨a, m, hw, hj⟩ := hn j w hr hw
    by_cases hs : swap n
    · exact ⟨m, a, by simpa only [b, c, ite_eq_left hs, add_comm] using hw,
        by simpa only [h, t, ite_eq_left hs, add_comm] using hj⟩
    · exact ⟨a, m, by simpa only [b, c, ite_eq_right hs] using hw,
        by simpa only [h, t, ite_eq_right hs] using hj⟩
  · intro K hK
    obtain ⟨L, hL⟩ := hK.isBounded.subset_ball (0 : ℂ)
    filter_upwards [hW, hgeo, hbasis', hδD, hρ.eventually_ge_atTop (L + 1)] with n hw hg hb hδDn hρ' z hz
    have hD := hg.2.1
    have hbnd : ‖b n‖ ≤ D n := by
      rcases hb.1 with hsame | hswap
      · rw [hsame.2.2.1]
        exact hδDn.2.1
      · rw [hswap.2.2.1]
    have hshift (v : ℂ) (hv : ‖v‖ ≤ D n) : z + v / (D n : ℂ) ∈ W n := by
      have hz' := mem_ball_zero_iff.mp (hL hz)
      have hv' : ‖v / (D n : ℂ)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hD.le]
        exact (div_le_one hD).mpr hv
      exact mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt (by linarith))
    have hzW : z ∈ W n := mem_ball_zero_iff.mpr (by
      have := mem_ball_zero_iff.mp (hL hz); linarith)
    have hstep (j : ℤ) (hj : 0 < j) (v : ℂ)
        (hr : RecordedTranslation f.val (R n) (Y n) j v)
        (hv : z + v / (D n : ℂ) ∈ W n) :
        ratIterate f j.toNat (Z n z) = Z n (z + v / (D n : ℂ)) := by
      let e := affine (z₀ n) (D n)
      have he : e (z + v / (D n : ℂ)) = e z + v := by
        dsimp [e, affine]
        have hn : ((D n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
        rw [mul_add, ← mul_div_assoc, mul_div_cancel_left₀ _ hn, add_assoc]
      have hcast : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj.le
      have hsub : disk (0 : ℂ) (R n / 2) ⊆ disk 0 (R n) :=
        Metric.ball_subset_ball (by linarith [hg.1])
      rw [← hcast] at hr
      have he₁ := hsub (hw.2.2 hzW)
      have he₂ := hsub (hw.2.2 hv)
      change e z ∈ disk 0 (R n) at he₁
      change e (z + v / (D n : ℂ)) ∈ disk 0 (R n) at he₂
      rw [he] at he₂
      change ratIterate f j.toNat (Y n (e z)) = Y n (e (z + v / (D n : ℂ)))
      rw [he]
      exact recordedTranslation_full f (R n) (Y n) (hY n).1 j.toNat v hr _ he₁ he₂
    obtain ⟨_, hhp, htp, _, hbr, hcr, _, _, _, hcn, _, _⟩ := hb
    exact ⟨hzW, hshift _ hbnd, hshift _ hcn, hstep _ hhp _ hbr (hshift _ hbnd),
      hstep _ htp _ hcr (hshift _ hcn)⟩

end YeChenII.ShortReturnBasis
