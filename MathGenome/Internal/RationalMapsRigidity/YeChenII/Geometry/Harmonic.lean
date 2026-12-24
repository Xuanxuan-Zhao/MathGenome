import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Harmonic
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Green
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch14.GreenConformalInvariance
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.LocalConjugateRegularity
import Mathlib.Geometry.Manifold.PartitionOfUnity
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.HarnackInequality
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.HarnackConvergence
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.LaplaceFundamental
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic
import Batteries.Tactic.OpenPrivate

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ComplexConjugate
open D12Complex
open InnerProductSpace

noncomputable section

namespace YeChenII.Harmonic

open private coordinate_open coordinate_inverse_continuous
  coordinate_continuousAt coordinate_exists
  from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic

open private partialX_eq partialY_eq
  from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch01.RealComplexDifferential

theorem chartRegionOpen : HarmonicSpec.chartRegionOpen := by
  intro U hU c
  have ht : (sphereCoordinate c).target = univ := by cases c <;> rfl
  exact (by simpa only [GreenSpec.sphereChartRegion, ht, univ_inter] using
    hU.preimage (coordinate_inverse_continuous c))

theorem laplacianPullback : HarmonicSpec.laplacianPullback :=
  HarmonicFoundation.coordinateLaplacian_comp_holomorphic

theorem harmonicPullback : HarmonicSpec.harmonicPullback :=
  HarmonicFoundation.harmonicOn_comp_holomorphic

private theorem chart_mem {U : Set S} {c : SphereCoordinate} {p : S}
    (hp : p ∈ U) (hc : p ∈ (sphereCoordinate c).source) :
    sphereCoordinate c p ∈ sphereChartRegion c U := by
  refine ⟨(sphereCoordinate c).map_source hc, ?_⟩
  change (sphereCoordinate c).symm (sphereCoordinate c p) ∈ U
  rwa [(sphereCoordinate c).left_inv hc]

private theorem branch_harmonic {U : Set S} {u : S → ℝ} (hu : SphereHarmonicOn U u)
    (c : SphereCoordinate) :
    HarmonicOn (sphereChartRegion c U) (u ∘ (sphereCoordinate c).symm) := hu.2 c

theorem sphereLocalConjugate : HarmonicSpec.sphereLocalConjugate := by
  intro U u hu c z hz
  exact LocalConjugateRegularity.local_conjugate _ _ (branch_harmonic hu c) z hz

theorem sphereHarmonicLocal : HarmonicSpec.sphereHarmonicLocal := by
  intro U u hU
  constructor
  · intro hu p hp
    obtain ⟨c, hc⟩ := coordinate_exists p
    have hm := chart_mem hp hc
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (chartRegionOpen U hU c) _ hm
    exact ⟨c, hc, r, hr, hsub,
      HarmonicRemovable.harmonicOn_mono (branch_harmonic hu c) isOpen_ball hsub⟩
  · intro hloc
    refine ⟨hU, fun d => ?_⟩
    apply (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _
      (chartRegionOpen U hU d)).mpr
    intro z hz
    let p := (sphereCoordinate d).symm z
    have hd : p ∈ (sphereCoordinate d).source := (sphereCoordinate d).map_target hz.1
    have hdz : sphereCoordinate d p = z := (sphereCoordinate d).right_inv hz.1
    obtain ⟨c, hc, r, hr, hsub, hh⟩ := hloc p hz.2
    let F : ℂ → ℂ := sphereCoordinate c ∘ (sphereCoordinate d).symm
    have hF : HolomorphicGermAt F z := by
      rw [← hdz]
      exact sphereCoordinate_transition d c p hd hc
    have hFc : F z ∈ ball (sphereCoordinate c p) r := mem_ball_self hr
    have hpre : ∀ᶠ w in 𝓝 z, F w ∈ ball (sphereCoordinate c p) r :=
      hF.differentiableAt.continuousAt (isOpen_ball.mem_nhds hFc)
    have htarget : ∀ᶠ w in 𝓝 z, w ∈ (sphereCoordinate d).target := by
      have ht : (sphereCoordinate d).target = univ := by cases d <;> rfl
      simp [ht]
    have hsource : ∀ᶠ w in 𝓝 z, (sphereCoordinate d).symm w ∈
        (sphereCoordinate c).source :=
      (coordinate_inverse_continuous d).continuousAt ((coordinate_open c).mem_nhds hc)
    obtain ⟨V, hzV, hVo, hFd⟩ := hF
    obtain ⟨W, hW, hWo, hzW⟩ := _root_.mem_nhds_iff.mp (hpre.and hsource)
    have hcomp := harmonicPullback _ (V ∩ W) _ F hh
      ⟨hVo.inter hWo, fun w hw => hFd w hw.1⟩ (fun w hw => (hW hw.2).1)
    have heq : EqOn ((u ∘ (sphereCoordinate c).symm) ∘ F)
        (u ∘ (sphereCoordinate d).symm) (V ∩ W) := by
      intro w hw
      exact congrArg u ((sphereCoordinate c).left_inv (hW hw.2).2)
    have hnew := HarmonicRemovable.harmonicOn_congr hcomp heq
    exact (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ (hVo.inter hWo)).mp
      hnew z ⟨hzV, hzW⟩

private theorem unitDisk_eq : unitDisk = ball (0 : ℂ) 1 := rfl

private theorem norm_lt_one_of_mem {z : ℂ} (hz : z ∈ unitDisk) : ‖z‖ < 1 := by
  simpa [unitDisk_eq, mem_ball, dist_zero_right] using hz

private theorem diskNumerator_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj a * z ≠ 0 := by
  intro h
  have hnorm : ‖a‖ * ‖z‖ = 1 := by
    simpa only [norm_mul, Complex.norm_conj, norm_one] using
      congrArg norm (sub_eq_zero.mp h).symm
  nlinarith [mul_le_mul_of_nonneg_left hz (norm_nonneg a)]

private theorem diskNumerator_harmonic {a : ℂ} (ha : a ∈ unitDisk) :
    HarmonicOn unitDisk (fun z => Real.log ‖1 - conj a * z‖) := by
  apply GreenConformal.harmonic_log_norm_holomorphic
  · exact ⟨unitDisk_eq ▸ isOpen_ball, fun _ _ =>
      (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)⟩
  · exact fun z hz => diskNumerator_ne_zero (norm_lt_one_of_mem ha) (norm_lt_one_of_mem hz).le

private theorem diskGreen_eq_sub {a z : ℂ} (ha : a ∈ unitDisk)
    (hz : ‖z‖ ≤ 1) (hne : z ≠ a) :
    diskGreen a z = Real.log ‖1 - conj a * z‖ - Real.log ‖z - a‖ := by
  unfold diskGreen GreenSpec.diskGreen
  rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr
    (diskNumerator_ne_zero (norm_lt_one_of_mem ha) hz)) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))]

theorem diskGreenPole : HarmonicSpec.diskGreenPole := by
  intro a ha
  have hOpen : IsOpen unitDisk := unitDisk_eq ▸ isOpen_ball
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hOpen a ha
  refine ⟨r, hr, hsub, _, HarmonicRemovable.harmonicOn_mono
    (diskNumerator_harmonic ha) isOpen_ball hsub, ?_⟩
  intro z hz
  change _ = diskGreen a z + Real.log ‖z - a‖
  rw [diskGreen_eq_sub ha (norm_lt_one_of_mem (hsub hz.1)).le hz.2]
  ring

theorem diskGreenHarmonic : HarmonicSpec.diskGreenHarmonic := by
  intro a ha
  have hOpen : IsOpen (unitDisk \ {a}) := (unitDisk_eq ▸ isOpen_ball).sdiff isClosed_singleton
  have hlog : HarmonicOn (unitDisk \ {a}) (fun z => Real.log ‖z - a‖) :=
    (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hOpen).mpr
      (fun z hz => HarmonicRemovable.harmonicAt_log_norm a z hz.2)
  apply HarmonicRemovable.harmonicOn_congr
    (HarmonicRemovable.harmonicOn_sub
      (HarmonicRemovable.harmonicOn_mono (diskNumerator_harmonic ha) hOpen sdiff_subset) hlog)
  intro z hz
  exact (diskGreen_eq_sub ha (norm_lt_one_of_mem hz.1).le hz.2).symm

private theorem diskNormIdentity (a z : ℂ) :
    ‖1 - conj a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

theorem diskGreenPositive : HarmonicSpec.diskGreenPositive := by
  intro a ha z hz
  have han := norm_lt_one_of_mem ha
  have hzn := norm_lt_one_of_mem hz.1
  have hproduct : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    apply mul_pos <;> nlinarith [norm_nonneg a, norm_nonneg z]
  have hnorm : ‖z - a‖ < ‖1 - conj a * z‖ := by
    by_contra! h
    nlinarith [diskNormIdentity a z, norm_nonneg (z - a), norm_nonneg (1 - conj a * z)]
  have hden : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)
  change 0 < diskGreen a z
  rw [diskGreen_eq_sub ha hzn.le hz.2]
  exact sub_pos.mpr (Real.log_lt_log hden hnorm)


section Logarithm

open ExpandedFA.Distributions ExpandedFA.PartIV.LaplaceFundamental
open TopologicalSpace
open scoped Laplacian

private def realCoordinates : Domain 2 ≃L[ℝ] ℂ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.trans
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

private theorem realCoordinates_preserving :
    MeasurePreserving realCoordinates volume volume :=
  Complex.orthonormalBasisOneI.measurePreserving_repr_symm.comp
    (PiLp.volume_preserving_toLp (ι := Fin 2))

private theorem realCoordinates_norm (x : Domain 2) :
    ‖realCoordinates x‖ = euclideanRadius x :=
  Complex.orthonormalBasisOneI.repr.symm.norm_map _

private theorem realCoordinates_vector (i : Fin 2) :
    realCoordinates (coordinateVector i) = Complex.orthonormalBasisOneI i := by
  change Complex.orthonormalBasisOneI.repr.symm (WithLp.toLp 2 (Pi.single i 1)) = _
  rw [← OrthonormalBasis.repr_symm_single]
  congr

private theorem partialFunction_pair (f : Domain 2 → ℝ) (hf : ContDiff ℝ 2 f) (i : Fin 2) (x : Domain 2) :
    partialFunction [i, i] f x =
      iteratedFDeriv ℝ 2 f x (fun _ => coordinateVector i) := by
  rw [iteratedFDeriv_two_apply]
  simp only [partialFunction]
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  rw [fderiv_clm_apply (hdf.differentiable (by norm_num) x) (differentiableAt_const _)]
  simp

private theorem laplacian_realCoordinates {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (a : ℂ) (ψ : Tests ℝ (⊤ : Opens (Domain 2)))
    (hψ : (ψ : Domain 2 → ℝ) = (fun z => φ (z + a)) ∘ realCoordinates)
    (x : Domain 2) :
    testLaplacian ψ x = coordinateLaplacian φ (realCoordinates x + a) := by
  have h2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hshift : ContDiff ℝ 2 (fun z => φ (z + a)) :=
    h2.comp (contDiff_id.add contDiff_const)
  rw [testLaplacian_apply, HarmonicFoundation.coordinateLaplacian_eq_laplacian _ _
    h2.contDiffAt, laplacian_eq_iteratedFDeriv_orthonormalBasis _ Complex.orthonormalBasisOneI]
  apply Finset.sum_congr rfl
  intro i _
  rw [partialFunction_pair _ (ψ.contDiff.of_le (by simp)), hψ]
  change iteratedFDeriv ℝ 2 ((fun z => φ (z + a)) ∘ realCoordinates.toContinuousLinearMap)
    x _ = _
  rw [realCoordinates.toContinuousLinearMap.iteratedFDeriv_comp_right hshift x le_rfl]
  change iteratedFDeriv ℝ 2 (fun z => φ (z + a)) (realCoordinates x)
    (fun _ => realCoordinates (coordinateVector i)) = _
  rw [iteratedFDeriv_comp_add_right]
  simp only [realCoordinates_vector]
  congr 1
  ext j
  fin_cases j <;> rfl

private theorem locallyIntegrable_log (a : ℂ) :
    LocallyIntegrable (fun z : ℂ => Real.log ‖z - a‖) planeArea := by
  have hpres := (measurePreserving_add_right (volume : Measure ℂ) a).comp
    realCoordinates_preserving
  let e : Domain 2 ≃ₜ ℂ :=
    realCoordinates.toHomeomorph.trans (Homeomorph.addRight a)
  have hmap : Measure.map e (volume : Measure (Domain 2)) = planeArea := hpres.map_eq
  rw [← hmap, locallyIntegrable_map_homeomorph]
  change LocallyIntegrable (fun x => Real.log ‖realCoordinates x + a - a‖) volume
  simpa only [add_sub_cancel_right, realCoordinates_norm] using
    (locallyIntegrable_radius_log (d := 2) le_rfl)

theorem logarithmicNormalization : HarmonicSpec.logarithmicNormalization := by
  classical
  intro a
  refine ⟨(locallyIntegrable_log a).neg.locallyIntegrableOn _, ?_⟩
  intro φ hφ hcompact _
  let e : Domain 2 ≃ₜ ℂ :=
    realCoordinates.toHomeomorph.trans (Homeomorph.addRight a)
  let ψ : Tests ℝ (⊤ : Opens (Domain 2)) :=
    ⟨φ ∘ e, hφ.comp ((realCoordinates.contDiff).add contDiff_const),
      hcompact.comp_isClosedEmbedding e.isClosedEmbedding, subset_univ _⟩
  have hψ : (ψ : Domain 2 → ℝ) = (fun z => φ (z + a)) ∘ realCoordinates := rfl
  have hpair := pairing_identity ℝ 2 (by omega) ψ
  have he : MeasurePreserving e volume (volume : Measure ℂ) :=
    (measurePreserving_add_right (volume : Measure ℂ) a).comp realCoordinates_preserving
  let f : ℂ → ℝ := fun z => Real.log ‖z - a‖ * coordinateLaplacian φ z
  have hchange := he.integral_comp e.measurableEmbedding f
  have hintegrand (y : Domain 2) :
      f (e y) = (2 * Real.pi) * (scalarKernel ℝ 2 y * testLaplacian ψ y) := by
    change Real.log ‖realCoordinates y + a - a‖ *
      coordinateLaplacian φ (realCoordinates y + a) = _
    rw [add_sub_cancel_right, realCoordinates_norm, laplacian_realCoordinates hφ a ψ hψ]
    simp only [scalarKernel, Algebra.algebraMap_self_apply, kernel, Nat.reduceEqDiff,
      ite_false, ite_true]
    have hpi := Real.pi_pos
    field_simp
  have hzero : ψ 0 = φ a := by change φ (realCoordinates 0 + a) = φ a; simp
  change -(∫ z in univ, -Real.log ‖z - a‖ * coordinateLaplacian φ z) = _
  simp only [mem_univ, ite_true, Measure.restrict_univ, neg_mul, integral_neg, neg_neg]
  change ∫ z, f z = _
  rw [← hchange]
  simp_rw [hintegrand]
  rw [integral_const_mul, hpair, hzero]

end Logarithm

theorem diskGreenBoundary : HarmonicSpec.diskGreenBoundary := by
  intro a ha ε hε
  have ha' := norm_lt_one_of_mem ha
  let d := (1 - ‖a‖) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  let δ := min d (ε * d ^ 2 / 2)
  have hδ : 0 < δ := lt_min hd (by positivity)
  have hδd : δ ≤ d := min_le_left _ _
  have hδε : δ ≤ ε * d ^ 2 / 2 := min_le_right _ _
  refine ⟨1 - δ, ?_, by linarith, ?_⟩
  · dsimp [d] at hδd
    linarith [norm_nonneg a]
  intro z hz hz'
  have hzn := norm_lt_one_of_mem hz
  have hden : d < ‖z - a‖ := by
    have ht : ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by simpa using norm_add_le (z - a) a
    dsimp [d] at *
    linarith
  have hne : z ≠ a := fun h => by simp [h] at hden; linarith
  have hpos := diskGreenPositive a ha z ⟨hz, hne⟩
  change |diskGreen a z| < ε
  rw [abs_of_pos hpos]
  let q := ‖(1 - conj a * z) / (z - a)‖
  have hq : 0 < q := norm_pos_iff.mpr
    (div_ne_zero (diskNumerator_ne_zero ha' hzn.le) (sub_ne_zero.mpr hne))
  have hlog : 2 * diskGreen a z ≤ q ^ 2 - 1 := by
    change 2 * Real.log q ≤ _
    have hh := Real.log_le_sub_one_of_pos (pow_pos hq 2)
    rw [Real.log_pow] at hh
    simpa using hh
  have hsmall : (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) < 2 * δ := by
    have h₁ : 1 - ‖z‖ ^ 2 < 2 * δ := by
      nlinarith [sq_nonneg (1 - ‖z‖)]
    have h₂ : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    exact (mul_le_of_le_one_left h₂ (by nlinarith [sq_nonneg ‖a‖])).trans_lt h₁
  have hquot : q ^ 2 - 1 =
      ((1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2)) / ‖z - a‖ ^ 2 := by
    dsimp [q]
    rw [norm_div, div_pow, ← diskNormIdentity]
    field_simp [ne_of_gt (hd.trans hden)]
  rw [hquot] at hlog
  have hεbound : ((1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2)) / ‖z - a‖ ^ 2 < ε := by
    apply (div_lt_iff₀ (pow_pos (hd.trans hden) 2)).mpr
    have hden' : d ^ 2 ≤ ‖z - a‖ ^ 2 := by nlinarith
    calc
      _ < 2 * δ := hsmall
      _ ≤ ε * d ^ 2 := by linarith
      _ ≤ ε * ‖z - a‖ ^ 2 := mul_le_mul_of_nonneg_left hden' hε.le
  linarith


section WeakHarmonic

open scoped Laplacian

private def directional (v : ℂ) (f : ℂ → ℝ) : ℂ → ℝ :=
  fun z => fderiv ℝ f z v

private theorem directional_smooth {v : ℂ} {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (directional v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem directional_support (v : ℂ) (f : ℂ → ℝ) :
    tsupport (directional v f) ⊆ tsupport f := tsupport_fderiv_apply_subset ℝ v

private theorem laplacian_directional {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    coordinateLaplacian f = fun z =>
      directional 1 (directional 1 f) z + directional Complex.I (directional Complex.I f) z := by
  have hdiff := hf.differentiable (by simp)
  have hX : partialX f = directional 1 f :=
    funext fun z => partialX_eq f z (hdiff z)
  have hY : partialY f = directional Complex.I f :=
    funext fun z => partialY_eq f z (hdiff z)
  funext z
  unfold coordinateLaplacian
  rw [hX, hY, partialX_eq _ _ ((directional_smooth hf).differentiable (by simp) z),
    partialY_eq _ _ ((directional_smooth hf).differentiable (by simp) z)]
  rfl

private theorem laplacian_zero_off_support {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {z : ℂ} (hz : z ∉ tsupport φ) : coordinateLaplacian φ z = 0 := by
  rw [laplacian_directional hφ]
  change fderiv ℝ (directional 1 φ) z 1 +
    fderiv ℝ (directional Complex.I φ) z Complex.I = 0
  rw [fderiv_of_notMem_tsupport ℝ (fun h => hz (directional_support 1 φ h)),
    fderiv_of_notMem_tsupport ℝ (fun h => hz (directional_support Complex.I φ h))]
  simp

private theorem integral_laplacian_transfer {f φ : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ∫ z, f z * coordinateLaplacian φ z ∂planeArea =
      ∫ z, coordinateLaplacian f z * φ z ∂planeArea := by
  let : IsFiniteMeasureOnCompacts planeArea := inferInstanceAs
    (IsFiniteMeasureOnCompacts (volume : Measure ℂ))
  let : Measure.IsAddHaarMeasure planeArea := inferInstanceAs
    (Measure.IsAddHaarMeasure (volume : Measure ℂ))
  have hcompact {g : ℂ → ℝ} {v : ℂ} (hg : HasCompactSupport g) :
      HasCompactSupport (directional v g) :=
    hg.of_isClosed_subset (isClosed_tsupport _) (directional_support v g)
  have hi {g ψ : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hψ : ContDiff ℝ ∞ ψ)
      (hs : HasCompactSupport ψ) :
      Integrable (fun z => g z * ψ z) planeArea :=
    (hg.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hs.mul_left
  have hib (v : ℂ) {g ψ : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hψ : ContDiff ℝ ∞ ψ)
      (hs : HasCompactSupport ψ) :
      ∫ z, g z * directional v ψ z ∂planeArea =
        - ∫ z, directional v g z * ψ z ∂planeArea :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (hi (directional_smooth hg) hψ hs)
      (hi hg (directional_smooth hψ) (hcompact hs)) (hi hg hψ hs)
      (fun z _ => hg.differentiable (by simp) z) (fun z _ => hψ.differentiable (by simp) z)
  have hsecond (v : ℂ) :
      ∫ z, f z * directional v (directional v φ) z ∂planeArea =
        ∫ z, directional v (directional v f) z * φ z ∂planeArea := by
    rw [hib v hf (directional_smooth hφ) (hcompact hk),
      hib v (directional_smooth hf) hφ hk, neg_neg]
  rw [laplacian_directional hφ, laplacian_directional hf]
  simp only [mul_add, add_mul]
  rw [integral_add
      (hi hf (directional_smooth (directional_smooth hφ)) (hcompact (hcompact hk)))
      (hi hf (directional_smooth (directional_smooth hφ)) (hcompact (hcompact hk))),
    integral_add (hi (directional_smooth (directional_smooth hf)) hφ hk)
      (hi (directional_smooth (directional_smooth hf)) hφ hk),
    hsecond 1, hsecond Complex.I]

private theorem laplacian_congr_nhds {u v : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) (h : u =ᶠ[𝓝 z] v) :
    coordinateLaplacian u z = coordinateLaplacian v z := by
  rw [HarmonicFoundation.coordinateLaplacian_eq_laplacian _ _ hu,
    HarmonicFoundation.coordinateLaplacian_eq_laplacian _ _
      (hu.congr_of_eventuallyEq h.symm)]
  simp only [laplacian_eq_iteratedFDeriv_complexPlane]
  exact congrArg (fun A => A ![1, 1] + A ![Complex.I, Complex.I])
    (h.iteratedFDeriv ℝ 2).self_of_nhds

private theorem harmonic_distribution {U : Set ℂ} {u : ℂ → ℝ} (hu : HarmonicOn U u)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ U) :
    ∫ z in U, u z * coordinateLaplacian φ z ∂planeArea = 0 := by
  obtain ⟨V, hVo, hKV, hVU⟩ := normal_exists_closure_subset
    (isClosed_tsupport φ) hu.1 hsub
  obtain ⟨W, hWo, hVW, hWU⟩ := normal_exists_closure_subset isClosed_closure hu.1 hVU
  obtain ⟨χ, hχ, _, hsχ, hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) hWo isClosed_closure hVW
  let f : ℂ → ℝ := χ * u
  have hfu {z : ℂ} (hz : z ∈ V) : f =ᶠ[𝓝 z] u := by
    filter_upwards [hVo.mem_nhds hz] with w hw
    change χ w * u w = u w
    rw [(hone w).mp (subset_closure hw), one_mul]
  have hfs : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact hχ.contDiffAt.mul
        ((LocalConjugateRegularity.harmonic_smooth U u hu).contDiffAt (hu.1.mem_nhds hz))
    · have hz' : z ∉ tsupport χ := by
        change z ∉ closure (Function.support χ)
        rw [hsχ]
        exact fun h => hz (hWU h)
      exact contDiffAt_const.congr_of_eventuallyEq (f := fun _ : ℂ => (0 : ℝ)) (by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz'] with w hw
        have hχw := image_eq_zero_of_notMem_tsupport hw
        change χ w * u w = 0
        rw [hχw, zero_mul])
  calc
    _ = ∫ z in U, f z * coordinateLaplacian φ z ∂planeArea := by
      apply setIntegral_congr_fun hu.1.measurableSet
      intro z _
      change u z * coordinateLaplacian φ z = f z * coordinateLaplacian φ z
      by_cases hz : z ∈ tsupport φ
      · rw [(hfu (hKV hz)).self_of_nhds]
      · rw [laplacian_zero_off_support hφ hz, mul_zero, mul_zero]
    _ = ∫ z, f z * coordinateLaplacian φ z ∂planeArea :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
        rw [laplacian_zero_off_support hφ (fun h => hz (hsub h)), mul_zero])
    _ = ∫ z, coordinateLaplacian f z * φ z ∂planeArea :=
      integral_laplacian_transfer hfs hφ hk
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [] with z
      change coordinateLaplacian f z * φ z = 0
      by_cases hz : z ∈ tsupport φ
      · rw [laplacian_congr_nhds (hfs.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
          (hfu (hKV hz)), hu.2.2 z (hsub hz), zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

end WeakHarmonic

private theorem harmonicAt_of_mem {U : Set ℂ} {f : ℂ → ℝ} (hf : HarmonicOn U f)
    {z : ℂ} (hz : z ∈ U) : HarmonicAt f z :=
  (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd U f hf.1).mp hf z hz

private theorem harmonic_continuousOn {U : Set ℂ} {f : ℂ → ℝ} (hf : HarmonicOn U f) :
    ContinuousOn f U := fun _ hz => (harmonicAt_of_mem hf hz).1.continuousAt.continuousWithinAt

private theorem harmonic_on_of_local {U : Set ℂ} {u : ℂ → ℝ} (hU : IsOpen U)
    (h : ∀ z ∈ U, ∃ V : Set ℂ, z ∈ V ∧ HarmonicOn V u) : HarmonicOn U u := by
  apply (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hU).mpr
  intro z hz
  obtain ⟨V, hzV, hV⟩ := h z hz
  exact harmonicAt_of_mem hV hzV

private theorem normalizedCorrection {U : Set ℂ} {a : ℂ} {u : ℂ → ℝ}
    (hU : IsOpen U) (hu : HarmonicOn (U \ {a}) u) (hp : HasNormalizedLogPole U a u) :
    ∃ v : ℂ → ℝ, HarmonicOn U v ∧
      EqOn v (fun z => u z + Real.log ‖z - a‖) (U \ {a}) := by
  classical
  obtain ⟨r, hr, hsub, w, hw, heq⟩ := hp
  let v := fun z => if z = a then w a else u z + Real.log ‖z - a‖
  have hv : EqOn v (fun z => u z + Real.log ‖z - a‖) (U \ {a}) :=
    fun z hz => ite_eq_right (show z ≠ a from hz.2)
  refine ⟨v, harmonic_on_of_local hU ?_, hv⟩
  intro z hz
  by_cases hza : z = a
  · subst z
    refine ⟨ball a r, mem_ball_self hr, HarmonicRemovable.harmonicOn_congr hw ?_⟩
    intro y hy
    by_cases hya : y = a
    · subst y; simp [v]
    · exact (heq ⟨hy, hya⟩).trans (ite_eq_right hya).symm
  · have hlu : HarmonicOn (U \ {a}) (fun y => -Real.log ‖y - a‖) :=
      (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hu.1).mpr fun y hy =>
        (HarmonicRemovable.harmonicAt_log_norm a y hy.2).neg
    refine ⟨U \ {a}, ⟨hz, hza⟩, HarmonicRemovable.harmonicOn_congr
      (HarmonicRemovable.harmonicOn_sub hu hlu) ?_⟩
    intro y hy
    exact (sub_neg_eq_add _ _).trans (hv hy).symm

private theorem locallyIntegrable_harmonic {U : Set ℂ} {u : ℂ → ℝ} (hu : HarmonicOn U u) :
    LocallyIntegrableOn u U planeArea := by
  change LocallyIntegrableOn u U volume
  exact (harmonic_continuousOn hu).locallyIntegrableOn hu.1.measurableSet

private theorem normalized_distribution {U : Set ℂ} {a : ℂ} {u : ℂ → ℝ}
    (hU : IsOpen U) (ha : a ∈ U) (hu : HarmonicOn (U \ {a}) u)
    (hp : HasNormalizedLogPole U a u) : HasPlaneGreenLaplacian U a u := by
  classical
  obtain ⟨v, hv, heq⟩ := normalizedCorrection hU hu hp
  let L : ℂ → ℝ := fun z => -Real.log ‖z - a‖
  have hL : LocallyIntegrable L planeArea := (locallyIntegrable_log a).neg
  have hne : ∀ᵐ z ∂planeArea, z ≠ a := by
    change ∀ᵐ z ∂(volume : Measure ℂ), z ∉ ({a} : Set ℂ)
    exact ae_iff.mpr (by simp)
  have hae : u =ᵐ[planeArea.restrict U] (fun z => v z + L z) := by
    filter_upwards [ae_restrict_mem hU.measurableSet, ae_restrict_of_ae hne] with z hzU hz
    change u z = v z + (-Real.log ‖z - a‖)
    rw [heq ⟨hzU, hz⟩]
    ring
  refine ⟨((locallyIntegrable_harmonic hv).add (hL.locallyIntegrableOn U)).congr hae.symm, ?_⟩
  intro φ hφ hK hsub
  have hc : Continuous (coordinateLaplacian φ) := by
    rw [laplacian_directional hφ]
    exact (directional_smooth (directional_smooth hφ)).continuous.add
      (directional_smooth (directional_smooth hφ)).continuous
  have hs : HasCompactSupport (coordinateLaplacian φ) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun _ h => by_contra fun hn => h (laplacian_zero_off_support hφ hn)) (isClosed_tsupport _))
  have hiL : Integrable (fun z => L z * coordinateLaplacian φ z) planeArea :=
    hL.integrable_smul_right_of_hasCompactSupport hc hs
  have hiv : IntegrableOn (fun z => v z * coordinateLaplacian φ z) U planeArea := by
    let K := tsupport φ
    have hvK := (locallyIntegrable_harmonic hv).integrableOn_compact_subset hsub hK
    have hh := hvK.smul_of_top_right
      ((hc.memLp_top_of_hasCompactSupport hs planeArea).restrict K)
    have hg : Integrable (K.indicator (fun z => v z * coordinateLaplacian φ z)) planeArea :=
      (integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr (by
        change IntegrableOn _ K planeArea
        exact (show IntegrableOn (fun z => coordinateLaplacian φ z * v z) K planeArea from hh).congr
          (Filter.Eventually.of_forall fun z => mul_comm _ _))
    exact hg.integrableOn.congr (Filter.Eventually.of_forall fun z => by
      by_cases hz : z ∈ K
      · exact indicator_of_mem hz _
      · rw [indicator_of_notMem hz]
        change 0 = v z * coordinateLaplacian φ z
        rw [laplacian_zero_off_support hφ hz, mul_zero])
  have hlog := (logarithmicNormalization a).2 φ hφ hK (subset_univ _)
  have hglobal : ∫ z in U, L z * coordinateLaplacian φ z ∂planeArea =
      ∫ z in univ, L z * coordinateLaplacian φ z ∂planeArea := by
    rw [Measure.restrict_univ]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      rw [laplacian_zero_off_support hφ (fun h => hz (hsub h)), mul_zero])
  rw [integral_congr_ae (hae.mono (fun z hz => congrArg (· * coordinateLaplacian φ z) hz))]
  simp only [add_mul]
  rw [integral_add hiv hiL.integrableOn, harmonic_distribution hv hφ hK hsub, zero_add, hglobal]
  simpa [ha, L] using hlog

private theorem open_component_compl {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {U : Set X} (hU : IsOpen U) {a : X} :
    IsOpen (U \ connectedComponentIn U a) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  refine Filter.mem_of_superset (hU.connectedComponentIn.mem_nhds
    (mem_connectedComponentIn hx.1)) ?_
  intro y hy
  refine ⟨connectedComponentIn_subset _ _ hy, ?_⟩
  intro hya
  exact hx.2 (connectedComponentIn_eq hya ▸
    (connectedComponentIn_eq hy ▸ mem_connectedComponentIn hx.1))

theorem planeGreenLaplacian : HarmonicSpec.planeGreenLaplacian := by
  intro U a h
  have hall : HasPlaneGreen U a := h
  obtain ⟨hU, ha, _⟩ := h
  let C := connectedComponentIn U a
  have hC := hU.connectedComponentIn (x := a)
  have hh := (planeGreen_isLeast hall).1
  have hp : HasNormalizedLogPole U a (planeGreen U a) := by
    obtain ⟨r, hr, hsub, v, hv, heq⟩ := hh.2.1
    exact ⟨r, hr, hsub.trans (connectedComponentIn_subset U a), v, hv, heq⟩
  refine normalized_distribution hU ha (harmonic_on_of_local (hU.sdiff isClosed_singleton) ?_) hp
  intro z hz
  by_cases hzC : z ∈ C
  · exact ⟨C \ {a}, ⟨hzC, hz.2⟩, hh.1⟩
  · have ho := open_component_compl hU (a := a)
    refine ⟨U \ C, ⟨hz.1, hzC⟩, HarmonicRemovable.harmonicOn_congr (u := fun _ => 0) ?_ ?_⟩
    · exact (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ ho).mpr
        (harmonicOnNhd_const 0)
    · exact fun y hy => (planeGreen_eq_zero (fun hmem => hy.2 hmem.1)).symm


private theorem diskGreen_least {a : ℂ} (ha : a ∈ unitDisk) :
    IsLeastPositiveGreen unitDisk a (diskGreen a) := by
  classical
  have hH := diskGreenHarmonic a ha
  have hp := diskGreenPole a ha
  refine ⟨⟨hH, hp, diskGreenPositive a ha⟩, ?_⟩
  intro v hv z hz
  have hOpen : IsOpen unitDisk := unitDisk_eq ▸ isOpen_ball
  obtain ⟨g₁, hg₁, heq₁⟩ := normalizedCorrection hOpen hH hp
  obtain ⟨g₂, hg₂, heq₂⟩ := normalizedCorrection hOpen hv.1 hv.2.1
  have hg := HarmonicRemovable.harmonicOn_sub hg₁ hg₂
  have heq : EqOn (fun y => g₁ y - g₂ y) (fun y => diskGreen a y - v y)
      (unitDisk \ {a}) := by
    intro y hy
    dsimp only
    rw [heq₁ hy, heq₂ hy]
    ring
  have hlim : BoundaryLimsupLE unitDisk (fun y => g₁ y - g₂ y) 0 := by
    intro ξ hξ ε hε
    have hξn : ‖ξ‖ = 1 := by
      rw [unitDisk_eq, frontier_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)] at hξ
      simpa [mem_sphere, dist_zero_right] using hξ
    obtain ⟨r, _, hr, hbound⟩ := diskGreenBoundary a ha ε hε
    let s := max r ‖a‖
    have hs : s < 1 := max_lt hr (norm_lt_one_of_mem ha)
    refine ⟨1 - s, by linarith, ?_⟩
    intro y hy hyξ
    have hyn : s < ‖y‖ := by
      have hh := norm_add_le y (ξ - y)
      rw [show y + (ξ - y) = ξ by abel, ← dist_eq_norm, dist_comm ξ y, hξn] at hh
      linarith
    have hya : y ≠ a := fun he => absurd (he ▸ hyn) (not_lt.mpr (le_max_right _ _))
    rw [heq ⟨hy, hya⟩, zero_add]
    have h₁ := hbound y hy ((le_max_left _ _).trans_lt hyn)
    have h₂ := hv.2.2 y ⟨hy, hya⟩
    linarith [le_abs_self (diskGreen a y)]
  have hle := BoundaryMaximum.harmonic_boundary_maximum _ _ 0
    (unitDisk_eq ▸ isBounded_ball) hg hlim z hz.1
  have hval : g₁ z - g₂ z = diskGreen a z - v z := heq hz
  rw [hval] at hle
  exact sub_nonpos.mp hle

theorem diskGreenInvariant : HarmonicSpec.diskGreenInvariant := by
  intro F hF a ha z hz
  have hD : D12Complex.IsDomain unitDisk := by
    rw [unitDisk_eq]
    exact ⟨⟨0, mem_ball_self (by norm_num)⟩, isOpen_ball,
      (convex_ball (0 : ℂ) 1).isPreconnected⟩
  have hb : Bornology.IsBounded unitDisk := unitDisk_eq ▸ isBounded_ball
  have hc := GreenConformalInvariance.canonical_green_conformal _ _ F hD hb hD hb hF a ha z hz
  obtain ⟨G, hFG⟩ := hF
  have hFa := hFG.2.2.1 ha
  have hFz : F z ∈ unitDisk \ {F a} := by
    refine ⟨hFG.2.2.1 hz.1, fun he => hz.2 ?_⟩
    change z = a
    simpa only [hFG.2.2.2.2.1 hz.1, hFG.2.2.2.2.1 ha] using congrArg G he
  have heq {w : ℂ} (hw : w ∈ unitDisk) :
      EqOn (D12Complex.canonicalGreen unitDisk w) (diskGreen w) (unitDisk \ {w}) :=
    CanonicalGreen.least_green_unique _ _ _ _
      (CanonicalGreen.canonical_green _ _ hD hb hw) (diskGreen_least hw)
  change D12Complex.canonicalGreen unitDisk (F a) (F z) =
    D12Complex.canonicalGreen unitDisk a z at hc
  rwa [heq hFa hFz, heq ha hz] at hc

private theorem chartRegion_mono (c : SphereCoordinate) {U V : Set S} (h : U ⊆ V) :
    sphereChartRegion c U ⊆ sphereChartRegion c V := fun _ hz => ⟨hz.1, h hz.2⟩

private theorem chartRegion_puncture (c : SphereCoordinate) (U : Set S) (a : S)
    (ha : a ∈ (sphereCoordinate c).source) :
    sphereChartRegion c (U \ {a}) = sphereChartRegion c U \ {sphereCoordinate c a} := by
  ext z
  constructor
  · intro hz
    exact ⟨⟨hz.1, hz.2.1⟩, fun he => hz.2.2 (by
      change (sphereCoordinate c).symm z = a
      rw [show z = sphereCoordinate c a from he, (sphereCoordinate c).left_inv ha])⟩
  · intro hz
    exact ⟨hz.1.1, hz.1.2, fun he => hz.2 (by
      change z = sphereCoordinate c a
      rw [← (sphereCoordinate c).right_inv hz.1.1, show (sphereCoordinate c).symm z = a from he])⟩

private theorem chartRegion_omit_pole (c : SphereCoordinate) (U : Set S) (a : S)
    (ha : a ∉ (sphereCoordinate c).source) :
    sphereChartRegion c (U \ {a}) = sphereChartRegion c U := by
  ext z
  exact ⟨fun hz => ⟨hz.1, hz.2.1⟩, fun hz =>
    ⟨hz.1, hz.2, fun he => ha (by
      rw [← show (sphereCoordinate c).symm z = a from he]
      exact (sphereCoordinate c).map_target hz.1)⟩⟩

private theorem chartTransitionPair (c d : SphereCoordinate) (U : Set S) (hU : IsOpen U) :
    let V := U ∩ (sphereCoordinate c).source ∩ (sphereCoordinate d).source
    BiholomorphicPair (sphereChartRegion c V) (sphereChartRegion d V)
      (sphereCoordinate d ∘ (sphereCoordinate c).symm)
      (sphereCoordinate c ∘ (sphereCoordinate d).symm) := by
  intro V
  have hV : IsOpen V := (hU.inter (coordinate_open c)).inter (coordinate_open d)
  have hh {c d : SphereCoordinate} {z : ℂ}
      (hz : z ∈ (sphereCoordinate c).target)
      (hd : (sphereCoordinate c).symm z ∈ (sphereCoordinate d).source) :
      DifferentiableAt ℂ (sphereCoordinate d ∘ (sphereCoordinate c).symm) z := by
    have h := sphereCoordinate_transition c d ((sphereCoordinate c).symm z)
      ((sphereCoordinate c).map_target hz) hd
    rw [(sphereCoordinate c).right_inv hz] at h
    exact h.differentiableAt
  have hmap {c d : SphereCoordinate} {z : ℂ}
      (hz : z ∈ sphereChartRegion c V)
      (hd : (sphereCoordinate c).symm z ∈ (sphereCoordinate d).source) :
      (sphereCoordinate d ∘ (sphereCoordinate c).symm) z ∈ sphereChartRegion d V :=
    chart_mem hz.2 hd
  have hinv {c d : SphereCoordinate} {z : ℂ}
      (hz : z ∈ (sphereCoordinate c).target)
      (hd : (sphereCoordinate c).symm z ∈ (sphereCoordinate d).source) :
      (sphereCoordinate c ∘ (sphereCoordinate d).symm)
        ((sphereCoordinate d ∘ (sphereCoordinate c).symm) z) = z := by
    simp only [Function.comp_apply, (sphereCoordinate d).left_inv hd,
      (sphereCoordinate c).right_inv hz]
  exact ⟨⟨chartRegionOpen V hV c, fun _ hz => hh hz.1 hz.2.2⟩,
    ⟨chartRegionOpen V hV d, fun _ hz => hh hz.1 hz.2.1.2⟩,
    fun _ hz => hmap hz hz.2.2, fun _ hz => hmap hz hz.2.1.2,
    fun _ hz => hinv hz.1 hz.2.2, fun _ hz => hinv hz.1 hz.2.1.2⟩

private theorem restrict_pole {U V : Set ℂ} {a : ℂ} {u : ℂ → ℝ}
    (hp : HasNormalizedLogPole U a u) (hV : IsOpen V) (ha : a ∈ V) :
    HasNormalizedLogPole V a u := by
  obtain ⟨r, hr, _, w, hw, heq⟩ := hp
  obtain ⟨s, hs, hss⟩ := Metric.isOpen_iff.mp (hV.inter isOpen_ball) a ⟨ha, mem_ball_self hr⟩
  exact ⟨s, hs, fun z hz => (hss hz).1, w,
    HarmonicRemovable.harmonicOn_mono hw isOpen_ball (fun z hz => (hss hz).2),
    fun z hz => heq ⟨(hss hz.1).2, hz.2⟩⟩

private theorem spherePoleInChart {U : Set S} {a : S} {u : S → ℝ}
    (hU : IsOpen U) (ha : a ∈ U) (hp : HasSphereLogPole U a u)
    {c : SphereCoordinate} (hc : a ∈ (sphereCoordinate c).source) :
    HasNormalizedLogPole (sphereChartRegion c U) (sphereCoordinate c a)
      (u ∘ (sphereCoordinate c).symm) := by
  obtain ⟨d, hd, hpd⟩ := hp
  let V := U ∩ (sphereCoordinate c).source ∩ (sphereCoordinate d).source
  have haV : a ∈ V := ⟨⟨ha, hc⟩, hd⟩
  have hVo : IsOpen V := (hU.inter (coordinate_open c)).inter (coordinate_open d)
  have hVU : V ⊆ U := fun _ h => h.1.1
  have hpair := chartTransitionPair c d U hU
  have hpc := chart_mem haV hc
  have hpd' := restrict_pole hpd (chartRegionOpen V hVo d) (chart_mem haV hd)
  let F : ℂ → ℂ := sphereCoordinate d ∘ (sphereCoordinate c).symm
  have hcoord : F (sphereCoordinate c a) = sphereCoordinate d a := by
    exact congrArg (sphereCoordinate d) ((sphereCoordinate c).left_inv hc)
  obtain ⟨W, q, haW, hWV, hq, hn, hfactor⟩ := biholomorphic_local_factor hpair hpc
  rw [← hcoord] at hpd'
  obtain ⟨r, hr, hsub, H, hH, heq⟩ :=
    GreenConformal.normalized_pole_pullback_of_factorization hpair hpc haW hWV hq hn hfactor hpd'
  refine ⟨r, hr, hsub.trans (chartRegion_mono c hVU), H, hH, ?_⟩
  intro z hz
  have hloc : (sphereCoordinate c).symm z ∈ V := (hsub hz.1).2
  have hval := (sphereCoordinate d).left_inv hloc.2
  simpa only [Function.comp_apply, F, hval] using heq hz

private theorem chart_nhds {p : S} {c : SphereCoordinate}
    (hc : p ∈ (sphereCoordinate c).source) {V : Set ℂ}
    (hV : V ∈ 𝓝 (sphereCoordinate c p)) :
    (sphereCoordinate c).symm '' V ∈ 𝓝 p := by
  filter_upwards [(coordinate_open c).mem_nhds hc, coordinate_continuousAt c p hc hV] with q hq hqV
  exact ⟨sphereCoordinate c q, hqV, (sphereCoordinate c).left_inv hq⟩

private theorem sphere_locallyConnected : LocallyConnectedSpace S := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro p U hp
  obtain ⟨V, hVU, hVo, hpV⟩ := _root_.mem_nhds_iff.mp hp
  obtain ⟨c, hc⟩ := coordinate_exists p
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (chartRegionOpen V hVo c) _ (chart_mem hpV hc)
  refine ⟨(sphereCoordinate c).symm '' ball (sphereCoordinate c p) r,
    chart_nhds hc (ball_mem_nhds _ hr),
    (convex_ball _ _).isPreconnected.image _ (coordinate_inverse_continuous c).continuousOn,
    ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hVU (hsub hz).2

theorem sphereGreenLaplacian : HarmonicSpec.sphereGreenLaplacian := by
  classical
  intro U a h
  let : LocallyConnectedSpace S := sphere_locallyConnected
  have hU := h.1
  have ha := h.2.1
  let C := connectedComponentIn U a
  have hC : IsOpen C := hU.connectedComponentIn
  have haC : a ∈ C := mem_connectedComponentIn ha
  have hleast := sphereGreen_isLeast h
  have hCp : SphereHarmonicOn (C \ {a}) (sphereGreen U a) := hleast.1.2.2.1
  have hp : HasSphereLogPole C a (sphereGreen U a) := hleast.1.2.2.2.1
  have hh : SphereHarmonicOn (U \ {a}) (sphereGreen U a) := by
    refine ⟨hU.sdiff isClosed_singleton, fun c => harmonic_on_of_local
      (chartRegionOpen _ (hU.sdiff isClosed_singleton) c) ?_⟩
    intro z hz
    by_cases hmem : (sphereCoordinate c).symm z ∈ C
    · exact ⟨sphereChartRegion c (C \ {a}), ⟨hz.1, hmem, hz.2.2⟩, hCp.2 c⟩
    · refine ⟨sphereChartRegion c (U \ C), ⟨hz.1, hz.2.1, hmem⟩, ?_⟩
      apply HarmonicRemovable.harmonicOn_congr
        ((HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _
          (chartRegionOpen _ (open_component_compl hU) c)).mpr (harmonicOnNhd_const 0))
      intro w hw
      exact (sphereGreen_eq_zero (fun hmem => hw.2.2 hmem.1)).symm
  intro c
  by_cases hc : a ∈ (sphereCoordinate c).source
  · rw [ite_eq_left hc]
    have hchart := hh.2 c
    change HarmonicOn (sphereChartRegion c (U \ {a})) _ at hchart
    rw [chartRegion_puncture c U a hc] at hchart
    refine normalized_distribution (chartRegionOpen U hU c) (chart_mem ha hc) hchart ?_
    obtain ⟨r, hr, hsub, v, hv, heq⟩ := spherePoleInChart hC haC hp hc
    exact ⟨r, hr, hsub.trans (chartRegion_mono c (connectedComponentIn_subset U a)), v, hv, heq⟩
  · rw [ite_eq_right hc]
    have hchart := hh.2 c
    change HarmonicOn (sphereChartRegion c (U \ {a})) _ at hchart
    rw [chartRegion_omit_pole c U a hc] at hchart
    exact ⟨locallyIntegrable_harmonic hchart, fun φ hφ hk hsub => by
      rw [harmonic_distribution hchart hφ hk hsub, neg_zero]⟩


section SphericalPrinciples

private theorem sphereContinuousOn {U : Set S} {u : S → ℝ} (hu : SphereHarmonicOn U u) :
    ContinuousOn u U := by
  intro p hp
  obtain ⟨c, hc⟩ := coordinate_exists p
  have hh := harmonicAt_of_mem (branch_harmonic hu c) (chart_mem hp hc)
  have heq : (u ∘ (sphereCoordinate c).symm) ∘ sphereCoordinate c =ᶠ[𝓝 p] u := by
    filter_upwards [(coordinate_open c).mem_nhds hc] with q hq
    exact congrArg u ((sphereCoordinate c).left_inv hq)
  exact ((hh.1.continuousAt.comp (coordinate_continuousAt c p hc)).congr heq).continuousWithinAt

private theorem sphere_harmonic_sub {U : Set S} {u v : S → ℝ}
    (hu : SphereHarmonicOn U u) (hv : SphereHarmonicOn U v) :
    SphereHarmonicOn U (fun z => u z - v z) :=
  ⟨hu.1, fun c => HarmonicRemovable.harmonicOn_sub (hu.2 c) (hv.2 c)⟩

private theorem sphere_harmonic_const (U : Set S) (hU : IsOpen U) (M : ℝ) :
    SphereHarmonicOn U (fun _ => M) :=
  ⟨hU, fun c => (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _
    (chartRegionOpen U hU c)).mpr (harmonicOnNhd_const M)⟩

private def HarnackBound (U : Set S) (a x : S) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ u : S → ℝ, SphereHarmonicOn U u → (∀ z ∈ U, 0 ≤ u z) →
    u x ≤ C * u a ∧ u a ≤ C * u x

private theorem harnackBound_symm {U : Set S} {a x : S} {C : ℝ}
    (h : HarnackBound U a x C) : HarnackBound U x a C :=
  ⟨h.1, fun u hu hnonneg => (h.2 u hu hnonneg).symm⟩

private theorem harnackBound_trans {U : Set S} {a x y : S} {C D : ℝ}
    (hC : HarnackBound U a x C) (hD : HarnackBound U x y D) :
    HarnackBound U a y (C * D) := by
  have hC₀ : 0 ≤ C := zero_le_one.trans hC.1
  have hD₀ : 0 ≤ D := zero_le_one.trans hD.1
  refine ⟨by simpa using mul_le_mul hC.1 hD.1 zero_le_one hC₀, ?_⟩
  intro u hu hn
  obtain ⟨h₁, h₂⟩ := hC.2 u hu hn
  obtain ⟨h₃, h₄⟩ := hD.2 u hu hn
  constructor
  · calc
      u y ≤ D * u x := h₃
      _ ≤ D * (C * u a) := mul_le_mul_of_nonneg_left h₁ hD₀
      _ = _ := by ring
  · calc
      u a ≤ C * u x := h₂
      _ ≤ C * (D * u y) := mul_le_mul_of_nonneg_left h₄ hC₀
      _ = _ := by ring

private theorem local_harnack_bound {U : Set S} (hU : IsOpen U) {p : S} (hp : p ∈ U) :
    ∃ V : Set S, V ∈ 𝓝 p ∧ V ⊆ U ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ q ∈ V, HarnackBound U p q C := by
  obtain ⟨c, hc⟩ := coordinate_exists p
  let z := sphereCoordinate c p
  obtain ⟨r, hr, hsub⟩ :=
    Metric.isOpen_iff.mp (chartRegionOpen U hU c) z (chart_mem hp hc)
  have hdomain : D12Complex.IsDomain (ball z r) :=
    ⟨⟨z, mem_ball_self hr⟩, isOpen_ball, (convex_ball z r).isPreconnected⟩
  have hsmall : closedBall z (r / 2) ⊆ ball z r := closedBall_subset_ball (by linarith)
  obtain ⟨C, hC, hH⟩ := HarnackInequality.harnack_compact _ hdomain z
    (mem_ball_self hr) _ (isCompact_closedBall _ _) hsmall
  let W := ball z (r / 2)
  refine ⟨(sphereCoordinate c).symm '' W,
    chart_nhds hc (ball_mem_nhds _ (by linarith)),
    ?_, C, hC, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (hsub (ball_subset_ball (by linarith : r / 2 ≤ r) hw)).2
  · rintro q ⟨w, hw, rfl⟩
    refine ⟨hC, fun u hu hn => ?_⟩
    obtain ⟨hl, hu'⟩ := hH _
      (HarmonicRemovable.harmonicOn_mono (branch_harmonic hu c) isOpen_ball hsub)
      (fun y hy => hn _ (hsub hy).2) w (ball_subset_closedBall hw)
    have heq : (sphereCoordinate c).symm z = p := (sphereCoordinate c).left_inv hc
    dsimp only [Function.comp_apply] at hl hu'
    rw [heq] at hl hu'
    refine ⟨hu', ?_⟩
    rwa [← div_eq_inv_mul, div_le_iff₀ (zero_lt_one.trans_le hC), mul_comm] at hl

private theorem global_harnack_bound {U : Set S} (hU : IsOpen U) (hconn : IsConnected U)
    {a : S} (ha : a ∈ U) : ∀ x ∈ U, ∃ C, HarnackBound U a x C := by
  let A : Set S := {x ∈ U | ∃ C, HarnackBound U a x C}
  let B : Set S := U \ A
  have haA : a ∈ A := ⟨ha, 1, le_rfl, fun _ _ _ => by simp⟩
  have hAo : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hxU, C, hC⟩
    obtain ⟨V, hV, hVU, D, _, hD⟩ := local_harnack_bound hU hxU
    exact Filter.mem_of_superset hV (fun y hy => ⟨hVU hy, C * D, harnackBound_trans hC (hD y hy)⟩)
  have hBo : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hxU, hxA⟩
    obtain ⟨V, hV, hVU, D, _, hD⟩ := local_harnack_bound hU hxU
    refine Filter.mem_of_superset hV fun y hy => ⟨hVU hy, ?_⟩
    rintro ⟨_, C, hC⟩
    exact hxA ⟨hxU, C * D, harnackBound_trans hC (harnackBound_symm (hD y hy))⟩
  have hAB : Disjoint A B := disjoint_sdiff_right
  have hcov : U ⊆ A ∪ B := fun x hx => by
    by_cases h : x ∈ A
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  have hA := (hconn.isPreconnected.subset_or_subset hAo hBo hAB hcov).resolve_right
    (fun h => (h ha).2 haA)
  exact fun x hx => (hA hx).2

theorem sphereHarnackCompact : HarmonicSpec.sphereHarnackCompact := by
  classical
  intro U hU hconn a ha K hK hKU
  have hn (x : S) (hx : x ∈ K) : ∃ V : Set S, V ∈ 𝓝 x ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ V, HarnackBound U a y C := by
    obtain ⟨C, hC⟩ := global_harnack_bound hU hconn ha x (hKU hx)
    obtain ⟨V, hV, _, D, hD, hHD⟩ := local_harnack_bound hU (hKU hx)
    have hCD : 1 ≤ C * D := by simpa using mul_le_mul hC.1 hD zero_le_one (zero_le_one.trans hC.1)
    exact ⟨V, hV, C * D, hCD, fun y hy => harnackBound_trans hC (hHD y hy)⟩
  choose V hV C hC hbound using hn
  obtain ⟨t, hcover⟩ := hK.elim_nhds_subcover' V hV
  let D : K → ℝ := fun x => C x x.2
  obtain ⟨M, hM⟩ := (t.finite_toSet.image D).bddAbove
  let E := max 1 M
  have hE : 0 < E := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨E, le_max_left _ _, fun u hu hnon z hz => ?_⟩
  obtain ⟨x, hx, hzV⟩ := mem_iUnion₂.mp (hcover hz)
  have hCE : C x x.2 ≤ E := by
    apply le_trans _ (le_max_right _ _)
    exact hM ⟨x, hx, rfl⟩
  obtain ⟨hup, hlo⟩ := (hbound x x.2 z hzV).2 u hu hnon
  exact ⟨by rw [← div_eq_inv_mul, div_le_iff₀ hE, mul_comm]
            exact hlo.trans (mul_le_mul_of_nonneg_right hCE (hnon z (hKU hz))),
    hup.trans (mul_le_mul_of_nonneg_right hCE (hnon a ha))⟩


theorem sphereHarnackConvergence : HarmonicSpec.sphereHarnackConvergence := by
  intro U u hU hconn hu hm a ha
  by_cases hbdd : BddAbove (range (fun n => u n a))
  · left
    let v : S → ℝ := fun x => ⨆ n, u n x
    have hbounded (x : S) (hx : x ∈ U) : BddAbove (range (fun n => u n x)) := by
      obtain ⟨C, hC⟩ := global_harnack_bound hU hconn ha x hx
      obtain ⟨M, hM⟩ := hbdd
      refine ⟨u 0 x + C * (M - u 0 a), ?_⟩
      rintro _ ⟨n, rfl⟩
      have hn := (hC.2 _ (sphere_harmonic_sub (hu n) (hu 0))
        (fun y hy => sub_nonneg.mpr (hm y hy (Nat.zero_le n)))).1
      have hle : u n a ≤ M := hM (mem_range_self n)
      have hle' := mul_le_mul_of_nonneg_left (sub_le_sub_right hle (u 0 a))
        (zero_le_one.trans hC.1)
      change u n x - u 0 x ≤ C * (u n a - u 0 a) at hn
      linarith
    have hlim (x : S) (hx : x ∈ U) : Tendsto (fun n => u n x) atTop (𝓝 (v x)) :=
      tendsto_atTop_ciSup (hm x hx) (hbounded x hx)
    refine ⟨hbdd, v, ?_, ?_⟩
    · apply (sphereHarmonicLocal U v hU).mpr
      intro p hp
      obtain ⟨c, hc⟩ := coordinate_exists p
      let z := sphereCoordinate c p
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (chartRegionOpen U hU c) z (chart_mem hp hc)
      let w : ℕ → ℂ → ℝ := fun n => u n ∘ (sphereCoordinate c).symm
      have hD : D12Complex.IsDomain (ball z r) :=
        ⟨⟨z, mem_ball_self hr⟩, isOpen_ball, (convex_ball _ _).isPreconnected⟩
      obtain ⟨g, hg, hgconv⟩ := (HarnackConvergence.bounded_iff_finite_limit
        (ball z r) w hD
        (fun n => HarmonicRemovable.harmonicOn_mono (branch_harmonic (hu n) c) isOpen_ball hsub)
        (fun y hy => hm _ (hsub hy).2) z (mem_ball_self hr)).mp
        (hbounded _ (hsub (mem_ball_self hr)).2)
      refine ⟨c, hc, r, hr, hsub, HarmonicRemovable.harmonicOn_congr hg ?_⟩
      intro y hy
      exact tendsto_nhds_unique (hgconv.tendsto_at hy) (hlim _ (hsub hy).2)
    · intro K hK hKU
      obtain ⟨C, hC, hbound⟩ := sphereHarnackCompact U hU hconn a ha K hK hKU
      have hC₀ : 0 < C := zero_lt_one.trans_le hC
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      have hl := (hlim a ha).eventually (lt_mem_nhds (show v a - ε / C < v a by
        linarith [div_pos hε hC₀]))
      filter_upwards [hl] with n hn z hz
      have hzU := hKU hz
      have h₁ : u n z ≤ v z := le_ciSup (hbounded z hzU) n
      have h₂ : v z - u n z ≤ C * (v a - u n a) := by
        apply le_of_tendsto_of_tendsto ((hlim z hzU).sub_const (u n z))
          (((hlim a ha).sub_const (u n a)).const_mul C)
        filter_upwards [eventually_ge_atTop n] with m hnm
        exact (hbound _ (sphere_harmonic_sub (hu m) (hu n))
          (fun p hp => sub_nonneg.mpr (hm p hp hnm)) z hz).2
      have h₃ : C * (v a - u n a) < ε := by
        have hn' : v a - u n a < ε / C := by
          change v a - ε / C < u n a at hn
          linarith
        exact (mul_comm C (v a - u n a)).trans_lt ((lt_div_iff₀ hC₀).mp hn')
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h₁)]
      exact h₂.trans_lt h₃
  · right
    refine ⟨hbdd, ?_⟩
    intro K hK hKU T
    obtain ⟨C, hC, hbound⟩ := sphereHarnackCompact U hU hconn a ha K hK hKU
    have hC₀ : 0 < C := zero_lt_one.trans_le hC
    obtain ⟨m, hmK⟩ := hK.bddBelow_image ((sphereContinuousOn (hu 0)).mono hKU)
    have ht := tendsto_atTop_atTop_of_monotone' (hm a ha) hbdd
    filter_upwards [ht.eventually_gt_atTop (u 0 a + C * (T - m))] with n hn z hz
    have hlow := (hbound _ (sphere_harmonic_sub (hu n) (hu 0))
      (fun p hp => sub_nonneg.mpr (hm p hp (Nat.zero_le _))) z hz).1
    change C⁻¹ * (u n a - u 0 a) ≤ u n z - u 0 z at hlow
    have hlt : T - m < C⁻¹ * (u n a - u 0 a) :=
      (lt_inv_mul_iff₀ hC₀).mpr (by linarith)
    have hbase : m ≤ u 0 z := hmK ⟨z, hz, rfl⟩
    linarith

theorem sphereStrongMaximum : HarmonicSpec.sphereStrongMaximum := by
  intro U u hconn hu a ha hmax z hz
  have hw := sphere_harmonic_sub (sphere_harmonic_const U hu.1 (u a)) hu
  obtain ⟨C, hC⟩ := global_harnack_bound hu.1 hconn ha z hz
  have hb := (hC.2 _ hw (fun y hy => sub_nonneg.mpr (hmax y hy))).1
  change u a - u z ≤ C * (u a - u a) at hb
  linarith [hmax z hz]

theorem sphereBoundaryMaximum : HarmonicSpec.sphereBoundaryMaximum := by
  intro U u M hc hproper hu hboundary x hx
  by_contra! hbad
  let ε := (u x - M) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let A : Set S := {y ∈ U | M + ε < u y}
  have hxA : x ∈ A := ⟨hx, by dsimp [ε]; linarith⟩
  have hAU : closure A ⊆ U := by
    intro y hy
    by_contra hyU
    have hyFr : y ∈ frontier U := by
      rw [frontier, hu.1.interior_eq]
      exact ⟨closure_mono (show A ⊆ U from inter_subset_left) hy, hyU⟩
    have hb := hboundary y hyFr (ε / 2) (by positivity)
    obtain ⟨W, hWo, hyW, hW⟩ := mem_nhdsWithin.mp hb
    obtain ⟨z, hzW, hzA⟩ := mem_closure_iff_nhds.mp hy W (hWo.mem_nhds hyW)
    have hz := hW ⟨hzW, hzA.1⟩
    change u z ≤ M + ε / 2 at hz
    have hz' := hzA.2
    change M + ε < u z at hz'
    linarith
  have hK : IsCompact (closure A) := isClosed_closure.isCompact
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn ⟨x, subset_closure hxA⟩
    ((sphereContinuousOn hu).mono hAU)
  have hxz : u x ≤ u z := hmax (subset_closure hxA)
  have hMz : M + ε < u z := hxA.2.trans_le hxz
  have hgmax : ∀ y ∈ U, u y ≤ u z := by
    intro y hy
    by_cases hyA : y ∈ A
    · exact hmax (subset_closure hyA)
    · exact (le_of_not_gt (fun hh => hyA ⟨hy, hh⟩)).trans hMz.le
  have hconst := sphereStrongMaximum U u hc hu z (hAU hz) hgmax
  have hfront : (frontier U).Nonempty := by
    by_contra H
    have hcl : IsClopen U :=
      isClopen_iff_frontier_eq_empty.mpr (not_nonempty_iff_eq_empty.mp H)
    exact hproper (hcl.eq_univ hc.nonempty)
  obtain ⟨y, hy⟩ := hfront
  have : NeBot (𝓝[U] y) := mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hy)
  have hb := hboundary y hy ε hε
  have : ∀ᶠ q in 𝓝[U] y, u z ≤ M + ε := by
    filter_upwards [hb, self_mem_nhdsWithin] with q hq hqU
    rwa [hconst q hqU] at hq
  exact (not_le.mpr hMz) this.exists.choose_spec

theorem sphereRemovable : HarmonicSpec.sphereRemovable := by
  classical
  intro U a u hU ha hu hb
  obtain ⟨c, hc⟩ := coordinate_exists a
  let z := sphereCoordinate c a
  obtain ⟨M, hM⟩ := hb
  obtain ⟨W, hWo, haW, hW⟩ := mem_nhdsWithin.mp hM
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (chartRegionOpen _ (hU.inter hWo) c) z
    (chart_mem (show a ∈ U ∩ W from ⟨ha, haW⟩) hc)
  have hsubU : ball z r ⊆ sphereChartRegion c U := fun y hy =>
    ⟨(hsub hy).1, (hsub hy).2.1⟩
  have hsubp : ball z r \ {z} ⊆ sphereChartRegion c (U \ {a}) := by
    rw [chartRegion_puncture c U a hc]
    exact fun y hy => ⟨hsubU hy.1, hy.2⟩
  obtain ⟨f, hf, hfeq, hfuniq⟩ := HarmonicRemovable.bounded_harmonic_removable z r _
    hr (HarmonicRemovable.harmonicOn_mono (branch_harmonic hu c)
      (isOpen_ball.sdiff isClosed_singleton) hsubp)
    ⟨M, fun y hy => hW ⟨(hsub hy.1).2.2, (hsubp hy).2⟩⟩
  let v : S → ℝ := fun p => if p = a then f z else u p
  have hv : EqOn v u (U \ {a}) := fun _ hp => ite_eq_right (show _ ≠ a from hp.2)
  have hvlocal : EqOn f (v ∘ (sphereCoordinate c).symm) (ball z r) := by
    intro y hy
    by_cases hyz : y = z
    · subst y
      change f z = if (sphereCoordinate c).symm z = a then f z else _
      rw [show (sphereCoordinate c).symm z = a from (sphereCoordinate c).left_inv hc, ite_eq_left rfl]
    · exact (hfeq ⟨hy, hyz⟩).trans (hv (hsubp ⟨hy, hyz⟩).2).symm
  refine ⟨v, (sphereHarmonicLocal U v hU).mpr ?_, hv, ?_⟩
  · intro p hp
    by_cases hpa : p = a
    · subst p
      exact ⟨c, hc, r, hr, hsubU, HarmonicRemovable.harmonicOn_congr hf hvlocal⟩
    · obtain ⟨d, hd, s, hs, hsd, hhd⟩ :=
        (sphereHarmonicLocal _ u hu.1).mp hu p ⟨hp, hpa⟩
      exact ⟨d, hd, s, hs, hsd.trans (chartRegion_mono d sdiff_subset),
        HarmonicRemovable.harmonicOn_congr hhd (fun y hy => (hv (hsd hy).2).symm)⟩
  · intro w hw hwu p hp
    by_cases hpa : p = a
    · subst p
      have hwh := HarmonicRemovable.harmonicOn_mono (branch_harmonic hw c) isOpen_ball hsubU
      have huniq := hfuniq _ hwh (fun y hy => hwu (hsubp hy).2) (mem_ball_self hr)
      change w ((sphereCoordinate c).symm z) = f z at huniq
      rw [(sphereCoordinate c).left_inv hc] at huniq
      simpa [v] using huniq
    · exact (hwu ⟨hp, hpa⟩).trans (hv ⟨hp, hpa⟩).symm

end SphericalPrinciples
end YeChenII.Harmonic
