import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClVelocityweak
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClVelocity
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClWeakbound
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set Function Metric TopologicalSpace
open scoped ContDiff Topology Convolution ENNReal
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII.ClVelocityweak

open DiskSpec QcSpec ClSectionSpec ClVelocitySpec CoefficientSpec
open MollifySpec (radius kernel smooth localized SmallRadii)

open private smallRadii_neBot smooth_test_identity pair_restrict
  tendsto_test_integral fderiv_complex from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak
open private smooth_global smooth_eq_convolution kernel_compact from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify
open private coordinate_target from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSection

local instance : planeArea.IsAddHaarMeasure :=
  inferInstanceAs (volume : Measure ℂ).IsAddHaarMeasure

private def rectangularDifference (V : ℂ → ℂ) (x : ℂ) (s : ℝ) : ℂ :=
  (V (x + (s : ℂ)) - V x) / (s : ℂ) +
    Complex.I * ((V (x + (s : ℂ) * Complex.I) - V x) / (s : ℂ))

private theorem rectangular_bound {V : ℂ → ℂ} {C : ℝ}
    (h : ∀ x y z : ℂ, x ≠ y → x ≠ z → y ≠ z →
      (1 : ℝ) / 4 ≤ ‖(y - x) / (z - x)‖ → ‖(y - x) / (z - x)‖ ≤ 4 →
      ‖(V y - V x) / (y - x) - (V z - V x) / (z - x)‖ ≤ C)
    (x : ℂ) {s : ℝ} (hs : s ≠ 0) :
    ‖rectangularDifference V x s‖ ≤ C := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hi : Complex.I ≠ 1 := by
    intro he
    have := congrArg Complex.im he
    simp at this
  have hxy : x ≠ x + (s : ℂ) := by
    intro he
    apply hs'
    linear_combination -he
  have hxz : x ≠ x + (s : ℂ) * Complex.I := by
    intro he
    exact (mul_ne_zero hs' Complex.I_ne_zero) (by linear_combination -he)
  have hyz : x + (s : ℂ) ≠ x + (s : ℂ) * Complex.I := by
    intro he
    apply hi
    exact (mul_left_cancel₀ hs' (show (s : ℂ) * 1 = (s : ℂ) * Complex.I by
      simpa using add_left_cancel he)).symm
  have hratio : ‖(x + (s : ℂ) - x) / (x + (s : ℂ) * Complex.I - x)‖ = 1 := by
    rw [add_sub_cancel_left, add_sub_cancel_left, norm_div, norm_mul, Complex.norm_I,
      mul_one, div_self (norm_ne_zero_iff.mpr hs')]
  have hb := h x (x + (s : ℂ)) (x + (s : ℂ) * Complex.I) hxy hxz hyz
    (by rw [hratio]; norm_num) (by rw [hratio]; norm_num)
  convert hb using 2
  unfold rectangularDifference
  rw [add_sub_cancel_left, add_sub_cancel_left, div_mul_eq_div_div, div_eq_mul_inv _ Complex.I,
    Complex.inv_I]
  ring

private theorem smooth_shifted (r : radius) (V : ℂ → ℂ) (x : ℂ) :
    smooth r V x = ∫ w, kernel r w • V (x - w) ∂planeArea := by
  rw [smooth_eq_convolution]
  rfl

/-- The same translation of all three evaluation points preserves the slope bound. -/
private theorem smooth_rectangular_bound {V : ℂ → ℂ} (hV : Continuous V)
    {C : ℝ} (h : ∀ x : ℂ, ∀ s : ℝ, s ≠ 0 → ‖rectangularDifference V x s‖ ≤ C)
    (r : radius) (x : ℂ) (s : ℝ) (hs : s ≠ 0) :
    ‖rectangularDifference (smooth r V) x s‖ ≤ C := by
  have hi (y : ℂ) : Integrable (fun w => kernel r w • V (y - w)) planeArea :=
    ((YeChenII.Mollify.kernel_properties r).1.continuous.smul
      (hV.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        ((kernel_compact r).smul_right)
  have hI (y : ℂ) : Integrable (fun w =>
      (kernel r w • V (y - w) - kernel r w • V (x - w)) / (s : ℂ)) planeArea :=
    ((hi y).sub (hi x)).div_const _
  have hEq : rectangularDifference (smooth r V) x s =
      ∫ w, kernel r w • rectangularDifference V (x - w) s ∂planeArea := by
    unfold rectangularDifference
    simp only [smooth_shifted]
    rw [← integral_sub (hi _) (hi _), ← integral_sub (hi _) (hi _),
      ← integral_div, ← integral_div, ← integral_const_mul,
      ← integral_add (hI _) ((hI _).const_mul _)]
    congr 1
    funext w
    simp only [sub_add_eq_add_sub, Complex.real_smul]
    ring
  rw [hEq]
  refine (norm_integral_le_of_norm_le
    (((YeChenII.Mollify.kernel_properties r).1.continuous.integrable_of_hasCompactSupport
      (kernel_compact r)).mul_const C) (Eventually.of_forall fun w => ?_)).trans_eq ?_
  · rw [norm_smul, Real.norm_of_nonneg ((YeChenII.Mollify.kernel_properties r).2.1 w)]
    exact mul_le_mul_of_nonneg_left (h _ _ hs) ((YeChenII.Mollify.kernel_properties r).2.1 w)
  · rw [integral_mul_const, (YeChenII.Mollify.kernel_properties r).2.2.2.2, one_mul]

private theorem directional_limit {u : ℂ → ℂ} {x : ℂ} (hu : DifferentiableAt ℝ u x) (e : ℂ) :
    Tendsto (fun s : ℝ => (u (x + (s : ℂ) * e) - u x) / (s : ℂ)) (𝓝[>] 0)
      (𝓝 (planePartial e u x)) := by
  have hl : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hd := hu.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  simpa [planePartial, Complex.real_smul, div_eq_inv_mul, mul_comm] using
    hd.tendsto_slope_zero_right

private theorem smooth_dbar_bound {V : ℂ → ℂ} (hV : Continuous V)
    {C : ℝ} (h : ∀ x : ℂ, ∀ s : ℝ, s ≠ 0 → ‖rectangularDifference V x s‖ ≤ C)
    (r : radius) (x : ℂ) :
    ‖planeDbar (smooth r V) x‖ ≤ C / 2 := by
  have hu : DifferentiableAt ℝ (smooth r V) x :=
    (smooth_global hV.locallyIntegrable r).differentiable (by simp) x
  have ht : Tendsto (rectangularDifference (smooth r V) x) (𝓝[>] 0)
      (𝓝 (planePartial 1 (smooth r V) x + Complex.I * planePartial Complex.I (smooth r V) x)) := by
    unfold rectangularDifference
    simpa only [mul_one] using
      (directional_limit hu 1).add (tendsto_const_nhds.mul (directional_limit hu Complex.I))
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioi 0 := self_mem_nhdsWithin
  have hb := le_of_tendsto ht.norm (hp.mono fun s hs =>
    smooth_rectangular_bound hV h r x s (ne_of_gt hs))
  rw [planeDbar, wirtingerBar, norm_div, Complex.norm_two]
  exact div_le_div_of_nonneg_right hb (by norm_num)


private theorem support_dbar {φ : ℂ → ℂ} :
    support (planeDbar φ) ⊆ tsupport φ := by
  intro z hz
  by_contra hn
  have hzero (e : ℂ) : planePartial e φ z = 0 :=
    notMem_support.mp (fun he => hn (tsupport_fderiv_apply_subset ℝ e (subset_tsupport _ he)))
  exact hz (by simp [planeDbar, wirtingerBar, hzero])

private theorem dbar_continuous {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (planeDbar φ) :=
  (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).add
    (continuous_const.mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const))).div_const _

private theorem smooth_dbar_test (φ : PlaneTest (⊤ : Opens ℂ) ℂ)
    {u : ℂ → ℂ} (hu : ContDiff ℝ ∞ u) :
    let K := tsupport (φ : ℂ → ℂ)
    (∫ z in K, planeDbar u z * φ z ∂planeArea) =
      -(∫ z in K, u z * planeDbar φ z ∂planeArea) := by
  let K := tsupport (φ : ℂ → ℂ)
  change (∫ z in K, planeDbar u z * φ z ∂planeArea) = _
  have hK : IsCompact K := φ.hasCompactSupport
  have hL (e : ℂ) : IntegrableOn (fun z => planePartial e u z * φ z) K planeArea :=
    (((hu.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      φ.contDiff.continuous).continuousOn.integrableOn_compact hK
  have hR (e : ℂ) : IntegrableOn (fun z => u z * planePartial e φ z) K planeArea :=
    (hu.continuous.mul ((φ.contDiff.continuous_fderiv (by simp)).clm_apply
      continuous_const)).continuousOn.integrableOn_compact hK
  have hsplit (a b c : ℂ) : (a + Complex.I * b) / 2 * c =
      (a * c + Complex.I * (b * c)) / 2 := by ring
  have hsplit' (a b c : ℂ) : c * ((a + Complex.I * b) / 2) =
      (c * a + Complex.I * (c * b)) / 2 := by ring
  simp only [planeDbar, wirtingerBar, hsplit, hsplit']
  rw [integral_div, integral_div, integral_add (hL _) ((hL _).const_mul _),
    integral_add (hR _) ((hR _).const_mul _), integral_const_mul, integral_const_mul,
    smooth_test_identity φ rfl (fun _ _ => hu.contDiffAt.of_le (by simp)) 1,
    smooth_test_identity φ rfl (fun _ _ => hu.contDiffAt.of_le (by simp)) Complex.I]
  ring

private theorem test_bound {V : ℂ → ℂ} (hV : Continuous V) {C : ℝ}
    (h : ∀ x : ℂ, ∀ s : ℝ, s ≠ 0 → ‖rectangularDifference V x s‖ ≤ C)
    {U : Opens ℂ} (φ : PlaneTest U ℂ) :
    ‖planeTestPairing U V (planeDbar φ)‖ ≤ (C / 2) * ∫ z in U, ‖φ z‖ ∂planeArea := by
  let ψ : PlaneTest (⊤ : Opens ℂ) ℂ :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
  let K := tsupport (φ : ℂ → ℂ)
  have hK : IsCompact K := φ.hasCompactSupport
  have hKU : K ⊆ U := φ.tsupport_subset
  have hc (r : radius) : ContDiff ℝ ∞ (smooth r V) :=
    smooth_global hV.locallyIntegrable r
  have hI (r : radius) : IntegrableOn (smooth r V) K planeArea :=
    (hc r).continuous.continuousOn.integrableOn_compact hK
  have ht := YeChenII.Mollify.tendsto_local_lp (𝕜 := ℂ) (p := 1) le_rfl (by simp)
    (U := Set.univ) (u := V) isOpen_univ
    (fun L hL _ => memLp_one_iff_integrable.2 (hV.continuousOn.integrableOn_compact hL))
    K hK (subset_univ _)
  simp only [localized, indicator_univ] at ht
  have hlim := tendsto_test_integral hK (dbar_continuous φ.contDiff).continuousOn
    (hV.continuousOn.integrableOn_compact hK) (Eventually.of_forall hI) ht
  have hnorm (L : Set ℂ) (hKL : K ⊆ L) :
      (∫ z in L, ‖φ z‖ ∂planeArea) = ∫ z, ‖φ z‖ ∂planeArea :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport (fun he => hz (hKL he)), norm_zero]
  rw [pair_restrict (K := K) support_dbar hKU, hnorm U hKU, ← hnorm K (Subset.rfl)]
  let := smallRadii_neBot
  apply le_of_tendsto hlim.norm
  filter_upwards with r
  have htest := congrArg norm (smooth_dbar_test ψ (hc r))
  simp only [norm_neg] at htest
  change ‖∫ z in K, planeDbar (smooth r V) z * φ z ∂planeArea‖ =
    ‖∫ z in K, smooth r V z * planeDbar φ z ∂planeArea‖ at htest
  rw [← htest]
  refine (norm_integral_le_of_norm_le
    ((φ.contDiff.continuous.norm.continuousOn.integrableOn_compact hK).const_mul (C / 2))
    (Eventually.of_forall fun z => ?_)).trans_eq (integral_const_mul _ _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (smooth_dbar_bound hV h r z) (norm_nonneg _)

private theorem holomorphic_test_zero {W : ℂ → ℂ} (hW : ∀ z, AnalyticAt ℂ W z)
    {U : Opens ℂ} (φ : PlaneTest U ℂ) :
    planeTestPairing U W (planeDbar φ) = 0 := by
  let ψ : PlaneTest (⊤ : Opens ℂ) ℂ :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
  have hW₀ (z : ℂ) : planeDbar W z = 0 := by
    have hd := (hW z).differentiableAt
    unfold planeDbar wirtingerBar planePartial
    rw [fderiv_complex hd, fderiv_complex hd, mul_one]
    linear_combination (deriv W z / 2) * Complex.I_sq
  have ht := smooth_dbar_test ψ (((show AnalyticOnNhd ℂ W univ from fun z _ => hW z).contDiff (n := ∞)).restrict_scalars ℝ)
  rw [pair_restrict support_dbar φ.tsupport_subset]
  change (∫ z in tsupport (φ : ℂ → ℂ), planeDbar W z * φ z ∂planeArea) =
    -(∫ z in tsupport (φ : ℂ → ℂ), W z * planeDbar φ z ∂planeArea) at ht
  simpa only [hW₀, zero_mul, integral_zero, neg_eq_zero] using ht.symm

private theorem weakDbar_restrict {U W : Set ℂ} {V g : ℂ → ℂ}
    (h : HasWeakDbar U V g) (hW : IsOpen W) (hWU : W ⊆ U) : HasWeakDbar W V g := by
  refine ⟨hW, h.2.1.mono_set hWU, h.2.2.1.mono_set hWU, fun φ hφ => ?_⟩
  have hl := (subset_tsupport (φ : ℂ → ℂ)).trans hφ
  rw [pair_restrict hl (Subset.rfl), pair_restrict support_dbar hφ]
  rw [← pair_restrict hl hWU, ← pair_restrict support_dbar (hφ.trans hWU)]
  exact h.2.2.2 φ (hφ.trans hWU)

private theorem weakDbar_unique {U : Set ℂ} {X Y g j : ℂ → ℂ}
    (hg : HasWeakDbar U X g) (hj : HasWeakDbar U Y j) (he : EqOn X Y U) :
    g =ᵐ[planeArea.restrict U] j := by
  apply YeChenII.Mollify.ae_eq_of_tests hg.1 hg.2.2.1 hj.2.2.1
  intro φ hφ
  rw [hg.2.2.2 φ hφ, hj.2.2.2 φ hφ]
  congr 1
  exact setIntegral_congr_fun hg.1.measurableSet fun z hz => by rw [he hz]

private theorem weakDbar_congr_right {U : Set ℂ} {V g j : ℂ → ℂ}
    (hg : HasWeakDbar U V g) (he : g =ᵐ[planeArea.restrict U] j) : HasWeakDbar U V j := by
  refine ⟨hg.1, hg.2.1, ?_, fun φ hφ => ?_⟩
  · apply (locallyIntegrableOn_iff hg.1.isLocallyClosed).2
    intro K hKU hK
    exact (hg.2.2.1.integrableOn_compact_subset hKU hK).congr
      (ae_mono (Measure.restrict_mono hKU le_rfl) he)
  · rw [← hg.2.2.2 φ hφ]
    exact integral_congr_ae (he.symm.mul EventuallyEq.rfl)

private theorem weakDbar_exhaustion {V : ℂ → ℂ} (hV : Continuous V) {B : ℝ}
    (h : ∀ n : ℕ, ∃ g : ℂ → ℂ, HasWeakDbar (ball 0 (n : ℝ)) V g ∧
      ∀ᵐ z ∂planeArea.restrict (ball 0 (n : ℝ)), ‖g z‖ ≤ B) :
    ∃ g : ℂ → ℂ, HasWeakDbar univ V g ∧ ∀ᵐ z ∂planeArea, ‖g z‖ ≤ B := by
  choose g hg hb using h
  let U : ℕ → Set ℂ := fun n => ball 0 (n : ℝ)
  have hmono : Monotone U := fun _ _ hnm => ball_subset_ball (by exact_mod_cast hnm)
  have hex (z : ℂ) : ∃ n, z ∈ U n := by
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact ⟨n, by simpa [U, mem_ball, dist_zero_right] using hn⟩
  classical
  -- Uniqueness on nested disks makes this choice agree a.e. with each local representative.
  let j : ℂ → ℂ := fun z => g (Nat.find (hex z)) z
  have he (n : ℕ) : j =ᵐ[planeArea.restrict (U n)] g n := by
    have hcompat (m : ℕ) : ∀ᵐ z ∂planeArea.restrict (U n), z ∈ U m → g m z = g n z := by
      by_cases hmn : m ≤ n
      · have hm := weakDbar_unique (hg m) (weakDbar_restrict (hg n) isOpen_ball (hmono hmn))
          (fun _ _ => rfl)
        exact ae_mono Measure.restrict_le_self ((ae_restrict_iff' isOpen_ball.measurableSet).1 hm)
      · exact (weakDbar_unique (weakDbar_restrict (hg m) isOpen_ball (hmono (le_of_not_ge hmn)))
          (hg n) (fun _ _ => rfl)).mono (fun _ hz _ => hz)
    filter_upwards [ae_all_iff.2 hcompat] with z hz
    exact hz (Nat.find (hex z)) (Nat.find_spec (hex z))
  have hcov : (⋃ n, U n) = univ := eq_univ_of_forall fun z => mem_iUnion.mpr (hex z)
  have hcompact {K : Set ℂ} (hK : IsCompact K) : ∃ n, K ⊆ U n := by
    obtain ⟨r, hr⟩ := (isBounded_iff_subset_ball 0).1 hK.isBounded
    obtain ⟨n, hn⟩ := exists_nat_gt r
    exact ⟨n, hr.trans (ball_subset_ball hn.le)⟩
  refine ⟨j, ⟨isOpen_univ, hV.continuousOn.locallyIntegrableOn MeasurableSet.univ, ?_, ?_⟩, ?_⟩
  · apply (locallyIntegrableOn_iff isOpen_univ.isLocallyClosed).2
    intro K _ hK
    obtain ⟨n, hn⟩ := hcompact hK
    exact ((hg n).2.2.1.integrableOn_compact_subset hn hK).congr
      (ae_mono (Measure.restrict_mono hn le_rfl) (he n).symm)
  · intro φ _
    obtain ⟨n, hn⟩ := hcompact φ.hasCompactSupport
    rw [pair_restrict ((subset_tsupport _).trans hn) (subset_univ _),
      pair_restrict (support_dbar.trans hn) (subset_univ _)]
    change planeTestPairing (U n) j φ = -planeTestPairing (U n) V (planeDbar φ)
    rw [show planeTestPairing (U n) j φ = planeTestPairing (U n) (g n) φ from
      integral_congr_ae ((he n).mul EventuallyEq.rfl)]
    exact (hg n).2.2.2 φ hn
  · rw [← Measure.restrict_univ (μ := planeArea), ← hcov, ae_restrict_iUnion_iff]
    intro n
    filter_upwards [he n, hb n] with z hz hn
    simpa only [hz] using hn

private theorem chart_velocity_dbar {r : ℝ} {h : ℂ → S → S} (hh : DiskMotion r h)
    (c : SphereCoordinate) :
    ∃ g : ℂ → ℂ, HasWeakDbar univ (sectionIn id c c (motionVelocity h)) g ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ z ∂planeArea, ‖g z‖ ≤ B := by
  obtain ⟨M, _, _, hH, ⟨W, hW, hvel⟩, C, hC, hbound⟩ :=
    YeChenII.normalizedMotionVelocity hh c
  let V := sectionIn id c c (motionVelocity (fun t p => M t (h t p)))
  let X := sectionIn id c c (motionVelocity h)
  let A := sectionIn id c c W
  have hVA (z : ℂ) : V z = X z + A z := by
    simp [V, X, A, hvel, ClSectionSpec.sectionIn, ClSectionSpec.sectionValueIn, mul_add]
  have hA (z : ℂ) : AnalyticAt ℂ A z := by
    let p := (sphereCoordinate c).symm z
    have hp : p ∈ (sphereCoordinate c).source :=
      (sphereCoordinate c).map_target (coordinate_target c z)
    have ha := hW p c c hp hp
    rwa [(sphereCoordinate c).right_inv (coordinate_target c z)] at ha
  have hcon := (YeChenII.motionVelocity_continuous hh c).1
  obtain ⟨g, hg, hb⟩ := weakDbar_exhaustion hcon (B := C / 2) (fun n => by
    apply YeChenII.ClWeakbound.weakDbar_of_test_bound 0 (n : ℝ) X (C / 2)
      hcon.continuousOn (by positivity)
    intro φ
    have hz := holomorphic_test_zero hA φ
    change planeTestPairing (disk 0 (n : ℝ)) A (planeDbar φ) = 0 at hz
    have hφ : tsupport (φ : ℂ → ℂ) ⊆ disk 0 (n : ℝ) := φ.tsupport_subset
    have ht := test_bound (YeChenII.motionVelocity_continuous hH c).1
      (fun x s hs => rectangular_bound hbound x hs) φ
    have hpair : planeTestPairing (disk 0 (n : ℝ)) V (planeDbar φ) =
        planeTestPairing (disk 0 (n : ℝ)) X (planeDbar φ) := by
      let K := tsupport (φ : ℂ → ℂ)
      have hi (f : ℂ → ℂ) (hf : Continuous f) :
          IntegrableOn (fun z => f z * planeDbar φ z) K planeArea :=
        (hf.mul (dbar_continuous φ.contDiff)).continuousOn.integrableOn_compact φ.hasCompactSupport
      rw [pair_restrict (K := K) (u := A) support_dbar hφ] at hz
      rw [pair_restrict (K := K) (u := V) support_dbar hφ,
        pair_restrict (K := K) (u := X) support_dbar hφ]
      simp_rw [hVA, add_mul]
      rw [integral_add (hi X hcon) (hi A (continuous_iff_continuousAt.2
        fun z => (hA z).continuousAt)), hz, add_zero]
    change ‖planeTestPairing (disk 0 (n : ℝ)) V (planeDbar φ)‖ ≤
      (C / 2) * ∫ z in disk 0 (n : ℝ), ‖φ z‖ ∂planeArea at ht
    rwa [hpair] at ht)
  exact ⟨g, hg, C / 2, by positivity, hb⟩


private def inversion : OpenPartialHomeomorph ℂ ℂ where
  toFun z := z⁻¹
  invFun z := z⁻¹
  source := {0}ᶜ
  target := {0}ᶜ
  map_source' := fun _ hz => inv_ne_zero hz
  map_target' := fun _ hz => inv_ne_zero hz
  left_inv' := fun z _ => inv_inv z
  right_inv' := fun z _ => inv_inv z
  open_source := isClosed_singleton.isOpen_compl
  open_target := isClosed_singleton.isOpen_compl
  continuousOn_toFun := continuousOn_inv₀
  continuousOn_invFun := continuousOn_inv₀

private theorem inversion_conformal : QcweakSpec.ConformalPlaneCoordinate inversion := by
  constructor <;> intro z hz <;>
    exact (hasDerivAt_inv hz).differentiableAt.differentiableWithinAt

private theorem chart_domain (c : SphereCoordinate) :
    sourceCoordinateDomain univ c = univ := by
  ext z
  simp [sourceCoordinateDomain, coordinate_target]

private theorem section_to_vector (Y : SectionAlong id) (c : SphereCoordinate) :
    sphereVectorIn c (sectionVectorField Y) = sectionIn id c c Y := by
  have h : ClSectionSpec.vectorFieldSection (sectionVectorField Y) = Y := by
    funext p
    induction p using OnePoint.rec <;> rfl
  funext z
  rw [← YeChenII.vectorFieldSection_in, h]

private theorem sphere_ae_iff {P : S → Prop} (hP : MeasurableSet {p | P p}) :
    (∀ᵐ p ∂sphericalArea, P p) ↔ ∀ᵐ z ∂planeArea, P (sphereFinite z) := by
  have he : MeasurableEmbedding sphereFinite :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding
  have hd : Continuous DiskSpec.sphericalDensity :=
    (continuous_const.add (continuous_norm.pow 2)).inv₀ fun z : ℂ =>
      ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖z‖))
  have hd' : Measurable (fun z => ENNReal.ofReal (DiskSpec.sphericalDensity z ^ 2)) :=
    (show Continuous (fun z => DiskSpec.sphericalDensity z ^ 2) from hd.pow 2).measurable.ennreal_ofReal
  change (∀ᵐ p ∂Measure.map sphereFinite (planeArea.withDensity
    fun z => ENNReal.ofReal (DiskSpec.sphericalDensity z ^ 2)), P p) ↔ _
  rw [ae_map_iff he.measurable.aemeasurable hP,
    ae_withDensity_iff_ae_restrict hd']
  have hs : {z : ℂ | ENNReal.ofReal (DiskSpec.sphericalDensity z ^ 2) ≠ 0} = univ := by
    ext z
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact (ENNReal.ofReal_pos.mpr (by unfold DiskSpec.sphericalDensity; positivity)).ne'
  rw [hs, Measure.restrict_univ]

theorem motionVelocity_dbar : ClVelocityweakSpec.motionVelocity_dbar_type := by
  intro r h hh
  let X := sectionVectorField (motionVelocity h)
  obtain ⟨g, hg, B, hB, hb⟩ := chart_velocity_dbar hh .finite
  obtain ⟨j, hj, _⟩ := chart_velocity_dbar hh .reciprocal
  rw [← section_to_vector] at hg hj
  change HasWeakDbar univ X.finite g at hg
  change HasWeakDbar univ (sphereVectorIn .reciprocal X) j at hj
  have hm : AEStronglyMeasurable g planeArea := by
    simpa using hg.2.2.1.aestronglyMeasurable
  have he : MeasurableEmbedding sphereFinite :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding
  obtain ⟨ν, hν, hνg⟩ := he.exists_measurable_extend hm.stronglyMeasurable_mk.measurable
    (fun _ => inferInstance)
  let β : SphereCoefficient univ := AEEqFun.mk ν
    (hν.aestronglyMeasurable (μ := sphericalArea.restrict univ))
  have hβν : (β : S → ℂ) =ᵐ[sphericalArea] ν := by
    simpa using (AEEqFun.coeFn_mk ν (hν.aestronglyMeasurable (μ := sphericalArea.restrict univ)))
  have hβg : (fun z => β (sphereFinite z)) =ᵐ[planeArea] g := by
    have hβ' : (fun z => β (sphereFinite z)) =ᵐ[planeArea] ν ∘ sphereFinite :=
      (sphere_ae_iff (P := fun p => β p = ν p) (measurableSet_eq_fun β.measurable hν)).1 hβν
    exact (hβ'.trans (Eventually.of_forall (congrFun hνg))).trans hm.ae_eq_mk.symm
  have hgβ : HasWeakDbar univ X.finite (sphereCoefficientIn .finite β) :=
    weakDbar_congr_right hg (by
      change g =ᵐ[planeArea.restrict univ] (fun z => β (sphereFinite z))
      rw [Measure.restrict_univ]
      exact hβg.symm)
  refine ⟨β, ⟨isOpen_univ, ?_⟩, B, hB, ?_⟩
  · intro c
    rw [chart_domain]
    cases c with
    | finite => exact hgβ
    | reciprocal =>
      -- Inversion identifies the representatives off zero in the reciprocal chart.
      have hg' := weakDbar_restrict hgβ inversion.open_target (subset_univ _)
      have hp := YeChenII.Qcweak.vector_dbar inversion inversion_conformal hg'
      have heq := weakDbar_unique
        (weakDbar_restrict hj inversion.open_source (subset_univ _)) hp
        (fun z hz => by
          change z ≠ 0 at hz
          change (if z = 0 then X.atInfinity else -(z ^ 2) * X.finite z⁻¹) =
            X.finite z⁻¹ / deriv inversion z
          rw [ite_eq_right hz, show deriv inversion z = -(z ^ 2)⁻¹ from (hasDerivAt_inv hz).deriv]
          simp [div_eq_mul_inv, mul_comm])
      apply weakDbar_congr_right hj
      have hP : j =ᵐ[planeArea.restrict ({0}ᶜ : Set ℂ)] sphereCoefficientIn .reciprocal β := by
        refine heq.trans ((ae_restrict_mem (isClosed_singleton.isOpen_compl.measurableSet)).mono
          fun z hz => ?_)
        change z ≠ 0 at hz
        simp [planeBeltramiPull, sphereCoefficientIn, inversion]
      simpa only [restrict_compl_singleton, Measure.restrict_univ] using hP
  · apply (sphere_ae_iff (P := fun p => ‖β p‖ ≤ B)
      (measurableSet_le β.measurable.norm measurable_const)).2
    filter_upwards [hβg, hb] with z hz hz'
    simpa [hz] using hz'

end YeChenII.ClVelocityweak
