import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClMoments
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClJump
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Tangent
import Mathlib.Analysis.Calculus.ParametricCircleIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology BigOperators ENNReal

namespace YeChenII
namespace CauchyMoments

private def weightedContour {m : ℕ} (F g : Fin m → ℂ → ℂ) (s : ℝ) (X : ℂ → ℂ) : ℂ :=
  ∑ j, circleIntegral (fun w => g j w * X (F j w)) 0 s

private theorem kernel_remainder {v t : ℂ} (ht : t ≠ 0) (hv : v * t - 1 ≠ 0) :
    1 / (v - t⁻¹) = -t + (-t ^ 2) * v + (-t ^ 3) * v ^ 2 +
      t ^ 4 * (v ^ 3 / (v * t - 1)) := by
  have hd : v - t⁻¹ = (v * t - 1) / t := by field_simp
  rw [hd, div_div_eq_mul_div, one_mul]
  apply (div_eq_iff hv).mpr
  rw [add_mul, add_mul, add_mul, mul_assoc (t ^ 4), div_mul_cancel₀ _ hv]
  ring

private theorem reciprocal_contour {F g : ℂ → ℂ} {s B : ℝ} (hs : 0 ≤ s) (hB : 1 ≤ B)
    (hF : ContinuousOn F (sphere 0 s)) (hg : ContinuousOn g (sphere 0 s))
    (hbound : ∀ w ∈ sphere 0 s, ‖F w‖ ≤ B) :
    AnalyticAt ℂ (fun t => circleIntegral (fun w => g w / (F w * t - 1)) 0 s) 0 := by
  let U := ball (0 : ℂ) (1 / (2 * B))
  have hB₀ : 0 < B := by linarith
  have hU : (0 : ℂ) ∈ U := mem_ball_self (by positivity)
  apply (DifferentiableOn.analyticOnNhd _ isOpen_ball) 0 hU
  intro t ht
  have half (w : ℂ) (hw : w ∈ sphere 0 s) (x : ℂ) (hx : x ∈ U) :
      (1 : ℝ) / 2 ≤ ‖F w * x - 1‖ := by
    have hx' : ‖x‖ < 1 / (2 * B) := by simpa [U, dist_zero_right] using hx
    have hp : ‖F w * x‖ ≤ 1 / 2 := by
      rw [norm_mul]
      calc
        ‖F w‖ * ‖x‖ ≤ B * ‖x‖ := mul_le_mul_of_nonneg_right (hbound w hw) (norm_nonneg _)
        _ ≤ B * (1 / (2 * B)) := mul_le_mul_of_nonneg_left hx'.le hB₀.le
        _ = 1 / 2 := by field_simp
    have he := norm_sub_norm_le (1 : ℂ) (F w * x)
    rw [norm_one, norm_sub_rev] at he
    linarith
  have ne (w : ℂ) (hw : w ∈ sphere 0 s) (x : ℂ) (hx : x ∈ U) :
      F w * x - 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (half w hw x hx))
  have ci (x : ℂ) (hx : x ∈ U) :
      CircleIntegrable (fun w => g w / (F w * x - 1)) 0 s :=
    (hg.div ((hF.mul continuousOn_const).sub continuousOn_const) (fun w hw => ne w hw x hx)).circleIntegrable hs
  let D (x w : ℂ) := -(g w * F w) / (F w * x - 1)^2
  have ci' : CircleIntegrable (D t) 0 s :=
    (((hg.mul hF).neg).div (((hF.mul continuousOn_const).sub continuousOn_const).pow 2)
      (fun w hw => pow_ne_zero _ (ne w hw t ht))).circleIntegrable hs
  refine (?_ : HasDerivAt _ (circleIntegral (D t) 0 s) t).differentiableAt.differentiableWithinAt
  refine (hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
      (F := fun x w => g w / (F w * x - 1)) (F' := D)
      (bound := fun w => ‖g w * F w‖ / (1 / 2)^2) (c := 0) (R := s)
      (isOpen_ball.mem_nhds ht) ?_ (ci t ht) ?_ ?_ ?_ ?_).2
  · filter_upwards [isOpen_ball.mem_nhds ht] with x hx
    simpa only [uIoc_of_le Real.two_pi_pos.le] using (ci x hx).aestronglyMeasurable
  · simpa only [uIoc_of_le Real.two_pi_pos.le] using ci'.aestronglyMeasurable
  · intro w hw x hx
    rw [abs_of_nonneg hs] at hw
    dsimp [D]
    rw [norm_div, norm_neg, norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (half w hw x hx) 2)
  · exact ((hg.mul hF).norm.div_const _).circleIntegrable hs
  · intro w hw x hx
    rw [abs_of_nonneg hs] at hw
    exact ((hasDerivAt_const x (g w)).div
      (((hasDerivAt_id x).const_mul (F w)).sub_const 1) (ne w hw x hx)).congr_deriv (by simp [D])

/-- Subtract the first three kernel terms before passing to the reciprocal coordinate. -/
private theorem reciprocal_expansion {m : ℕ} {F g : Fin m → ℂ → ℂ} {s : ℝ}
    (hs : 0 ≤ s) (hF : ∀ j, ContinuousOn (F j) (sphere 0 s))
    (hg : ∀ j, ContinuousOn (g j) (sphere 0 s))
    (hm : ∀ k : ℕ, k ≤ 2 → weightedContour F g s (fun z => z ^ k) = 0) :
    let q := fun z => ∑ j, circleIntegral (fun w => g j w / (F j w - z)) 0 s
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧
      h =ᶠ[𝓝[≠] (0 : ℂ)] fun t => q t⁻¹ / t ^ 4 := by
  classical
  have hb (j : Fin m) := (isCompact_sphere (0 : ℂ) s).bddAbove_image (hF j).norm
  choose b hb using hb
  let B := max 1 (∑ j, |b j|)
  have hB : 1 ≤ B := le_max_left _ _
  have hB₀ : 0 < B := by linarith
  have hb' (j : Fin m) (w : ℂ) (hw : w ∈ sphere 0 s) : ‖F j w‖ ≤ B :=
    calc
      ‖F j w‖ ≤ b j := hb j ⟨w, hw, rfl⟩
      _ ≤ |b j| := le_abs_self _
      _ ≤ ∑ i, |b i| := Finset.single_le_sum (fun i _ => abs_nonneg (b i)) (Finset.mem_univ j)
      _ ≤ B := le_max_right _ _
  let h (t : ℂ) := ∑ j, circleIntegral (fun w => g j w * F j w ^ 3 / (F j w * t - 1)) 0 s
  refine ⟨h, Finset.analyticAt_fun_sum Finset.univ (fun j _ =>
    reciprocal_contour hs hB (hF j) ((hg j).mul ((hF j).pow 3)) (hb' j)), ?_⟩
  have hev : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ∈ ball (0 : ℂ) (1 / (2 * B)) :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity))
  filter_upwards [hev, self_mem_nhdsWithin] with t ht ht₀
  have tn : t ≠ 0 := ht₀
  have ne (j : Fin m) (w : ℂ) (hw : w ∈ sphere 0 s) : F j w * t - 1 ≠ 0 := by
    have ht' : ‖t‖ < 1 / (2 * B) := by simpa [dist_zero_right] using ht
    have hh : ‖F j w * t‖ < 1 := calc
      ‖F j w * t‖ = ‖F j w‖ * ‖t‖ := norm_mul _ _
      _ ≤ B * ‖t‖ := mul_le_mul_of_nonneg_right (hb' j w hw) (norm_nonneg _)
      _ < B * (1 / (2 * B)) := mul_lt_mul_of_pos_left ht' hB₀
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
    intro he
    rw [sub_eq_zero.mp he, norm_one] at hh
    exact (lt_irrefl _ hh)
  let A (k : ℕ) (j : Fin m) (w : ℂ) := g j w * F j w ^ k
  let R (j : Fin m) (w : ℂ) := g j w * F j w ^ 3 / (F j w * t - 1)
  have hi (k : ℕ) (j : Fin m) : CircleIntegrable (A k j) 0 s :=
    ((hg j).mul ((hF j).pow k)).circleIntegrable hs
  have hr (j : Fin m) : CircleIntegrable (R j) 0 s :=
    (((hg j).mul ((hF j).pow 3)).div (((hF j).mul continuousOn_const).sub continuousOn_const)
      (fun w hw => ne j w hw)).circleIntegrable hs
  have he (j : Fin m) : circleIntegral (fun w => g j w / (F j w - t⁻¹)) 0 s =
      (-t) * circleIntegral (A 0 j) 0 s + (-t ^ 2) * circleIntegral (A 1 j) 0 s +
      (-t ^ 3) * circleIntegral (A 2 j) 0 s + t ^ 4 * circleIntegral (R j) 0 s := by
    let a := fun k : ℕ => -(t ^ (k + 1)) • A k j
    let b := t ^ 4 • R j
    have ha (k) : CircleIntegrable (a k) 0 s := (hi k j).const_smul
    have hbi : CircleIntegrable b 0 s := (hr j).const_smul
    have hadd (x y : ℂ → ℂ) (hx : CircleIntegrable x 0 s) (hy : CircleIntegrable y 0 s) :
        circleIntegral (x + y) 0 s = circleIntegral x 0 s + circleIntegral y 0 s :=
      circleIntegral.integral_add hx hy
    rw [circleIntegral.integral_congr hs (g := a 0 + a 1 + a 2 + b) ?_,
      hadd _ _ (((ha 0).add (ha 1)).add (ha 2)) hbi,
      hadd _ _ ((ha 0).add (ha 1)) (ha 2), hadd _ _ (ha 0) (ha 1)]
    · have hsmul (u : ℂ) (f : ℂ → ℂ) :
          circleIntegral (u • f) 0 s = u * circleIntegral f 0 s :=
        circleIntegral.integral_smul u f 0 s
      simp only [a, b, hsmul, Nat.reduceAdd, pow_one]
    · intro w hw
      change g j w / (F j w - t⁻¹) = _
      rw [div_eq_mul_one_div, kernel_remainder tn (ne j w hw)]
      simp only [a, b, A, R, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.reduceAdd, pow_zero, pow_one]
      ring
  have ez (k : ℕ) (hk : k ≤ 2) : (∑ j, circleIntegral (A k j) 0 s) = 0 := hm k hk
  apply (eq_div_iff (pow_ne_zero _ tn)).mpr
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, ez 0 (by decide), ez 1 (by decide),
    ez 2 (by decide), mul_zero, add_zero, zero_add]
  exact mul_comm _ _

private theorem decay_of_reciprocal {q h : ℂ → ℂ} (ha : AnalyticAt ℂ h 0)
    (he : h =ᶠ[𝓝[≠] (0 : ℂ)] fun t => q t⁻¹ / t ^ 4) :
    q =O[Bornology.cobounded ℂ] fun z => (z ^ 4)⁻¹ := by
  have hb : ∀ᶠ t in 𝓝 (0 : ℂ), ‖h t‖ ≤ ‖h 0‖ + 1 :=
    (ha.continuousAt.norm.eventually_lt_const (by linarith)).mono fun _ hx => hx.le
  apply Asymptotics.IsBigO.of_bound (‖h 0‖ + 1)
  filter_upwards [tendsto_inv₀_cobounded hb, tendsto_inv₀_cobounded' he,
    eventually_cobounded_le_norm (E := ℂ) 1] with z hz hez hz₀
  have hn : z ≠ 0 := by rintro rfl; norm_num at hz₀
  have hp := pow_ne_zero 4 (inv_ne_zero hn)
  change h z⁻¹ = q z⁻¹⁻¹ / (z⁻¹)^4 at hez
  change ‖h z⁻¹‖ ≤ _ at hz
  rw [inv_inv] at hez
  have heq : q z = h z⁻¹ * (z⁻¹)^4 := ((eq_div_iff hp).mp hez).symm
  rw [heq, norm_mul, inv_pow]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

/-- The collars, compact remainder, and exterior tail cover the complement of the contours. -/
private theorem finite_mass {m : ℕ} {F Q : Fin m → ℂ → ℂ} {r R s : ℝ}
    (hF : ∀ j, ContinuousOn (F j) (sphere 0 s)) (hj : HasCauchyJump F Q r R s)
    (hc : cauchyContourSum F Q s =O[Bornology.cobounded ℂ] fun z => (z ^ 4)⁻¹) :
    (∫⁻ z in (⋃ j, F j '' sphere (0 : ℂ) s)ᶜ,
      ENNReal.ofReal ‖cauchyContourSum F Q s z‖ ∂DiskSpec.planeArea) < ∞ := by
  classical
  let C := ⋃ j, F j '' sphere (0 : ℂ) s
  let q := cauchyContourSum F Q s
  let g := fun z : ℂ => ENNReal.ofReal ‖q z‖
  have hC : IsCompact C := isCompact_iUnion fun j => (isCompact_sphere _ _).image_of_continuousOn (hF j)
  have hcover (j : Fin m) : ∃ W : Set ℂ, IsOpen W ∧ F j '' sphere 0 s ⊆ W ∧
      (∫⁻ z in W \ C, g z ∂DiskSpec.planeArea) < ∞ := by
    obtain ⟨a, b, _, has, hsb, _, hWo, _, L, H, _, _, _, _, _, _, hi⟩ := hj.2 j
    refine ⟨F j '' ClRotationSpec.roundAnnulus a b, hWo, image_mono ?_, hi⟩
    intro w hw
    rw [mem_sphere, dist_zero_right] at hw
    exact ⟨hw ▸ has, hw ▸ hsb⟩
  choose W hWo hWC hWint using hcover
  let V := ⋃ j, W j
  have hV : IsOpen V := isOpen_iUnion hWo
  have hCV : C ⊆ V := iUnion_mono hWC
  obtain ⟨B, hB⟩ := hc.bound
  rw [(Filter.hasBasis_cobounded_norm (E := ℂ)).eventually_iff] at hB
  obtain ⟨a, _, ha⟩ := hB
  let T := max 1 a
  let K := closedBall (0 : ℂ) T \ V
  let E := Cᶜ \ closedBall (0 : ℂ) T
  have hk : IsCompact K := (isCompact_closedBall _ _).diff hV
  have hKC : K ⊆ Cᶜ := fun z hz hzC => hz.2 (hCV hzC)
  have hki : (∫⁻ z in K, g z ∂DiskSpec.planeArea) < ∞ := by
    change (∫⁻ z in K, ENNReal.ofReal ‖q z‖ ∂volume) < ∞
    exact (((hj.1.mono hKC).continuousOn.integrableOn_compact hk).norm.lintegral_lt_top)
  have hvi : (∫⁻ z in ⋃ j, W j \ C, g z ∂DiskSpec.planeArea) < ∞ := by
    apply (lintegral_iUnion_le (fun j => W j \ C) g).trans_lt
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun j _ => hWint j
  have hei : (∫⁻ z in E, g z ∂DiskSpec.planeArea) < ∞ := by
    let G : ℂ → ℝ := fun z => max 0 B * (((1 : ℝ) + ‖z‖ ^ 2) ^ (2 : ℕ))⁻¹ * 4
    have hi : Integrable G DiskSpec.planeArea := by
      have hh := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℂ)) (r := 4) (by
        norm_num [Complex.finrank_real_complex])
      have heq : ∀ z : ℂ, ((1 : ℝ) + ‖z‖ ^ 2) ^ (-(4 : ℝ) / 2) =
          (((1 : ℝ) + ‖z‖ ^ 2) ^ (2 : ℕ))⁻¹ := by
        intro z
        rw [show -(4 : ℝ) / 2 = -(2 : ℝ) by norm_num, Real.rpow_neg (by positivity)]
        norm_cast
      simp only [heq] at hh
      exact (hh.const_mul (max 0 B)).mul_const 4
    refine (lintegral_mono_ae (g := fun z => ENNReal.ofReal ‖G z‖) ?_).trans_lt
      hi.integrableOn.norm.lintegral_lt_top
    refine (ae_restrict_iff' (hC.isClosed.isOpen_compl.measurableSet.diff measurableSet_closedBall)).2
      (Eventually.of_forall fun z hz => ?_)
    apply ENNReal.ofReal_le_ofReal
    have hzT : T < ‖z‖ := by
      exact lt_of_not_ge (fun h => hz.2 (by simpa [dist_zero_right] using h))
    have hz1 : 1 ≤ ‖z‖ := (le_max_left 1 a).trans hzT.le
    have hq := ha (show z ∈ {x | a ≤ ‖x‖} from (le_max_right 1 a).trans hzT.le)
    rw [norm_inv, norm_pow] at hq
    have hpos : 0 < ‖z‖ := zero_lt_one.trans_le hz1
    have hG : 0 ≤ G z := by dsimp [G]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hG]
    apply hq.trans
    apply (mul_le_mul_of_nonneg_right (le_max_right 0 B) (inv_nonneg.mpr (by positivity))).trans
    dsimp [G]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (le_max_left 0 B)
    rw [inv_eq_one_div, ← div_eq_inv_mul]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hx := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hz1 2
    have hx' : (1 : ℝ) ≤ ‖z‖ ^ 2 := by simpa only [one_pow] using hx
    calc
      1 * (1 + ‖z‖ ^ 2) ^ 2 = (1 + ‖z‖ ^ 2) ^ 2 := one_mul _
      _ ≤ (2 * ‖z‖ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [hx']) _
      _ = 4 * ‖z‖ ^ 4 := by ring
  have hs : Cᶜ ⊆ K ∪ ((⋃ j, W j \ C) ∪ E) := by
    intro z hz
    by_cases hzB : z ∈ closedBall (0 : ℂ) T
    · by_cases hzV : z ∈ V
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hzV
        exact Or.inr (Or.inl (mem_iUnion.mpr ⟨j, hj, hz⟩))
      · exact Or.inl ⟨hzB, hzV⟩
    · exact Or.inr (Or.inr ⟨hz, hzB⟩)
  apply (lintegral_mono_set hs).trans_lt
  exact (lintegral_union_le g _ _).trans_lt <| ENNReal.add_lt_top.mpr
    ⟨hki, (lintegral_union_le g _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hvi, hei⟩)⟩

open D12Complex (SphereCoordinate sphereCoordinate)
open D12Complex.Mobius DiskSpec ClSectionSpec ClDimensionSpec CoefficientSpec
open RatdefsSpec (Rat)
open GermSpec (Model Holomorphic)

open private degreeCoordinate_source coordinate_target coordinate_open coordinate_inverse_continuous
  tangentChange_self differential_change deriv_chart_comp from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSection
open private chartMap_analytic ramificationOrder_pos_iff_critical from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClDimension
open private biholomorphic_deriv_product plane_chart_analytic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Annulus
open private analytic_dslope from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClJump

private theorem mobius_deriv_ne_zero {M : Coefficients} (hM : Regular M)
    {p : S} {c e : SphereCoordinate}
    (hc : p ∈ (sphereCoordinate c).source) (he : mobiusMap M p ∈ (sphereCoordinate e).source) :
    deriv (ClSectionSpec.sphereMapIn (mobiusMap M) c e) (sphereCoordinate c p) ≠ 0 := by
  have h := biholomorphic_deriv_product (M := .sphere) (N := .sphere)
    (mobiusMap_holomorphic M hM) (mobiusMap_holomorphic _ (regular_inverseCoefficients _ hM))
    (mapsTo_univ _ _) (fun _ _ => (mobiusMap_inverse M hM).1 _) (mem_univ p) hc he
  exact right_ne_zero_of_mul (h.trans_ne one_ne_zero)

private def transportedField {d : ℕ} (f : Rat d) (M : Coefficients) (X : CoefficientSpec.SphereVectorField) :
    S → ℂ :=
  fun p => if ClDimensionSpec.ramificationOrder f.val p = 0 then
    ClSectionSpec.vectorFieldSection X (mobiusMap M p) / ClSectionSpec.sphereDifferential (mobiusMap M) p else 0

private theorem transportedField_in {d : ℕ} {f : Rat d} {M : Coefficients} (hM : Regular M)
    (X : CoefficientSpec.SphereVectorField) {p : S} (hp : ClDimensionSpec.ramificationOrder f.val p = 0)
    {c e : SphereCoordinate} (hc : p ∈ (sphereCoordinate c).source)
    (he : mobiusMap M p ∈ (sphereCoordinate e).source) :
    ClDimensionSpec.fieldIn c (transportedField f M X) (sphereCoordinate c p) =
      CoefficientSpec.sphereVectorIn e X (sphereCoordinate e (mobiusMap M p)) /
      deriv (ClSectionSpec.sphereMapIn (mobiusMap M) c e) (sphereCoordinate c p) := by
  let g := mobiusMap M
  have hnum := vectorFieldSection_in X e (sphereCoordinate e (g p))
  simp only [ClSectionSpec.sectionIn, ClSectionSpec.sectionValueIn, id_eq] at hnum
  have hder := differential_change ((mobiusMap_holomorphic M hM).2 _ trivial) hc he
  have h1 := mobius_deriv_ne_zero hM (degreeCoordinate_source p) (degreeCoordinate_source (g p))
  have h2 := mobius_deriv_ne_zero hM hc he
  change ClSectionSpec.sphereDifferential g p ≠ 0 at h1
  rw [← hnum]
  simp only [ClDimensionSpec.fieldIn, ClSectionSpec.sectionIn, ClSectionSpec.sectionValueIn, (sphereCoordinate c).left_inv hc, id_eq,
    transportedField, ite_eq_left hp]
  rw [← mul_div_assoc]
  apply (div_eq_div_iff h1 h2).mpr
  rw [(sphereCoordinate c).left_inv hc, (sphereCoordinate e).left_inv he]
  change ClSectionSpec.tangentChange (DegreeDefsSpec.degreeCoordinate p) c p * ClSectionSpec.vectorFieldSection X (g p) *
      deriv (ClSectionSpec.sphereMapIn g c e) (sphereCoordinate c p) =
    (ClSectionSpec.tangentChange (DegreeDefsSpec.degreeCoordinate (g p)) e (g p) * ClSectionSpec.vectorFieldSection X (g p)) *
      ClSectionSpec.sphereDifferential g p
  linear_combination -ClSectionSpec.vectorFieldSection X (g p) * hder

/-- Pullback by a Möbius coordinate preserves the local meromorphic pole bounds. -/
private theorem transport_mem {d : ℕ} {f : Rat d} (hd : 2 ≤ d) {M : Coefficients} (hM : Regular M)
    (X : CoefficientSpec.SphereVectorField)
    (hX : ∀ p : S, let y := mobiusMap M p
      let e := DegreeDefsSpec.degreeCoordinate y
      let b := sphereCoordinate e y
      let k := ClDimensionSpec.ramificationOrder f.val p
      ∃ H : ℂ → ℂ, AnalyticAt ℂ H b ∧
        ∀ᶠ z in 𝓝 b, (k = 0 ∨ z ≠ b) → H z = (z - b)^k * CoefficientSpec.sphereVectorIn e X z) :
    transportedField f M X ∈ ClDimensionSpec.fieldsWithPoleBounds (ClDimensionSpec.ramificationOrder f.val) := by
  classical
  obtain ⟨crit, hcrit, _⟩ := rat_total_ramification hd f
  refine ⟨fun p hp => by simp [transportedField, hp.ne'], fun p => ?_⟩
  let g := mobiusMap M
  let c := DegreeDefsSpec.degreeCoordinate p
  let e := DegreeDefsSpec.degreeCoordinate (g p)
  let a := sphereCoordinate c p
  let b := sphereCoordinate e (g p)
  let k := ClDimensionSpec.ramificationOrder f.val p
  let P := ClSectionSpec.sphereMapIn g c e
  have hc := degreeCoordinate_source p
  have he := degreeCoordinate_source (g p)
  have hleft : (sphereCoordinate c).symm a = p := (sphereCoordinate c).left_inv hc
  have hab : P a = b := by simp only [P, ClSectionSpec.sphereMapIn, hleft, b]
  have hMa := (mobiusMap_holomorphic M hM).2 p trivial
  have hP : AnalyticAt ℂ P a := chartMap_analytic hMa hc he
  have hdP : deriv P a ≠ 0 := mobius_deriv_ne_zero hM hc he
  have hds : AnalyticAt ℂ (dslope P a) a :=
    analytic_dslope (A := {a}) (a := a) (fun _ hx => (mem_singleton_iff.mp hx).symm ▸ hP) a (mem_singleton a)
  have hds₀ : dslope P a a ≠ 0 := by simpa only [dslope_same] using hdP
  obtain ⟨H, hHa, hH⟩ := hX p
  change AnalyticAt ℂ H b at hHa
  have hcc : ContinuousAt (sphereCoordinate c).symm a :=
    (coordinate_inverse_continuous c).continuousAt
  have hcE : ∀ᶠ z in 𝓝 a, (sphereCoordinate c).symm z ∈ (sphereCoordinate c).source :=
    Eventually.of_forall fun z => (sphereCoordinate c).map_target (coordinate_target c z)
  have heP : (g ∘ (sphereCoordinate c).symm) a ∈ (sphereCoordinate e).source := by
    simpa only [Function.comp_apply, hleft] using he
  have heE : ∀ᶠ z in 𝓝 a, g ((sphereCoordinate c).symm z) ∈ (sphereCoordinate e).source :=
    (hMa.1.comp_of_eq hcc hleft) ((coordinate_open e).mem_nhds heP)
  have hcritE : ∀ᶠ z in 𝓝 a, (sphereCoordinate c).symm z ∉ (↑(crit.erase p) : Set S) := by
    have hn : p ∉ (↑(crit.erase p) : Set S) := by simp
    exact hcc (by rw [hleft]; exact (crit.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds hn)
  have hH' := (hP.continuousAt.tendsto.trans (show 𝓝 (P a) ≤ 𝓝 b by rw [hab])) hH
  have hdsE := hds.continuousAt.eventually_ne hds₀
  have hdE := hP.deriv.continuousAt.eventually_ne hdP
  refine ⟨fun z => H (P z) / (dslope P a z ^ k * deriv P z),
    ((hHa.comp_of_eq hP hab).div ((hds.pow k).mul hP.deriv) (mul_ne_zero (pow_ne_zero _ hds₀) hdP)), ?_⟩
  filter_upwards [hcE, heE, hcritE, hH', hdsE, hdE] with z hzc hze hzcrit hzH hzds hzd using fun hz => by
    let p' := (sphereCoordinate c).symm z
    have hc' : sphereCoordinate c p' = z := (sphereCoordinate c).right_inv (coordinate_target c z)
    have hp' : p' = p → z = a := fun h => hc'.symm.trans (congrArg (sphereCoordinate c) h)
    have hreg : ClDimensionSpec.ramificationOrder f.val p' = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hh
      have hmem := (hcrit p').mpr ((ramificationOrder_pos_iff_critical _ _).mp hh)
      by_cases hep : p' = p
      · rcases hz with hz | hz
        · exact hh.ne' (hep.symm ▸ hz)
        · exact hz (hp' hep)
      · exact hzcrit (Finset.mem_erase.mpr ⟨hep, hmem⟩)
    have hnz : z ≠ a → P z ≠ b := by
      intro hn h
      apply hn
      apply hp'
      apply (mobiusMap_bijective M hM).1
      apply (sphereCoordinate e).injOn hze he
      exact h
    have heq := transportedField_in hM X hreg hzc hze
    rw [hc'] at heq
    change ClDimensionSpec.fieldIn c (transportedField f M X) z = CoefficientSpec.sphereVectorIn e X (P z) / deriv P z at heq
    change H (P z) / (dslope P a z ^ k * deriv P z) =
      (z - a)^k * ClDimensionSpec.fieldIn c (transportedField f M X) z
    rw [heq, hzH (hz.imp_right hnz)]
    have hPz : P z - b = (z - a) * dslope P a z := by
      by_cases hz' : z = a
      · simp [hz', hab]
      · rw [dslope_of_ne _ hz', slope_def_module, smul_eq_mul, ← hab]
        field_simp [sub_ne_zero.mpr hz']
    rw [hPz, mul_pow]
    field_simp
    ring

private def monomialField (n : ℕ) : CoefficientSpec.SphereVectorField :=
  ⟨fun z => z ^ n, if n = 2 then -1 else 0⟩

private def poleField (a : ℂ) : CoefficientSpec.SphereVectorField :=
  ⟨fun z => 1 / (z - a), 0⟩

private theorem monomial_analytic (n : ℕ) (hn : n ≤ 2) (p : S) :
    AnalyticAt ℂ (CoefficientSpec.sphereVectorIn (DegreeDefsSpec.degreeCoordinate p) (monomialField n))
      (sphereCoordinate (DegreeDefsSpec.degreeCoordinate p) p) := by
  cases p using OnePoint.rec with
  | infty =>
    rw [show DegreeDefsSpec.degreeCoordinate (OnePoint.infty : S) = .reciprocal by
      have h : (OnePoint.infty : S) = DiskSpec.sphereInfty := rfl
      simp only [DegreeDefsSpec.degreeCoordinate, h, ite_true]]
    change AnalyticAt ℂ (fun z : ℂ => if z = 0 then (monomialField n).atInfinity
      else -(z ^ 2) * z⁻¹ ^ n) 0
    have he : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases he with rfl | rfl | rfl
    · convert (analyticAt_id (z := (0 : ℂ))).pow 2 |>.neg using 1
      funext z
      by_cases hz : z = 0 <;> simp [monomialField, hz]
    · refine (analyticAt_id (z := (0 : ℂ))).neg.congr (Eventually.of_forall fun z => ?_)
      by_cases hz : z = 0
      · simp [hz, monomialField]
      · simp only [hz, ite_false, pow_one, Pi.neg_apply, id_eq]
        field_simp
    · refine (analyticAt_const (v := (-1 : ℂ))).congr (Eventually.of_forall fun z => ?_)
      by_cases hz : z = 0
      · simp [hz, monomialField]
      · simp only [hz, ite_false]
        field_simp
  | coe z =>
    rw [show DegreeDefsSpec.degreeCoordinate (↑z : S) = .finite from by
      have h : (↑z : S) ≠ DiskSpec.sphereInfty := OnePoint.coe_ne_infty z
      simp only [DegreeDefsSpec.degreeCoordinate, ite_eq_right h]]
    exact analyticAt_id.pow n

private theorem pole_analytic_reciprocal (a : ℂ) :
    AnalyticAt ℂ (CoefficientSpec.sphereVectorIn .reciprocal (poleField a)) 0 := by
  have h : AnalyticAt ℂ (fun t : ℂ => -(t ^ 3) / (1 - a * t)) 0 :=
    (analyticAt_id.pow 3).neg.div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (by simp)
  apply h.congr
  have he : ∀ᶠ t : ℂ in 𝓝 0, 1 - a * t ≠ 0 :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.eventually_ne (by simp)
  filter_upwards [he] with t ht
  by_cases hn : t = 0
  · simp [hn, CoefficientSpec.sphereVectorIn, poleField]
  have hn' : t⁻¹ - a ≠ 0 := by
    intro hh
    have h' := congrArg (fun x : ℂ => x * t) (sub_eq_zero.mp hh)
    exact ht (sub_eq_zero.mpr (by simpa [hn] using h'))
  simp only [CoefficientSpec.sphereVectorIn, poleField, hn, ite_false]
  field_simp

private theorem pole_transport_mem {d : ℕ} {f : Rat d} (hd : 2 ≤ d)
    {M : Coefficients} (hM : Regular M) {p₀ : S}
    (hp₀ : p₀ ∈ DegreeDefsSpec.criticalSet univ f.val) (hf₀ : mobiusMap M p₀ ≠ sphereInfty) :
    transportedField f M (poleField (finiteChart (mobiusMap M p₀))) ∈
      ClDimensionSpec.fieldsWithPoleBounds (ClDimensionSpec.ramificationOrder f.val) := by
  let a := finiteChart (mobiusMap M p₀)
  apply transport_mem hd hM
  intro p
  dsimp only
  let k := ClDimensionSpec.ramificationOrder f.val p
  let y := mobiusMap M p
  let e := DegreeDefsSpec.degreeCoordinate y
  let b := sphereCoordinate e y
  change ∃ H : ℂ → ℂ, AnalyticAt ℂ H b ∧
    ∀ᶠ z in 𝓝 b, (k = 0 ∨ z ≠ b) → H z = (z - b)^k * CoefficientSpec.sphereVectorIn e (poleField a) z
  by_cases hy : y = sphereInfty
  · have he : e = .reciprocal := by simp [e, DegreeDefsSpec.degreeCoordinate, hy]
    have hb : b = 0 := by
      change sphereCoordinate e y = 0
      rw [he, hy]
      rfl
    rw [he, hb]
    exact ⟨fun z => (z - 0)^k * CoefficientSpec.sphereVectorIn .reciprocal (poleField a) z,
      ((analyticAt_id.sub analyticAt_const).pow k).mul (pole_analytic_reciprocal a),
      Eventually.of_forall fun _ _ => rfl⟩
  have he : e = .finite := by simp [e, DegreeDefsSpec.degreeCoordinate, hy]
  rw [he]
  change ∃ H : ℂ → ℂ, AnalyticAt ℂ H b ∧
    ∀ᶠ z in 𝓝 b, (k = 0 ∨ z ≠ b) → H z = (z - b)^k * (1 / (z - a))
  by_cases hba : b = a
  · have hpp : p = p₀ := (mobiusMap_bijective M hM).1
      (finiteChart.injOn hy hf₀ (by change sphereCoordinate .finite y = a; simpa only [b, he] using hba))
    have hk : 0 < k := (ramificationOrder_pos_iff_critical _ _).mpr (hpp.symm ▸ hp₀)
    refine ⟨fun z => (z - b)^(k - 1), (analyticAt_id.sub analyticAt_const).pow _, ?_⟩
    apply Eventually.of_forall
    intro z hz
    have hn : z - b ≠ 0 := sub_ne_zero.mpr (hz.resolve_left hk.ne')
    rw [← hba, mul_one_div, ← Nat.sub_add_cancel hk, pow_succ, mul_div_cancel_right₀ _ hn]
    simp
  · exact ⟨fun z => (z - b)^k * (1 / (z - a)),
      ((analyticAt_id.sub analyticAt_const).pow k).mul
        (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hba)),
      Eventually.of_forall fun _ _ => rfl⟩

open ClAnnulusdefsSpec
open ClRotationSpec (roundAnnulus)
open private circle_mem sphereFinite_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClJump

/-- Express the intrinsic tangent functional in the finite coordinate of the Cauchy kernel. -/
private theorem moments_in_chart {d m : ℕ} {f : Rat d} {U : Set S}
    {r R s : ℝ} {φ : ℂ → S} {ψ : S → ℂ} {lam : ℂ}
    (hd : 2 ≤ d) (ha : IsRotationAnnulusChart f U m r R φ ψ lam)
    (hs : IsAnnulusContourRadius f m φ r R s)
    (hz : ∀ Y : ClSectionSpec.holomorphicSections f.val, ClAnnulusdefsSpec.annulusRotationFunctional f m φ r R s Y = 0)
    {M : Coefficients} (hM : Regular M)
    (hMfinite : ∀ j (p : S), p ∈ ClAnnulusdefsSpec.annulusCycleDomain (m := m) f φ r R j →
      mobiusMap M p ≠ sphereInfty) :
    let F := jumpChart (m := m) f φ M
    let Q := jumpCoefficient (m := m) f φ r R M
    let g := fun j w => Q j (F j w) * deriv (F j) w
    (∀ j, ContinuousOn (F j) (sphere 0 s) ∧ ContinuousOn (g j) (sphere 0 s)) ∧
      ∀ X : CoefficientSpec.SphereVectorField, transportedField f M X ∈ ClDimensionSpec.fieldsWithPoleBounds (ClDimensionSpec.ramificationOrder f.val) →
        weightedContour F g s X.finite = 0 := by
  classical
  let A := roundAnnulus r R
  let V := ClAnnulusdefsSpec.annulusCycleDomain (m := m) f φ r R
  let F₀ := ClAnnulusdefsSpec.annulusCycleChart (m := m) f φ
  let H₀ := ClAnnulusdefsSpec.annulusCycleInverse (m := m) f φ r R
  let F := jumpChart (m := m) f φ M
  let Q := jumpCoefficient (m := m) f φ r R M
  let B := mobiusMap (inverseCoefficients M) ∘ sphereFinite
  let H := fun j => H₀ j ∘ B
  have hcycle := annulusCycle_conformal ha
  have hgeom := annulusContours_geometry ha hs
  have hMinv := (mobiusMap_inverse M hM).1
  have hMr := mobiusMap_holomorphic M hM
  have hB : Holomorphic (M := .plane) (N := .sphere) univ B :=
    Germs.holomorphic_comp sphereFinite_holomorphic
      (mobiusMap_holomorphic _ (regular_inverseCoefficients M hM)) (mapsTo_univ _ _)
  have hBcont : Continuous B := continuous_iff_continuousAt.mpr fun z => (hB.2 z trivial).1
  have hFV (j : Fin m) : MapsTo (F₀ j) A (V j) := (hcycle.2 j).2.2.2.1
  have hBF (j : Fin m) {w : ℂ} (hw : w ∈ A) : B (F j w) = F₀ j w := by
    have hf : mobiusMap M (F₀ j w) ∈ finiteChart.source := hMfinite j _ (hFV j hw)
    change mobiusMap (inverseCoefficients M)
      (finiteChart.symm (finiteChart (mobiusMap M (F₀ j w)))) = _
    rw [finiteChart.left_inv hf]
    exact hMinv _
  have hF (j : Fin m) : AnalyticOnNhd ℂ (F j) A := by
    have hG : Holomorphic (M := .plane) (N := .sphere) A (mobiusMap M ∘ F₀ j) :=
      Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere) (hcycle.2 j).2.1 hMr (mapsTo_univ _ _)
    intro w hw
    exact plane_chart_analytic hG hw (c := .finite) (hMfinite j _ (hFV j hw))
  have hHA (j : Fin m) : AnalyticOnNhd ℂ (H j) (B ⁻¹' V j) := by
    have hHo := (hcycle.2 j).2.2.1
    have ho := hHo.1.preimage hBcont
    have hc : Holomorphic (M := .plane) (N := .sphere) (B ⁻¹' V j) B :=
      ⟨ho, fun z _ => hB.2 z trivial⟩
    have hh : Holomorphic (M := .plane) (N := .plane) (B ⁻¹' V j) (H j) :=
      Germs.holomorphic_comp hc hHo (fun _ hz => hz)
    exact DifferentiableOn.analyticOnNhd (fun z hz => (hh.2 z hz).differentiableWithinAt) ho
  have hQA (j : Fin m) (w : ℂ) (hw : w ∈ A) : AnalyticAt ℂ (Q j) (F j w) := by
    have hHa := hHA j (F j w) (by change B (F j w) ∈ V j; rw [hBF j hw]; exact hFV j hw)
    have hH : H j (F j w) = w := by
      change H₀ j (B (F j w)) = w
      rw [hBF j hw]
      exact (hcycle.2 j).2.2.2.2.2.1.1 hw
    have hn : H j (F j w) ≠ 0 := by rw [hH]; exact norm_pos_iff.mp (ha.2.1.trans_lt hw.1)
    exact (hHa.deriv.div hHa hn).pow 2
  have hsub : sphere (0 : ℂ) s ⊆ A := circle_mem hs.1 hs.2.1
  refine ⟨fun j => ⟨((hF j).mono hsub).continuousOn, ?_⟩, ?_⟩
  · apply AnalyticOnNhd.continuousOn (𝕜 := ℂ)
    exact fun w hw => ((hQA j w (hsub hw)).comp (hF j w (hsub hw))).mul (hF j w (hsub hw)).deriv
  · intro X hX
    obtain ⟨E, hE⟩ := sections_divide_differential hd f
    let Y : ClSectionSpec.holomorphicSections f.val := E.symm ⟨transportedField f M X, hX⟩
    have hY (p : S) (hp : ClDimensionSpec.ramificationOrder f.val p = 0) :
        Y.val p / ClSectionSpec.sphereDifferential f.val p = transportedField f M X p := by
      have he := hE Y p hp
      rw [E.apply_symm_apply] at he
      exact he.symm
    have hsum := hz Y
    have hc0 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    suffices he : ∀ j, ClAnnulusdefsSpec.annulusContourIntegral (F₀ j) s
        (ClQuadSpec.sphereQuadraticContract (ClAnnulusdefsSpec.annulusCycleQuadratic f φ r R j)
          (ClAnnulusdefsSpec.annulusTangentQuotient f Y.val)) =
      circleIntegral (fun w => (Q j (F j w) * deriv (F j) w) * X.finite (F j w)) 0 s by
      unfold ClAnnulusdefsSpec.annulusRotationFunctional at hsum
      simp only [mul_eq_zero, inv_eq_zero, hc0, false_or] at hsum
      unfold weightedContour
      refine Eq.trans (Finset.sum_congr rfl (fun j _ => (he j).symm)) hsum
    intro j
    unfold ClAnnulusdefsSpec.annulusContourIntegral
    apply circleIntegral.integral_congr (ha.2.1.trans hs.1.le)
    intro w hw
    let p := F₀ j w
    let c := DegreeDefsSpec.degreeCoordinate p
    let a := sphereCoordinate c p
    let P := (sphereCoordinate c) ∘ F₀ j
    let T := ClSectionSpec.sphereMapIn (mobiusMap M) c .finite
    let D := deriv T a
    have hwa := hsub hw
    have hpV : p ∈ V j := hFV j hwa
    have hp : p ∈ (sphereCoordinate c).source := degreeCoordinate_source p
    have hm : mobiusMap M p ∈ (sphereCoordinate .finite).source := hMfinite j _ hpV
    have hcrit : p ∉ DegreeDefsSpec.criticalSet univ f.val :=
      fun hh => Set.disjoint_left.mp (hgeom.2 j).2.2.2.2.1 ⟨w, hw, rfl⟩ hh
    have hreg : ClDimensionSpec.ramificationOrder f.val p = 0 :=
      Nat.eq_zero_of_not_pos (fun hh => hcrit ((ramificationOrder_pos_iff_critical _ _).mp hh))
    have hTA : AnalyticAt ℂ T a := chartMap_analytic (hMr.2 p trivial) hp hm
    have hD : D ≠ 0 := mobius_deriv_ne_zero hM hp hm
    have hPa := plane_chart_analytic (hcycle.2 j).2.1 hwa hp
    have hder : deriv (F j) w = D * deriv P w :=
      deriv_chart_comp ((hcycle.2 j).2.1.2 w hwa).1 hp hPa.differentiableAt hTA.differentiableAt
    have hT : T a = F j w := by
      change finiteChart (mobiusMap M ((sphereCoordinate c).symm (sphereCoordinate c p))) = _
      rw [(sphereCoordinate c).left_inv hp]
      rfl
    have hTa := hHA j (F j w) (by change B (F j w) ∈ V j; rw [hBF j hwa]; exact hpV)
    have hm' : (mobiusMap M ∘ (sphereCoordinate c).symm) a ∈
        (sphereCoordinate .finite).source := by
      simpa only [a, Function.comp_apply, (sphereCoordinate c).left_inv hp] using hm
    have hHe : H₀ j ∘ (sphereCoordinate c).symm =ᶠ[𝓝 a] H j ∘ T := by
      have eh : ∀ᶠ z in 𝓝 a, mobiusMap M ((sphereCoordinate c).symm z) ∈ finiteChart.source :=
        ((hMr.2 p trivial).1.comp_of_eq (coordinate_inverse_continuous c).continuousAt
          ((sphereCoordinate c).left_inv hp)) ((coordinate_open .finite).mem_nhds hm')
      filter_upwards [eh] with z hz'
      change H₀ j ((sphereCoordinate c).symm z) = H₀ j
        (mobiusMap (inverseCoefficients M)
          (finiteChart.symm (finiteChart (mobiusMap M ((sphereCoordinate c).symm z)))))
      rw [finiteChart.left_inv hz', hMinv]
    have hHder : deriv (H₀ j ∘ (sphereCoordinate c).symm) a = deriv (H j) (F j w) * D := by
      rw [hHe.deriv_eq, deriv_comp a (hT ▸ hTa.differentiableAt) hTA.differentiableAt, hT]
    have hZ := transportedField_in hM X hreg hp hm
    rw [show ClDimensionSpec.fieldIn c (transportedField f M X) a = transportedField f M X p by
      simp [ClDimensionSpec.fieldIn, ClSectionSpec.sectionIn, ClSectionSpec.sectionValueIn, c, a, (sphereCoordinate c).left_inv hp,
        tangentChange_self c p]] at hZ
    change transportedField f M X p = X.finite (F j w) / D at hZ
    dsimp only
    rw [dite_eq_left hpV]
    change ((deriv (H₀ j ∘ (sphereCoordinate c).symm) a / H₀ j p)^2 *
      ClSectionSpec.vectorFieldSection (ClAnnulusdefsSpec.annulusTangentQuotient f Y.val) p) *
        deriv P w = _
    have htq : ClSectionSpec.vectorFieldSection (ClAnnulusdefsSpec.annulusTangentQuotient f Y.val) =
        fun p => Y.val p / ClSectionSpec.sphereDifferential f.val p :=
      ClSectionSpec.sphereVectorFieldEquiv.right_inv _
    rw [hHder, htq]
    dsimp only
    rw [hY p hreg, hZ, hder]
    have hden : H j (F j w) = H₀ j p := congrArg (H₀ j) (hBF j hwa)
    change _ = (((deriv (H j) (F j w) / H j (F j w))^2 * (D * deriv P w)) *
      X.finite (F j w))
    rw [hden]
    field_simp

end CauchyMoments

open CauchyMoments in
theorem annulusCauchyMoments : ClMomentsSpec.annulusCauchyMoments_type := by
  intro d m f U r R s φ ψ multiplier hd ha hs hz
  obtain ⟨M, hM, hcrit, hMfinite, hj⟩ := annulusCauchyJump hd ha hs
  refine ⟨M, hM, hcrit, hMfinite, hj, ?_⟩
  let F := jumpChart (m := m) f φ M
  let Q := jumpCoefficient (m := m) f φ r R M
  let g := fun j w => Q j (F j w) * deriv (F j) w
  let q := cauchyContourSum F Q s
  obtain ⟨hc, ht⟩ := moments_in_chart hd ha hs hz hM hMfinite
  have hs₀ := ha.2.1.trans hs.1.le
  have hm (n : ℕ) (hn : n ≤ 2) : weightedContour F g s (fun z => z ^ n) = 0 := by
    apply ht (monomialField n)
    apply transport_mem hd hM
    intro p
    refine ⟨_, ((analyticAt_id.sub analyticAt_const).pow _).mul
      (monomial_analytic n hn (D12Complex.Mobius.mobiusMap M p)), Eventually.of_forall fun _ _ => rfl⟩
  obtain ⟨h₀, ha₀, he₀⟩ := reciprocal_expansion hs₀ (fun j => (hc j).1) (fun j => (hc j).2) hm
  let k : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  let h := fun z => k * h₀ z
  have hh : AnalyticAt ℂ h 0 := analyticAt_const.mul ha₀
  have he : h =ᶠ[𝓝[≠] (0 : ℂ)] fun t => q t⁻¹ / t ^ 4 := by
    filter_upwards [he₀] with t ht'
    dsimp [h, q, cauchyContourSum, ClJumpSpec.cauchyContourSum, cauchyContour, ClJumpSpec.cauchyContour]
    rw [ht', ← mul_div_assoc]
  have ho := decay_of_reciprocal hh he
  refine ⟨ho, ?_, h, hh, he, finite_mass (fun j => (hc j).1) hj ho⟩
  intro p hp
  have hzero := ht (poleField (DiskSpec.finiteChart (D12Complex.Mobius.mobiusMap M p)))
    (pole_transport_mem hd hM hp (hcrit p hp))
  change k * (∑ j, circleIntegral (fun w => g j w /
    (F j w - DiskSpec.finiteChart (D12Complex.Mobius.mobiusMap M p))) 0 s) = 0
  rw [show (∑ j, circleIntegral (fun w => g j w /
    (F j w - DiskSpec.finiteChart (D12Complex.Mobius.mobiusMap M p))) 0 s) =
      weightedContour F g s (poleField
        (DiskSpec.finiteChart (D12Complex.Mobius.mobiusMap M p))).finite by
      simp [weightedContour, poleField, div_eq_mul_inv], hzero, mul_zero]

end YeChenII
