import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LineSuperharmonic
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LineLimits
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0501
import MathGenome.Internal.RiemannianGeometry01.Geo0701.WeakGradient
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false

namespace Geo0701.LineSuperharmonic

open Set Filter TopologicalSpace MeasureTheory
open scoped ENNReal Topology
open SmoothManifolds.AtlasData SmoothManifolds.BundleOperationsData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CurvatureData P202.CompletenessData P202.CompleteExponentialData P202.ScalarData
open Geo0701.WeakLaplacianSpec
open P202.Geometry.GreenDivergenceCore (divergence_support divergence_continuous)
open private gradient_support_subset from MathGenome.Internal.RiemannianGeometry01.Geo0701.WeakGradient

universe u

private theorem locallyLipschitz_of_distance_bound
    {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (f : M → ℝ)
    (hf : ∀ x y, |f x - f y| ≤ lengthDistance g x y) :
    locallyLipschitz g ⊤ f := by
  intro p hp
  exact ⟨⊤, hp, le_rfl, 1, fun x _ y _ => by simpa using hf x y⟩

private theorem comparisonBall_zero
    {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (p : M) :
    Specs.Geo0701.C0501.comparisonBall g p 0 = ⊤ := by
  apply Opens.ext
  ext x
  change ENNReal.ofReal (lengthDistance g p x) < Specs.Geo0701.ModelFunctions.bValue 0 ↔ x ∈ Set.univ
  simp [Specs.Geo0701.ModelFunctions.bValue, P202.PolarIntegrationData.rho]

private theorem comparisonCotangent_zero (r : ℝ) :
    Specs.Geo0701.ModelFunctions.comparisonCotangentValue 0 r = r⁻¹ := by
  simp [Specs.Geo0701.ModelFunctions.comparisonCotangentValue,
    P202.ConstantCurvaturePolarData.c, P202.ConstantCurvaturePolarData.s, one_div]

theorem busemann_superharmonic : Specs.Geo0701.LineSuperharmonic.busemann_superharmonicType.{u} := by
  intro n M _ _ S g hn hcomplete C hC R hR hRic q hq forward
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let μ := P202.CutNullData.volume g
  let _ : IsFiniteMeasureOnCompacts μ :=
    ⟨fun K hK => (P202.Geometry.PolarVolumeIntegration.volume_properties g).2.1 K hK⟩
  let b := LineLimits.busemann g q forward
  let f := LineLimits.distanceMinusTime g q forward
  let p : ℝ → M := fun t => linePosition q (if forward then t else -t)
  let o := linePosition q 0
  have hn' : 1 ≤ n := by omega
  obtain ⟨d, htop, hd⟩ := P202.Geometry.CompleteExponentialMinimizers.lengthDistance_metric g
  let _ : MetricSpace M := d.replaceTopology htop.symm
  have hdist (x y : M) : dist x y = lengthDistance g x y := hd x y
  have hbLip := LineLimits.busemann_lipschitz g (hC := hC) hq forward
  have hbCont : Continuous b := by
    apply (LipschitzWith.mk_one (f := b) ?_).continuous
    intro x y
    simpa only [Real.dist_eq, hdist] using hbLip x y
  have hpdist (t : ℝ) (ht : 0 ≤ t) : lengthDistance g o (p t) = t := by
    cases forward
    · change lengthDistance g (q 0).1 (q (-t)).1 = t
      rw [hq.2.2, sub_zero, abs_neg, abs_of_nonneg ht]
    · change lengthDistance g (q 0).1 (q t).1 = t
      rw [hq.2.2, sub_zero, abs_of_nonneg ht]
  change weakLaplacianLE g ⊤ b 0
  refine (WeakGradient.le_iff_test_laplacian g C ⊤ b 0 hC hn'
    (locallyLipschitz_of_distance_bound g b hbLip)).mpr ⟨?_, ?_⟩
  · exact locallyIntegrableOn_zero
  intro φ hφ hnonneg
  let K := tsupport φ.val
  let L := laplacian g C φ
  have hK : IsCompact K := hφ.1
  have hLsupp : tsupport L ⊆ K :=
    (divergence_support C (gradient g φ)).trans (gradient_support_subset g φ)
  have hLzero {x : M} (hx : x ∉ K) : L x = 0 := by
    by_contra hne
    exact hx (hLsupp (subset_closure hne))
  have hφzero {x : M} (hx : x ∉ K) : φ.val x = 0 := by
    by_contra hne
    exact hx (subset_closure hne)
  have hLCont : Continuous L := divergence_continuous C (gradient g φ)
  have hLCompact : HasCompactSupport L := hK.of_isClosed_subset isClosed_closure hLsupp
  have hLInt : Integrable L μ := hLCont.integrable_of_hasCompactSupport hLCompact
  have hbInt : Integrable (fun x => b x * L x) μ :=
    (hbCont.mul hLCont).integrable_of_hasCompactSupport hLCompact.mul_left
  have hφCont : Continuous φ.val :=
    continuous_iff_continuousAt.mpr fun x =>
      ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
        ((SmoothManifolds.mem_globalSmoothAlgebra_iff S φ.val).mp φ.property x)).1
  have hφInt : Integrable φ.val μ := hφCont.integrable_of_hasCompactSupport hφ.1
  have hconst (t : ℝ) : (∫ x, t * L x ∂μ) = 0 := by
    have he := WeakGradient.eq_iff_test_laplacian g C ⊤ (fun _ => t) 0 hC hn'
      (locallyLipschitz_of_distance_bound g _ fun x y => by
        simpa only [sub_self, abs_zero, ← hdist] using (dist_nonneg : 0 ≤ dist x y))
    have htest := (he.mp (WeakGradient.constants g ⊤ t).2).2 φ hφ
    simpa [L, μ, Measure.restrict_univ] using htest.2.2
  obtain ⟨B₀, hB₀⟩ := hK.bddAbove_image (f := fun x => dist o x) (continuous_const.dist continuous_id).continuousOn
  let B := max B₀ 0
  have hB : ∀ x ∈ K, dist o x ≤ B :=
    fun x hx => (hB₀ (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  have hfinite (t : ℝ) : Integrable (fun x => f t x * L x) μ ∧
      (B < t → (∫ x, f t x * L x ∂μ) ≤ ((n - 1 : ℕ) : ℝ) / (t - B) * ∫ x, φ.val x ∂μ) := by
    let r := lengthDistance g (p t)
    let c := Specs.Geo0701.ModelFunctions.comparisonCotangentValue 0 ∘ r
    have hcomp := C0501.distributional_comparison S g hn hcomplete C hC R hR 0 hRic (p t)
    obtain ⟨G, hG, htests⟩ := hcomp.2.2
    rw [comparisonBall_zero] at htests
    obtain ⟨_, hcInt, hle⟩ := htests φ hφ (fun x => hnonneg x (by trivial))
    have hrLip : locallyLipschitz g ⊤ r :=
      locallyLipschitz_of_distance_bound g r fun x y => by
        change |lengthDistance g (p t) x - lengthDistance g (p t) y| ≤ lengthDistance g x y
        rw [← hdist, ← hdist, ← hdist, dist_comm (p t) x, dist_comm (p t) y]
        exact abs_dist_sub_le x y (p t)
    obtain ⟨_, hrInt, he⟩ := WeakGradient.integration_by_parts g C ⊤ r G hC hn' hrLip hG φ hφ
    simp only [Opens.coe_top, integrableOn_univ] at hrInt
    simp only [Opens.coe_top, Measure.restrict_univ] at he
    have hfEq : (fun x => f t x * L x) = fun x => r x * L x - t * L x := by
      funext x
      change (lengthDistance g x (p t) - t) * L x = r x * L x - t * L x
      simp only [sub_mul, ← hdist, r, dist_comm x (p t)]
    refine ⟨?_, fun ht => ?_⟩
    · rw [hfEq]
      exact hrInt.sub (hLInt.const_mul t)
    have ht₀ : 0 ≤ t := (le_max_right B₀ 0).trans ht.le
    have hpos : 0 < t - B := sub_pos.mpr ht
    have hbound (x : M) : c x * φ.val x ≤ (t - B)⁻¹ * φ.val x := by
      by_cases hx : x ∈ K
      · have htri := dist_triangle o x (p t)
        rw [hdist o (p t), hpdist t ht₀, dist_comm x (p t), hdist (p t) x] at htri
        have hr : t - B ≤ r x := by
          dsimp [r]
          linarith [hB x hx]
        apply mul_le_mul_of_nonneg_right _ (hnonneg x (by trivial))
        exact (comparisonCotangent_zero (r x)).trans_le (inv_anti₀ hpos hr)
      · simp [hφzero hx]
    have hmono := integral_mono hcInt (hφInt.const_mul (t - B)⁻¹) hbound
    calc
      (∫ x, f t x * L x ∂μ) = ∫ x, r x * L x ∂μ := by
        rw [hfEq, integral_sub hrInt (hLInt.const_mul t), hconst, sub_zero]
      _ ≤ ((n - 1 : ℕ) : ℝ) * ∫ x, c x * φ.val x ∂μ := he.symm.trans_le hle
      _ ≤ ((n - 1 : ℕ) : ℝ) / (t - B) * ∫ x, φ.val x ∂μ := by
        rw [integral_const_mul] at hmono
        rw [div_eq_mul_inv, mul_assoc]
        exact mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)
  have hdiff (t : ℝ) : Integrable (fun x => (f t x - b x) * L x) μ := by
    rw [show (fun x => (f t x - b x) * L x) =
      (fun x => f t x * L x) - (fun x => b x * L x) by
        funext x
        exact sub_mul _ _ _]
    exact (hfinite t).1.sub hbInt
  have hlim : Tendsto (fun t => ∫ x, (f t x - b x) * L x ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (f := fun _ : M => (0 : ℝ))
      (fun x => ‖L x‖) (Eventually.of_forall fun t => (hdiff t).aestronglyMeasurable)
      (by
        obtain ⟨T, hT⟩ := LineLimits.uniform_on_compact g (hC := hC) hq forward K hK 1 zero_lt_one
        filter_upwards [eventually_ge_atTop T] with t ht
        exact Eventually.of_forall fun x => by
          by_cases hx : x ∈ K
          · rw [norm_mul]
            simpa only [one_mul] using mul_le_mul_of_nonneg_right
              (show ‖f t x - b x‖ ≤ 1 by simpa [Real.norm_eq_abs] using (hT t ht x hx).le)
              (norm_nonneg (L x))
          · simp [hLzero hx])
      hLInt.norm
      (Eventually.of_forall fun x => by
        have hx : Tendsto (fun t => f t x) atTop (𝓝 (b x)) :=
          LineLimits.tendsto g (hC := hC) hq forward x
        simpa only [sub_self, zero_mul] using
          (hx.sub (tendsto_const_nhds (x := b x))).mul_const (L x))
    simpa only [integral_zero] using h
  have hlim' : Tendsto (fun t => ∫ x, f t x * L x ∂μ) atTop (𝓝 (∫ x, b x * L x ∂μ)) := by
    convert hlim.add_const (∫ x, b x * L x ∂μ) using 1
    · funext t
      rw [show (∫ x, (f t x - b x) * L x ∂μ) =
        (∫ x, f t x * L x ∂μ) - ∫ x, b x * L x ∂μ by
          simpa only [sub_mul, Pi.sub_apply] using integral_sub (hfinite t).1 hbInt]
      symm
      exact sub_add_cancel _ _
    · rw [zero_add]
  have hupper : Tendsto (fun t : ℝ => ((n - 1 : ℕ) : ℝ) / (t - B) * ∫ x, φ.val x ∂μ)
      atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-B) tendsto_id)
    simpa only [Function.comp_apply, id_eq, ← sub_eq_add_neg, div_eq_mul_inv, mul_zero, zero_mul] using
      (h.const_mul ((n - 1 : ℕ) : ℝ)).mul_const (∫ x, φ.val x ∂μ)
  have hle := le_of_tendsto_of_tendsto hlim' hupper
    ((eventually_gt_atTop B).mono fun t ht => (hfinite t).2 ht)
  simpa [μ, L, Measure.restrict_univ] using And.intro hbInt (And.intro (integrable_zero M ℝ μ) hle)

end Geo0701.LineSuperharmonic
