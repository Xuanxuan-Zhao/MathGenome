import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MPeriodicSmooth
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MTorusHaar
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MTorusParts
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal BigOperators

namespace Geo05

open private projHom from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MTorus

private def translationQuotient (u : T → ℝ) (v : E) (h : ℝ) (p : T) : ℝ :=
  h⁻¹ * (u (p + proj (h • v)) - u p)

private theorem continuous_of_flatDist_bound (F : PlaneNorm) {u : T → ℝ} {C : ℝ≥0}
    (hu : ∀ p q : Flat F,
      dist (u p.toTorus) (u q.toTorus) ≤ (C : ℝ) * flatDist F p q) :
    Continuous u := by
  obtain ⟨_, B, _, hB, hdist⟩ := flatDist_comparison F
  let K : ℝ≥0 := ⟨(C : ℝ) * B, mul_nonneg C.coe_nonneg hB.le⟩
  apply (LipschitzWith.of_dist_le_mul (K := K) (f := u) ?_).continuous
  intro p q
  calc
    dist (u p) (u q) ≤ (C : ℝ) * flatDist F (torusEquiv F p) (torusEquiv F q) :=
      hu (torusEquiv F p) (torusEquiv F q)
    _ ≤ (C : ℝ) * (B * dist p q) :=
      mul_le_mul_of_nonneg_left ((hdist (torusEquiv F p) (torusEquiv F q)).2) C.coe_nonneg
    _ = (K : ℝ) * dist p q := (mul_assoc _ _ _).symm

private theorem continuous_integrable_haar {u : T → ℝ} (hu : Continuous u) :
    Integrable u haar :=
  hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)

private theorem continuous_translationQuotient {u : T → ℝ} (hu : Continuous u)
    (v : E) (h : ℝ) : Continuous (translationQuotient u v h) := by
  unfold translationQuotient
  fun_prop

private theorem norm_translationQuotient_le (F : PlaneNorm) {u : T → ℝ} {C : ℝ≥0}
    (hu : ∀ p q : Flat F,
      dist (u p.toTorus) (u q.toTorus) ≤ (C : ℝ) * flatDist F p q)
    (v : E) (h : ℝ) (p : T) : ‖translationQuotient u v h p‖ ≤ (C : ℝ) * F.1 v := by
  let x := torusRepresentative p
  have hx : proj x = p := proj_torusRepresentative p
  have hxp : proj (x + h • v) = p + proj (h • v) := by
    change projHom (x + h • v) = p + projHom (h • v)
    rw [map_add]
    exact congrArg (· + projHom (h • v)) hx
  have hdist : flatDist F (torusEquiv F (p + proj (h • v))) (torusEquiv F p) ≤ F.1 (h • v) := by
    simpa only [hx, hxp, add_sub_cancel_left] using flatDist_proj_le F (x + h • v) x
  have hsub : ‖u (p + proj (h • v)) - u p‖ ≤ (C : ℝ) * (‖h‖ * F.1 v) := by
    rw [← dist_eq_norm, ← map_smul_eq_mul]
    exact (hu (torusEquiv F (p + proj (h • v))) (torusEquiv F p)).trans
      (mul_le_mul_of_nonneg_left hdist C.coe_nonneg)
  by_cases hh : h = 0
  · simp [translationQuotient, hh, mul_nonneg C.coe_nonneg (apply_nonneg F.1 v)]
  · calc
      ‖translationQuotient u v h p‖ ≤ ‖h⁻¹‖ * ((C : ℝ) * (‖h‖ * F.1 v)) :=
        (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left hsub (norm_nonneg _))
      _ = (C : ℝ) * F.1 v := by
        rw [norm_inv]
        calc
          _ = (‖h‖⁻¹ * ‖h‖) * ((C : ℝ) * F.1 v) := by ring
          _ = _ := by rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh), one_mul]

/-- The punctured difference quotient tends to the lifted differential in direction `v`. -/
private theorem tendsto_translationQuotient {u : T → ℝ} {p : T} {x : E} (hx : proj x = p)
    (hu : DifferentiableAt ℝ (u ∘ proj) x) (v : E) :
    Tendsto (fun h => translationQuotient u v h p) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ (u ∘ proj) x v)) := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul, id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have hcomp := hu.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hzero := hcomp.tendsto_slope_zero
  convert hzero using 1
  funext h
  have hproj : proj (x + h • v) = p + proj (h • v) := by
    change projHom (x + h • v) = p + projHom (h • v)
    rw [map_add]
    exact congrArg (· + projHom (h • v)) hx
  simp [translationQuotient, Function.comp_def, hproj, hx, smul_eq_mul]

private theorem tendsto_integral_translationQuotient (F : PlaneNorm) {u : T → ℝ}
    {C : ℝ≥0}
    (hu : ∀ p q : Flat F,
      dist (u p.toTorus) (u q.toTorus) ≤ (C : ℝ) * flatDist F p q)
    {w a : T → ℝ} (hw : Continuous w) (v : E)
    (ha : ∀ᵐ p ∂haar, Tendsto (fun h => translationQuotient u v h p) (𝓝[≠] 0) (𝓝 (a p))) :
    Tendsto (fun h => ∫ p, translationQuotient u v h p * w p ∂haar)
      (𝓝[≠] 0) (𝓝 (∫ p, a p * w p ∂haar)) := by
  have huc := continuous_of_flatDist_bound F hu
  apply tendsto_integral_filter_of_dominated_convergence
    (μ := haar) (bound := fun p => ((C : ℝ) * F.1 v) * ‖w p‖)
  · exact Eventually.of_forall fun h =>
      ((continuous_translationQuotient huc v h).mul hw).aestronglyMeasurable
  · exact Eventually.of_forall fun h => ae_of_all _ fun p => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_translationQuotient_le F hu v h p) (norm_nonneg _)
  · exact continuous_integrable_haar (continuous_const.mul hw.norm)
  · filter_upwards [ha] with p hp
    exact hp.mul tendsto_const_nhds

private theorem integral_translationQuotient_swap {u w : T → ℝ}
    (hu : Continuous u) (hw : Continuous w) (v : E) (h : ℝ) :
    (∫ p, translationQuotient u v h p * w p ∂haar) =
      ∫ p, translationQuotient w (-v) h p * u p ∂haar := by
  let s := proj (h • v)
  have hs : proj (h • (-v)) = -s := by
    change projHom (h • (-v)) = -projHom (h • v)
    rw [smul_neg, map_neg]
  have htranslate :
      (∫ p, u (p + s) * w p ∂haar) = ∫ p, w (p + -s) * u p ∂haar := by
    symm
    simpa [mul_comm] using
      (integral_haar_add_right (fun p => w (p + -s) * u p) s).symm
  have h1 : Integrable (fun p => u (p + s) * w p) haar :=
    continuous_integrable_haar ((hu.comp (continuous_id.add continuous_const)).mul hw)
  have h2 : Integrable (fun p => u p * w p) haar := continuous_integrable_haar (hu.mul hw)
  have h3 : Integrable (fun p => w (p + -s) * u p) haar :=
    continuous_integrable_haar ((hw.comp (continuous_id.add continuous_const)).mul hu)
  have h4 : Integrable (fun p => w p * u p) haar := continuous_integrable_haar (hw.mul hu)
  unfold translationQuotient
  rw [hs]
  change (∫ p, (h⁻¹ * (u (p + s) - u p)) * w p ∂haar) =
    ∫ p, (h⁻¹ * (w (p + -s) - w p)) * u p ∂haar
  simp only [mul_assoc, sub_mul, integral_const_mul]
  rw [integral_sub h1 h2, integral_sub h3 h4, htranslate]
  have hbase : (∫ p, u p * w p ∂haar) = ∫ p, w p * u p ∂haar :=
    integral_congr_ae (ae_of_all _ fun p => mul_comm (u p) (w p))
  rw [hbase]

/-- A flat-Lipschitz function with the given lifted differential has the
corresponding periodic distributional gradient. -/
theorem hasDistributionalGradient_of_lipschitz (F : PlaneNorm) (u : T → ℝ)
    (f : TorusL2) (G : TorusVectorL2) (C : ℝ≥0)
    (hu : ∀ p q : Flat F,
      dist (u p.toTorus) (u q.toTorus) ≤ (C : ℝ) * flatDist F p q)
    (hf : u =ᵐ[haar] (f : T → ℝ))
    (hG : ∀ᵐ p ∂haar, ∀ x : E, proj x = p →
      DifferentiableAt ℝ (u ∘ proj) x ∧
        ∀ v : E, fderiv ℝ (u ∘ proj) x v = ∑ i, WithLp.ofLp (G p) i * v i) :
    HasDistributionalGradient f G := by
  intro φ hφ i
  let v : E := Pi.single i 1
  have hucont := continuous_of_flatDist_bound F hu
  have hφcont : Continuous φ :=
    proj_isOpenQuotientMap.isQuotientMap.continuous_iff.mpr hφ.continuous
  have hlimu :
      ∀ᵐ p ∂haar, Tendsto (fun h => translationQuotient u v h p) (𝓝[≠] 0)
        (𝓝 (WithLp.ofLp (G p) i)) := by
    filter_upwards [hG] with p hp
    obtain ⟨hd, heq⟩ := hp (torusRepresentative p) (proj_torusRepresentative p)
    have hcoord : fderiv ℝ (u ∘ proj) (torusRepresentative p) v = WithLp.ofLp (G p) i := by
      rw [heq]
      simp [v, Pi.single_apply, mul_ite]
    exact hcoord ▸ tendsto_translationQuotient (proj_torusRepresentative p) hd v
  have hlimφ :
      ∀ᵐ p ∂haar, Tendsto (fun h => translationQuotient φ (-v) h p) (𝓝[≠] 0)
        (𝓝 (-periodicPartial φ i p)) := by
    refine ae_of_all _ fun p => ?_
    have hd := (hφ.differentiable (by simp)) (torusRepresentative p)
    have hlim := tendsto_translationQuotient (proj_torusRepresentative p) hd (-v)
    rwa [map_neg] at hlim
  obtain ⟨B, hB⟩ := smoothPeriodic_flatDist_bound F φ hφ
  have hleft := tendsto_integral_translationQuotient F hu hφcont v hlimu
  have hright := tendsto_integral_translationQuotient F hB hucont (-v) hlimφ
  have heq :
      (∫ p, WithLp.ofLp (G p) i * φ p ∂haar) =
        ∫ p, (-periodicPartial φ i p) * u p ∂haar := by
    apply tendsto_nhds_unique hleft
    convert hright using 1
    funext h
    exact integral_translationQuotient_swap hucont hφcont v h
  rw [heq, show (fun p => -periodicPartial φ i p * u p) =
      (fun p => -(u p * periodicPartial φ i p)) by funext p; ring, integral_neg]
  congr 1
  exact integral_congr_ae (hf.mono fun p hp => congrArg (· * periodicPartial φ i p) hp)

end Geo05
