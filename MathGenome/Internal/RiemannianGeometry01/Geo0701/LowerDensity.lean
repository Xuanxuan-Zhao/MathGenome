import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LowerDensity
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0401
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LowerShape
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelIdentities
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false

open scoped BigOperators ENNReal Topology
open Filter Set
open SmoothManifolds.ModelData
open Geo0701Specs.RadialData
open Geo0701.ModelFunctions

namespace Geo0701.LowerDensity

universe u

private theorem trace_lower_bound {m : ℕ} (A : Euclidean m →ₗ[ℝ] Euclidean m)
    (c : ℝ) (h : ∀ w : Euclidean m, c * (∑ i, w i * w i) ≤ ∑ i, A w i * w i) :
    (m : ℝ) * c ≤ LinearMap.trace ℝ (Euclidean m) A := by
  let b := Pi.basisFun ℝ (Fin m)
  have coord (i j : Fin m) : b i j = if j = i then 1 else 0 := by
    simp [b, Pi.single_apply, eq_comm]
  have sum_coord (i : Fin m) (f : Fin m → ℝ) : ∑ j, f j * b i j = f i := by
    simp [coord, mul_ite]
  have hdiag (i : Fin m) : c ≤ A (b i) i := by
    simpa [sum_coord, coord] using h (b i)
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  simp only [LinearMap.toMatrix_apply, Matrix.diag_apply, Pi.basisFun_repr, b]
  simpa [b, nsmul_eq_mul] using (Finset.sum_le_sum (s := Finset.univ) fun i _ => hdiag i)

theorem density_lower_bound : Geo0701Specs.LowerDensity.density_lower_boundType.{u} := by
  intro n M _ _ S g C R F hC hR hF hn p v k t ht hcut hcurv
  let j := radialDensity g F p v
  let modelDensity := fun a => (s k a) ^ (n - 1)
  let ratio := fun a => j a / modelDensity a
  change MonotoneOn ratio (Ioc 0 t) ∧ Tendsto ratio (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
    modelDensity t ≤ j t
  obtain ⟨D, hD⟩ := Geo0701.C0401.normalSystem g C hC R hR F hF p v
  have ht' := (mem_comparisonInterval k t).1 ht
  have hprecut (a : ℝ) (ha : a ≤ t) : ENNReal.ofReal a < cutTime g F p v :=
    (ENNReal.ofReal_le_ofReal ha).trans_lt hcut
  have hmodel (a : ℝ) (ha : a ∈ Ioc 0 t) : a ∈ comparisonInterval k :=
    (mem_comparisonInterval k a).2 ⟨ha.1, (ENNReal.ofReal_le_ofReal ha.2).trans_lt ht'.2⟩
  have h0 : 0 ∈ timeDomain F p v := (hF ⟨p, v.val⟩).1
  have hdomain : Icc 0 t ⊆ timeDomain F p v := by
    intro a ha
    rcases ha.1.eq_or_lt with heq | hpos
    · exact heq ▸ h0
    · exact (Geo0701.PrecutSegment.precut_minimizing g C hC F hF p v
        hpos (hprecut a ha.2)).2.1
  have hbij (a : ℝ) (ha : a ∈ Ioc 0 t) : Function.Bijective (D.A a) :=
    (Geo0701.C0401.shape g C hC R hR F hF p v D hD a ha.1 (hprecut a ha.2)).1
  let traceS := fun a => LinearMap.trace ℝ (Euclidean (n - 1)) (shapeOperator D a).toLinearMap
  have htrace (a : ℝ) (ha : a ∈ Ioc 0 t) :
      ((n - 1 : ℕ) : ℝ) * comparisonCotangent k a ≤ traceS a := by
    exact trace_lower_bound _ _ (Geo0701.LowerShape.shape_lower_bound hC hR hF hn D hD
      (hmodel a ha) (fun b hb => hdomain ⟨hb.1, hb.2.trans ha.2⟩)
      (fun b hb => hbij b ⟨hb.1, hb.2.trans ha.2⟩)
      (fun b hb => hcurv b ⟨hb.1, hb.2.trans ha.2⟩))
  have hdensity (a : ℝ) (ha : a ∈ Ioc 0 t) :=
    Geo0701.C0401.density g C hC R hR F hF p v D hD a ha.1 (hprecut a ha.2)
  have hmodelPos (a : ℝ) (ha : a ∈ Ioc 0 t) : 0 < modelDensity a :=
    pow_pos (Geo0701.ModelIdentities.s_pos (hmodel a ha)) _
  let logRatio := fun a => Real.log (j a) - ((n - 1 : ℕ) : ℝ) * Real.log (s k a)
  have hderiv (a : ℝ) (ha : a ∈ Ioc 0 t) :
      HasDerivAt logRatio (traceS a - ((n - 1 : ℕ) : ℝ) * comparisonCotangent k a) a := by
    have hlogj : HasDerivAt (fun b => Real.log (j b)) (traceS a) a :=
      (hdensity a ha).2.2.1
    have hlogs : HasDerivAt (fun b => Real.log (s k b)) (comparisonCotangent k a) a :=
      (Geo0701.ModelIdentities.hasDerivAt_s k a).log
        (Geo0701.ModelIdentities.s_pos (hmodel a ha)).ne'
    exact hlogj.sub (hlogs.const_mul _)
  have hlogMono : MonotoneOn logRatio (Ioc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 t)
    · exact fun a ha => (hderiv a ha).continuousAt.continuousWithinAt
    · exact fun a ha => (hderiv a (interior_subset ha)).differentiableAt.differentiableWithinAt
    · intro a ha
      rw [(hderiv a (interior_subset ha)).deriv]
      exact sub_nonneg.mpr (htrace a (interior_subset ha))
  have hlogEq (a : ℝ) (ha : a ∈ Ioc 0 t) : Real.log (ratio a) = logRatio a := by
    change Real.log (j a / modelDensity a) = _
    have hj : j a ≠ 0 := (hdensity a ha).2.1.ne'
    rw [Real.log_div hj (hmodelPos a ha).ne']
    simp only [modelDensity, logRatio, Real.log_pow]
  have hratioPos (a : ℝ) (ha : a ∈ Ioc 0 t) : 0 < ratio a :=
    div_pos (hdensity a ha).2.1 (hmodelPos a ha)
  have hmono : MonotoneOn ratio (Ioc 0 t) := by
    intro a ha b hb hab
    apply (Real.log_le_log_iff (hratioPos a ha) (hratioPos b hb)).mp
    rw [hlogEq a ha, hlogEq b hb]
    exact hlogMono ha hb hab
  have hnear : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioc 0 t := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds ht'.1)] with a ha hat
    exact ⟨ha, (show a < t from hat).le⟩
  have hlimit : Tendsto ratio (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hdet := (Geo0701.C0401.nearZero h0 D).2.2.2
    have hmodelLimit := (Geo0701.ModelIdentities.s_div_tendsto k).pow (n - 1)
    have hquot := hdet.div hmodelLimit (by simp)
    simp only [one_pow, div_one] at hquot
    apply hquot.congr'
    filter_upwards [hnear] with a ha
    change (LinearMap.det (D.A a).toLinearMap / a ^ (n - 1)) /
      (s k a / a) ^ (n - 1) = j a / modelDensity a
    rw [← (hdensity a ha).1, div_pow]
    exact div_div_div_cancel_right₀ (pow_pos ha.1 _).ne' _ _
  have htIoc : t ∈ Ioc (0 : ℝ) t := ⟨ht'.1, le_rfl⟩
  have hge : 1 ≤ ratio t :=
    le_of_tendsto hlimit (hnear.mono fun a ha => hmono ha htIoc ha.2)
  refine ⟨hmono, hlimit, ?_⟩
  simpa only [one_mul] using (le_div_iff₀ (hmodelPos t htIoc)).mp hge

end Geo0701.LowerDensity
