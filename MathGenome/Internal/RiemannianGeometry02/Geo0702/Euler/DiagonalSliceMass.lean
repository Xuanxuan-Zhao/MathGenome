import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DiagonalSliceMass
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DiagonalCutoffSimplexPeriod
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DiagonalSliceSimplexIntegral
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ExponentialNormalCoordinates
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Geo0702.Euler.DiagonalSliceMass

open Set Module
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
open SmoothManifolds.CornerData (simplexBarycentric simplexSet)
open P202.ExponentialData (IsOrthonormalCoordinates)
open P202.Geometry.ExponentialNormalCoordinates (orthonormal_norm_formula)
open Specs.Geo0702.Euler.DiagonalSliceMass (diagonalSliceMassType)

universe u

/-- Translate an interior point to the origin and dilate the standard simplex.
The dilation gives strict containment of the cutoff ball while controlling the
sum of absolute coordinates on the image simplex. -/
private theorem affine_simplex_contains_ball (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ A : Euclidean d ≃ᵃ[ℝ] Euclidean d,
      0 < LinearMap.det A.linear.toLinearMap ∧
      (∀ z : Euclidean d, ‖z‖ ≤ r → ∀ j, 0 < simplexBarycentric (A.symm z) j) ∧
      (∀ z ∈ simplexSet d, ∑ i, |A z i| ≤ 4 * ((d : ℝ) + 1) * r) := by
  let c : Euclidean d := fun _ => 1 / (2 * (d : ℝ) + 1)
  let a : ℝ := 1 / (2 * ((d : ℝ) + 1))
  let t : ℝ := 2 * ((d : ℝ) + 1) * r
  have hcden : 0 < 2 * (d : ℝ) + 1 := by positivity
  have haden : 0 < 2 * ((d : ℝ) + 1) := by positivity
  have hc (i : Fin d) : 0 < c i := one_div_pos.mpr hcden
  have ht : 0 < t := mul_pos haden hr
  have ha (i : Fin d) : a < c i := one_div_lt_one_div_of_lt hcden (by linarith)
  have hsumc : ∑ i, c i < (1 / 2 : ℝ) := by
    simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    exact (div_lt_iff₀ hcden).mpr (by ring_nf; norm_num)
  have hsuma : ∑ _ : Fin d, a ≤ (1 / 2 : ℝ) := by
    simp only [a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    exact (div_le_iff₀ haden).mpr (by ring_nf; norm_num)
  have hscale : t⁻¹ * r = a := by
    rw [inv_mul_eq_div, div_eq_iff ht.ne']
    change r = (1 / (2 * ((d : ℝ) + 1))) * (2 * ((d : ℝ) + 1) * r)
    rw [← mul_assoc, one_div, inv_mul_cancel₀ haden.ne', one_mul]
  let L : Euclidean d ≃ₗ[ℝ] Euclidean d := LinearEquiv.smulOfNeZero ℝ (Euclidean d) t ht.ne'
  let A : Euclidean d ≃ᵃ[ℝ] Euclidean d :=
    (AffineEquiv.constVAdd ℝ (Euclidean d) (-c)).trans L.toAffineEquiv
  refine ⟨A, ?_, ?_, ?_⟩
  · change 0 < LinearMap.det (t • (LinearMap.id : Euclidean d →ₗ[ℝ] Euclidean d))
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_pos ht _
  · intro z hz
    have hsymm : A.symm z = c + t⁻¹ • z := by
      change -(-c) + t⁻¹ • z = _
      rw [neg_neg]
    have hcoordinate (i : Fin d) : |t⁻¹ * z i| ≤ a := by
      have hi : |z i| ≤ r := by
        simpa only [Real.norm_eq_abs] using (norm_le_pi_norm z i).trans hz
      rw [abs_mul, abs_of_pos (inv_pos.mpr ht), ← hscale]
      exact mul_le_mul_of_nonneg_left hi (inv_pos.mpr ht).le
    have hpos (i : Fin d) : 0 < (A.symm z) i := by
      have hlower := (abs_le.mp (hcoordinate i)).1
      rw [hsymm]
      change 0 < c i + t⁻¹ * z i
      linarith only [hlower, ha i]
    have hsum : ∑ i, (A.symm z) i < 1 := calc
      ∑ i, (A.symm z) i ≤ ∑ i, (c i + a) := Finset.sum_le_sum fun i _ => by
        rw [hsymm]
        change c i + t⁻¹ * z i ≤ c i + a
        exact add_le_add_right (abs_le.mp (hcoordinate i)).2 _
      _ = (∑ i, c i) + ∑ _ : Fin d, a := Finset.sum_add_distrib
      _ < 1 := by linarith only [hsumc, hsuma]
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [simplexBarycentric] using sub_pos.mpr hsum
    · simpa [simplexBarycentric] using hpos i
  · intro z hz
    have hz' : (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ 1 := hz
    have hsum : ∑ i, |z i - c i| ≤ 2 := calc
      ∑ i, |z i - c i| ≤ ∑ i, (z i + c i) := Finset.sum_le_sum fun i _ => by
        simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg (hz'.1 i), abs_of_pos (hc i)]
          using abs_sub_le (z i) 0 (c i)
      _ = (∑ i, z i) + ∑ i, c i := Finset.sum_add_distrib
      _ ≤ 2 := by linarith only [hz'.2, hsumc]
    have hforward : A z = t • (z - c) := by
      change t • (-c + z) = _
      rw [sub_eq_add_neg, add_comm]
    calc
      ∑ i, |A z i| = t * ∑ i, |z i - c i| := by
        rw [hforward, Finset.mul_sum]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, abs_mul, abs_of_pos ht]
      _ ≤ t * 2 := mul_le_mul_of_nonneg_left hsum ht.le
      _ = 4 * ((d : ℝ) + 1) * r := by dsimp [t]; ring

/-- Orthonormal coordinates identify the metric norm with the square root of
the sum of squares, bounded by the sum of absolute coordinates. -/
private theorem metric_norm_le_sum_abs {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : P202.MetricData.RiemannianMetric S) (x : M)
    (v : Basis (Fin n) ℝ (TangentSpace S x))
    (hv : ∀ i j, g.form x (v i) (v j) = if i = j then 1 else 0) (z : Euclidean n) :
    P202.MetricData.tangentNorm g x (v.equivFun.symm z) ≤ ∑ i, |z i| := by
  classical
  have hv' : IsOrthonormalCoordinates g x v.equivFun := by
    intro i j
    simpa only [P202.MetricData.pairing, Basis.equivFun_symm_single] using hv i j
  rw [orthonormal_norm_formula g x v.equivFun hv']
  let s : ℝ := ∑ i, |z i|
  have hs : 0 ≤ s := Finset.sum_nonneg (fun i _ => abs_nonneg (z i))
  have hsq : (∑ i, z i ^ 2) ≤ s ^ 2 := calc
    ∑ i, z i ^ 2 ≤ ∑ i, |z i| * s := Finset.sum_le_sum fun i hi => by
      have hle : |z i| ≤ s := Finset.single_le_sum (fun j _ => abs_nonneg (z j)) hi
      simpa only [pow_two, abs_mul_abs_self] using mul_le_mul_of_nonneg_left hle (abs_nonneg (z i))
    _ = s ^ 2 := by rw [← Finset.sum_mul, pow_two]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hs)

/-- The unit period and the slice comparison apply to the same oriented
simplex and hence to the slice of the specified transferred form. -/
theorem diagonalSliceMass : diagonalSliceMassType.{u} := by
  unfold diagonalSliceMassType
  intro m M _ S hm g o hS B T b hb e h₀ T₀ p hp Ψ hΨ periods ε r₀ r₁ h P χ ρ θ U
    hr₀ hr₀₁ hsmall hχ₀ hχ₁ hρ hθNear hθOutside hθFormula htransfer x
  obtain ⟨_, ⟨v, hv⟩, hperiod⟩ := periods x
  have hr₁ : 0 < r₁ := hr₀.trans hr₀₁
  have hbound : 4 * (((2 * m : ℕ) : ℝ) + 1) * r₁ < ε := by
    push_cast
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp hsmall
  obtain ⟨R, hR, hRε⟩ := exists_between hbound
  have hrR : r₁ < R := calc
    r₁ = 1 * r₁ := (one_mul _).symm
    _ ≤ 4 * (((2 * m : ℕ) : ℝ) + 1) * r₁ := by
      have hn : 0 ≤ ((2 * m : ℕ) : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith) hr₁.le
    _ < R := hR
  obtain ⟨A, hdet, hcontains, hnorm⟩ := affine_simplex_contains_ball (2 * m) hr₁
  have hinside (z : Euclidean (2 * m)) (hz : z ∈ simplexSet (2 * m)) :
      P202.MetricData.tangentNorm g x (v.equivFun.symm (A z)) < R :=
    (metric_norm_le_sum_abs g x v hv.1 (A z)).trans_lt ((hnorm z hz).trans_lt hR)
  obtain ⟨σ, hσ, hunit⟩ :=
    @DiagonalCutoffSimplexPeriod.diagonalCutoffSimplexPeriod m M _ S hm g b e h₀ hp Ψ hΨ
      r₀ r₁ χ ρ θ hr₀ hr₀₁ hχ₀ hχ₁ hρ hθNear hθFormula x v hv (hperiod v hv).2
      A hdet hcontains
  obtain ⟨hf, hc, hcomparison⟩ :=
    DiagonalSliceSimplexIntegral.diagonalSliceSimplexIntegral hS g o hr₁ hrR hRε htransfer
      hθOutside x v hv.1 ((hb x v).mp hv.2) A hdet hcontains hinside σ hσ
  exact ⟨hf, hc, hcomparison.trans hunit⟩

end Geo0702.Euler.DiagonalSliceMass
