import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.TracePolarRigidity
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0401
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0107
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0210Fixed
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ScalarShapeRigidity
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option autoImplicit false

open scoped BigOperators ENNReal Topology
open Filter Set
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.CurvatureData
  P202.LeviCivitaData P202.ExponentialData P202.ExponentialJacobiData
  P202.CompleteExponentialData P202.ConstantCurvaturePolarData P202.JacobiMatrixData
open P202.CutTimeData (UnitDirection)
open P202.PolarVolumeData (IsOrthonormalNormalFrame)
open Geo0701Specs.RadialData
open Specs.Geo0701.LocalScalar

namespace Geo0701.TracePolarRigidity

universe u

private theorem angular_metric_eq {n : ℕ} {M : Type u} [TopologicalSpace M]
    [PreconnectedSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
    (p : M) (v : UnitDirection g p) (D : NormalJacobiSystem C R F p v)
    (hD : IsOrthonormalNormalFrame g D) (k r : ℝ)
    (hcut : ∀ τ ∈ Ioo 0 r, ENNReal.ofReal τ < cutTime g F p v)
    (hdom : Ioo 0 r ⊆ timeDomain F p v)
    (hmodel : ∀ τ ∈ Ioo 0 r, τ ∈ ModelFunctions.comparisonInterval k)
    (hshape : ∀ τ ∈ Ioo 0 r, shapeOperator D τ =
      ModelFunctions.comparisonCotangent k τ • (1 : Operator (n - 1)))
    (X Y : angularSpace g p v) {t : ℝ} (ht : t ∈ Ioo 0 r) :
    angularMetric g F p v t X Y = ModelFunctions.s k t ^ 2 * pairing g p X.val Y.val := by
  let H := fun τ => angularMetric g F p v τ X Y
  let s := ModelFunctions.s k
  let f := fun τ => H τ / s τ ^ 2
  have hspos (τ : ℝ) (hτ : τ ∈ Ioo 0 r) : 0 < s τ :=
    ModelIdentities.s_pos (hmodel τ hτ)
  -- The model factor has the same logarithmic derivative as the angular metric.
  have hder (τ : ℝ) (hτ : τ ∈ Ioo 0 r) : HasDerivAt f 0 τ := by
    obtain ⟨h, hangular⟩ := C0401.angularMetric g C hC R hR F hF p v D hD τ hτ.1 (hcut τ hτ)
    obtain ⟨x, Z, hx, hz, hd⟩ := hangular X Y
    have hZ : angularMetric g F p v τ Z Y =
        ModelFunctions.comparisonCotangent k τ * H τ := by
      rw [Geo0701.RadialData.angularMetric_along g hF p v τ (hdom hτ) h,
        hz, hshape τ hτ]
      simp only [smul_apply, one_apply_eq_self, map_smul, ← hx, LinearMap.smul_apply, smul_eq_mul]
      change _ = ModelFunctions.comparisonCotangent k τ * angularMetric g F p v τ X Y
      rw [Geo0701.RadialData.angularMetric_along g hF p v τ (hdom hτ) h]
    rw [hZ] at hd
    have hq := hd.div ((ModelIdentities.hasDerivAt_s k τ).pow 2)
      (pow_ne_zero _ (hspos τ hτ).ne')
    convert hq using 1
    change 0 = (2 * (ModelFunctions.companion k τ / s τ * H τ) * s τ ^ 2 -
      H τ * (↑(2 : ℕ) * s τ ^ (2 - 1) * ModelFunctions.companion k τ)) /
      (s τ ^ 2) ^ 2
    field_simp [(hspos τ hτ).ne']
    ring

  have hconstant : EqOn f (fun _ => f t) (Ioo 0 r) :=
    isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo _ _).isPreconnected
      (fun τ hτ => (hder τ hτ).differentiableAt.differentiableWithinAt)
      (differentiableOn_const _) (fun τ hτ => by rw [(hder τ hτ).deriv, deriv_const]) ht rfl

  have hinit := Geo0701.RadialData.initialFrame_orthonormal hF D hD
  obtain ⟨x, hx⟩ : X.val ∈ (initialFrame hF D).range := hinit.2.symm ▸ X.property
  obtain ⟨y, hy⟩ : Y.val ∈ (initialFrame hF D).range := hinit.2.symm ▸ Y.property
  have hcoeff (τ : ℝ) (hτ : τ ∈ Ioo 0 r) :
      H τ = ∑ i, D.A τ x i * D.A τ y i := by
    obtain ⟨_, h⟩ := Geo0701.RadialData.radialIdentity hF p v τ (hdom hτ)
    have ha (W : angularSpace g p v) (z : Euclidean (n - 1))
        (hz : initialFrame hF D z = W.val) :
        angularDifferentialAlong g F p v τ h W = D.frame τ (D.A τ z) := by
      obtain ⟨Z, hZ, hL⟩ := Geo0701.RadialDeterminant.angular
        g C hC R hR F hF p v D hD τ (hdom hτ) h z
      rwa [show Z = W from Subtype.ext (hZ.trans hz)] at hL
    change angularMetric g F p v τ X Y = _
    rw [Geo0701.RadialData.angularMetric_along g hF p v τ (hdom hτ) h,
      ha X x hx, ha Y y hy, hD.1 τ (hdom hτ)]

  -- The angular differential has Jacobi coordinates, with A(0) = 0 and A′(0) = I.
  have hzero := (hF ⟨p, v.val⟩).1
  have hlimit (z : Euclidean (n - 1)) (i : Fin (n - 1)) :
      Tendsto (fun τ => D.A τ z i / τ) (𝓝[>] (0 : ℝ)) (𝓝 (z i)) := by
    have hd : HasDerivAt (fun τ => D.A τ z i) (z i) 0 := by
      apply hasDerivAt_pi.mp _ i
      simpa only [map_zero, add_zero, D.initial_B, one_apply_eq_self] using
        (D.derivatives 0 hzero).1.clm_apply (hasDerivAt_const (0 : ℝ) z)
    have heq : slope (fun τ => D.A τ z i) 0 = fun τ => D.A τ z i / τ := by
      funext τ
      rw [slope_def_field]
      simp only [D.initial_A, zero_apply, Pi.zero_apply, sub_zero]
    rw [← heq]
    exact (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  have hlimSum : Tendsto (fun τ => ∑ i, (D.A τ x i / τ) * (D.A τ y i / τ))
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ i, x i * y i)) :=
    tendsto_finsetSum _ fun i _ => (hlimit x i).mul (hlimit y i)
  have hnormalized := hlimSum.div ((ModelIdentities.s_div_tendsto k).pow 2) (by norm_num)
  have hr : 0 < r := ht.1.trans ht.2
  have hevent : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioo 0 r := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hr]
    exact self_mem_nhdsWithin
  have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (pairing g p X.val Y.val)) := by
    rw [← hx, ← hy, hinit.1]
    simp only [one_pow, div_one] at hnormalized
    apply hnormalized.congr'
    filter_upwards [hevent] with τ hτ
    change (∑ i, D.A τ x i / τ * (D.A τ y i / τ)) / (s τ / τ) ^ 2 = H τ / s τ ^ 2
    simp only [hcoeff τ hτ, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hτ.1.ne', (hspos τ hτ).ne']
  have hf : f t = pairing g p X.val Y.val :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hevent.mono fun τ hτ => (hconstant hτ).symm)) hlim
  exact (div_eq_iff (pow_ne_zero _ (hspos t ht).ne')).mp hf |>.trans (mul_comm _ _)

theorem polar_metric : Specs.Geo0701.TracePolarRigidity.polar_metricType.{u} := by
  intro n M _ _ S g hn hcomplete C hC R hR F hF p k r hRic hr hradius hcut hLap v t ht htr
  let q := F.curve ⟨p, v.val⟩
  let I := F.interval ⟨p, v.val⟩
  have h0 : 0 ∈ I.carrier := (hF ⟨p, v.val⟩).1
  have hq : IsGeodesicOn S C I.carrier q := (hF ⟨p, v.val⟩).2.2.1
  have ht' : t ∈ Ioo 0 r := ⟨ht, htr⟩
  have hlt (τ : ℝ) (hτ : τ ∈ Ioo 0 r) : ENNReal.ofReal τ < ENNReal.ofReal r :=
    (ENNReal.ofReal_lt_ofReal_iff hr).mpr hτ.2
  have hbefore (τ : ℝ) (hτ : τ ∈ Ioo 0 r) : ENNReal.ofReal τ < cutTime g F p v := by
    rw [C0401.completeCutTime g hcomplete C hC F hF p v]
    exact (hlt τ hτ).trans_le (hcut v)
  have hdom : Ioo 0 r ⊆ timeDomain F p v := fun τ hτ =>
    (PrecutSegment.precut_minimizing g C hC F hF p v hτ.1 (hbefore τ hτ)).2.1
  have hmodel (τ : ℝ) (hτ : τ ∈ Ioo 0 r) : τ ∈ ModelFunctions.comparisonInterval k :=
    (ModelFunctions.mem_comparisonInterval k τ).mpr ⟨hτ.1, (hlt τ hτ).trans_le hradius⟩
  have hnorm0 : tangentNorm g (q 0).1 (q 0).2 = 1 := by
    change tangentNorm g (F.curve ⟨p, v.val⟩ 0).1 (F.curve ⟨p, v.val⟩ 0).2 = 1
    rw [(hF ⟨p, v.val⟩).2.1]
    exact v.property
  have hunit (τ : ℝ) (hτ : τ ∈ I.carrier) : pairing g (q τ).1 (q τ).2 (q τ).2 = 1 := by
    rw [← P202.Geometry.SmoothMetrics.tangentNorm_sq,
      C0105.constant_speed S g C hC I q hq τ hτ 0 h0, hnorm0]
    norm_num
  obtain ⟨D, hD⟩ := C0401.normalSystem g C hC R hR F hF p v
  have hS (τ : ℝ) (hτ : τ ∈ Ioo 0 r) := C0401.shape g C hC R hR F hF p v D hD τ hτ.1 (hbefore τ hτ)
  have htrace (τ : ℝ) (hτ : τ ∈ Ioo 0 r) :
      LinearMap.trace ℝ (Euclidean (n - 1)) (riccati D τ).toLinearMap =
        ((n - 1 : ℕ) : ℝ) * ModelFunctions.comparisonCotangent k τ := by
    obtain ⟨_, h⟩ := Geo0701.RadialData.radialIdentity hF p v τ (hdom hτ)
    exact (hS τ hτ).2.2.2.2.symm.trans (h ▸ hLap v τ hτ.1 hτ.2)
  have hRic' (τ : ℝ) (hτ : τ ∈ Ioo 0 r) :
      ((n - 1 : ℕ) : ℝ) * k ≤ P202.RicciData.ricci R (q τ).1 (q τ).2 (q τ).2 := by
    simpa only [hunit τ (hdom hτ), mul_one] using hRic (q τ).1 (q τ).2
  have hshape (τ : ℝ) (hτ : τ ∈ Ioo 0 r) :=
    (ScalarShapeRigidity.eq_of_trace_eq g hn C hC R hR I q hq h0 hunit D hD k r hr hradius
      hdom (fun σ hσ => (hS σ hσ).1) hRic' htrace τ hτ).1

  intro a b w z hw hz
  have hang := angular_metric_eq g C hC R hR F hF p v D hD k r hbefore hdom hmodel hshape
    ⟨w, hw⟩ ⟨z, hz⟩ ht'
  rw [Geo0701.RadialData.angularMetric_apply g F p v t (hdom ht')] at hang
  obtain ⟨hExp, _⟩ := Geo0701.RadialData.radialIdentity hF p v t (hdom ht')
  have hvv : pairing g p v.val v.val = 1 := by
    rw [← P202.Geometry.SmoothMetrics.tangentNorm_sq, v.property]
    norm_num
  let L := fiberDifferential S F p (t • v.val)
  let B := pairing g (fiberExponential F p (t • v.val))
  -- Cancel the positive radius in Gauss’s identity to evaluate the radial and mixed terms.
  have hgauss (x : TangentSpace S p) : B (L (t • v.val)) (L x) = pairing g p (t • v.val) x :=
    P202.Geometry.ConstantCurvaturePolar.gauss_selected g C hC F hF p (t • v.val) x hExp
  have hrad : B (L v.val) (L v.val) = 1 := by
    apply mul_left_cancel₀ ht.ne'
    simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, hvv] using hgauss v.val
  have hcross (x : TangentSpace S p) (hx : pairing g p x v.val = 0) : B (L v.val) (L x) = 0 := by
    have hx' : pairing g p v.val x = 0 := (g.symmetric p v.val x).trans hx
    have he : t * B (L v.val) (L x) = 0 := by
      simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, hx', mul_zero] using hgauss x
    exact (mul_eq_zero.mp he).resolve_left ht.ne'
  have hw' : B (L w) (L v.val) = 0 := (g.symmetric _ _ _).trans (hcross w hw)
  have hang' : B (L (t • w)) (L (t • z)) = ModelFunctions.s k t ^ 2 * pairing g p w z := by
    simpa only [polarDifferential, zero_smul, zero_add] using hang
  change B (L (a • v.val + t • w)) (L (b • v.val + t • z)) =
    a * b + ModelFunctions.s k t ^ 2 * pairing g p w z
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hrad, hw', hcross z hz, mul_zero, mul_one,
    add_zero, zero_add]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hang'
  rw [← hang']
  ring

end Geo0701.TracePolarRigidity
