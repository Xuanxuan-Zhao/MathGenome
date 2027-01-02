import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_A03
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ShortGeodesic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TubeVolume

noncomputable section
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.CurvatureData
open P202.Geometry.RicciScalarBianchi (exists_orthonormal_basis orthonormal_repr)
open P202.Geometry.SmoothMetrics (tangentNorm_sq)
open Specs.IndexGeometry.GEO12.ShortGeodesic
open Geo0701.Specs.ClosedGeodesics
namespace IndexGeometry.GEO12
set_option maxHeartbeats 1000000

/-- Expand the lowered curvature in a chosen orthonormal basis to pass
from the frame bound to the coordinate bound used for short geodesics. -/
theorem Tube.curvatureBound.rmBound {n : ℕ} {X : Type} [TopologicalSpace X]
    {S : SmoothManifold n .euclidean X} {g : P202.MetricData.RiemannianMetric S}
    {R : CurvatureTensor S} (h : Tube.curvatureBound g R) : RmBound g R := by
  intro p
  obtain ⟨b,hb⟩ := exists_orthonormal_basis g p
  refine ⟨b.equivFun, fun i => curvatureForm g R p (b i.1) (b i.2.1)
    (b i.2.2.1) (b i.2.2.2), ?_, ?_, ?_⟩
  · intro x
    rw [← tangentNorm_sq, Tube.parseval g p b hb]
    exact Finset.sum_congr rfl fun i _ => by
      rw [b.equivFun_apply, orthonormal_repr g p b hb, P202.MetricData.pairing,
        g.symmetric p (b i) x]
  · intro x y z w
    conv_lhs =>
      rw [← b.sum_repr x]
      simp only [_root_.map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, Finset.mul_sum]
    conv_lhs =>
      rw [← b.sum_repr y]
      simp only [_root_.map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, Finset.mul_sum]
    conv_lhs =>
      rw [← b.sum_repr z]
      simp only [_root_.map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, Finset.mul_sum]
    conv_lhs =>
      rw [← b.sum_repr w]
      simp only [_root_.map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, Finset.mul_sum]
    simp only [Slots, Fintype.sum_prod_type, curvatureForm, b.equivFun_apply]
    iterate 4 refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  · simpa only [Slots, Fintype.sum_prod_type] using h p b hb

theorem minimumInjectivityFromVolumes :
    Specs.IndexGeometry.GEO12.minimumInjectivityFromVolumes := by
  intro n
  obtain ⟨r₀,K,hr₀,hK,hTube⟩ := Tube.volumeBound n
  refine ⟨r₀, 2*K, hr₀, by positivity, ?_⟩
  intro ι fin M top conn comp S g C R F hC hR hF h i V
  suffices upper : i < ENNReal.ofReal Real.pi →
      ∃ (a : ι) (q : M a), ∀ r : ℝ, 0 < r → r ≤ r₀ →
        V a q r ≤ ENNReal.ofReal (2*K * i.toReal * r ^ (n - 1)) by
    refine ⟨upper, ?_⟩
    intro r v hr hr' hv lower b
    have hd : 0 < 2*K * r ^ (n - 1) := by positivity
    refine ⟨lt_min Real.pi_pos (div_pos hv hd), ?_⟩
    by_cases hi : i < ENNReal.ofReal Real.pi
    · obtain ⟨a,q,hq⟩ := upper hi
      have hv' := (ENNReal.ofReal_le_ofReal_iff (by positivity :
        0 ≤ 2*K * i.toReal * r ^ (n - 1))).mp ((lower a q).trans (hq r hr hr'))
      apply (ENNReal.ofReal_le_iff_le_toReal hi.ne_top).mpr
      refine (min_le_right _ _).trans ((div_le_iff₀ hd).mpr ?_)
      exact hv'.trans_eq (by ring)
    · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (le_of_not_gt hi)
  intro hi
  obtain ⟨_,hip,a,_,P,q,hq,_,hlen⟩ :=
    Support.ShortGeodesic.realization M S g C R F hC hR hF (fun a => (h a).rmBound) hi
  have hpos : 0 < ENNReal.ofReal (closedGeodesicLength (g a) P q) :=
    hlen.trans_gt (ENNReal.mul_pos (by norm_num) hip.ne')
  have hL : closedGeodesicLength (g a) P q = 2 * i.toReal := by
    rw [← ENNReal.toReal_ofReal (ENNReal.ofReal_pos.mp hpos).le, hlen, ENNReal.toReal_mul]
    simp [i]
  refine ⟨a, (q 0).1, ?_⟩
  intro r hr hr'
  have ht := hTube (S a) (g a) (C a) (hC a) (R a) (hR a) (h a) P q hq.1 r hr hr'
  rw [hL, ← mul_assoc K, mul_comm K 2] at ht
  refine le_trans (MeasureTheory.measure_mono ?_) ht
  intro x hx
  exact ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, hx⟩

end IndexGeometry.GEO12
