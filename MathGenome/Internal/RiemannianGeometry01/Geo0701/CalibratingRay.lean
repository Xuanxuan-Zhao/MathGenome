import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.CalibratingRay
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0301
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0106
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LineLimits
import MathGenome.Internal.RiemannianGeometry01.Geo0701.UnitDirections
import Mathlib.Topology.Sequences

set_option autoImplicit false

namespace Geo0701.CalibratingRay

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.GeodesicData
  P202.ExponentialData P202.CompleteExponentialData P202.CutCriterionData P202.CutTimeData
open P202.Geometry
open P202.Geometry.CompleteExponentialMinimizers
open Filter Topology
open scoped Topology

universe u

set_option maxHeartbeats 400000 in
theorem exists_calibrating_ray : Specs.Geo0701.CalibratingRay.existsCalibratingRayType.{u} := by
  classical
  intro n M _ _ S g C hC hc F hF q hq x
  change IsUnitLine g C hC q at hq
  have hfull : FullExponentialAt F x :=
    HopfRinow.full_exponential_of_geodesicallyComplete C
      ((C0301.hopfRinow S g C hC).1.mp hc) F hF x
  -- Shift the line times so every minimizing segment has positive length.
  let D := lengthDistance g x (linePosition q 0)
  let t : ℕ → ℝ := fun j => (j : ℝ) + (D + 1)
  let r : ℕ → ℝ := fun j => lengthDistance g x (linePosition q (t j))
  have ht (j : ℕ) : 0 ≤ t j := by
    have hD : 0 ≤ D := lengthDistance_nonneg g _ _
    dsimp only [t]
    positivity
  have hr (j : ℕ) : (j : ℝ) + 1 ≤ r j := by
    have hline : lengthDistance g (linePosition q 0) (linePosition q (t j)) = t j := by
      simpa only [sub_zero, abs_of_nonneg (ht j)] using hq.2.2 0 (t j)
    have htri := lengthDistance_triangle g (linePosition q 0) x (linePosition q (t j))
    rw [hline, lengthDistance_comm g (linePosition q 0) x] at htri
    change t j ≤ D + r j at htri
    dsimp only [t] at htri
    linarith
  have hrpos (j : ℕ) : 0 < r j :=
    lt_of_lt_of_le (by positivity) (hr j)
  choose w hw using fun j => C0301.minimizingInitialVectorExists g C hC hc F hF
    x (linePosition q (t j))
  have hwNorm (j : ℕ) : tangentNorm g x (w j) = r j := (hw j).2
  let u : ℕ → UnitDirection g x := fun j =>
    ⟨(r j)⁻¹ • w j, by
      rw [SmoothMetrics.tangentNorm_smul, hwNorm, abs_of_pos (inv_pos.mpr (hrpos j)),
        inv_mul_cancel₀ (hrpos j).ne']⟩
  have hend (j : ℕ) : fiberExponential F x (r j • (u j).val) = linePosition q (t j) := by
    change fiberExponential F x (r j • ((r j)⁻¹ • w j)) = _
    rw [smul_smul, mul_inv_cancel₀ (hrpos j).ne', one_smul]
    exact (hw j).1
  have hsegment (j : ℕ) (s : ℝ) (hs : 0 ≤ s) (hsr : s ≤ r j) :
      LineLimits.distanceMinusTime g q true (t j) (fiberExponential F x (s • (u j).val)) =
        LineLimits.distanceMinusTime g q true (t j) x - s := by
    let y := fiberExponential F x (s • (u j).val)
    have hxy := distance_exponential_le_norm g C hC F hF x hfull (s • (u j).val)
    rw [SmoothMetrics.tangentNorm_smul, (u j).property, abs_of_nonneg hs, mul_one] at hxy
    have hyq := CutTime.radial_distance_le g C hC F hF x hfull (u j) hsr
    rw [hend j] at hyq
    have htri := lengthDistance_triangle g x y (linePosition q (t j))
    change r j ≤ lengthDistance g x y + lengthDistance g y (linePosition q (t j)) at htri
    change lengthDistance g x y ≤ s at hxy
    change lengthDistance g y (linePosition q (t j)) ≤ r j - s at hyq
    change lengthDistance g y (linePosition q (t j)) - t j = r j - t j - s
    linarith
  obtain ⟨e, he, hx⟩ := S.smoothStructure.property.1.1 x
  let E := (tangentStructure S).fiberCoordinates.equiv e he x hx
  let := unitDirectionTopology g x E
  let : CompactSpace (UnitDirection g x) := unitDirection_compact g x E
  let : FirstCountableTopology (UnitDirection g x) :=
    TopologicalSpace.firstCountableTopology_induced (UnitDirection g x) (Euclidean n) (fun v => E v.val)
  obtain ⟨v, φ, hφ, hv⟩ := CompactSpace.tendsto_subseq u
  refine ⟨v, ?_⟩
  intro s hs
  let y : UnitDirection g x → M := fun a => fiberExponential F x (s • a.val)
  have hy : Continuous y := by
    let := unitTangentTopology g
    have hscale : Continuous (fun a : UnitDirection g x => (⟨x, s • a.val⟩ : Phase S)) :=
      (scaleUnitTangent_continuous g).comp
        ((continuous_const (y := s)).prodMk (unitFiberInclusion_continuous g x E))
    exact continuous_iff_continuousAt.mpr fun a =>
      ((C0106.smooth S C F hF _ (hfull (s • a.val))).1).comp
        (f := fun b : UnitDirection g x => (⟨x, s • b.val⟩ : Phase S)) hscale.continuousAt
  have hyconv : Tendsto (fun j => y (u (φ j))) atTop (𝓝 (y v)) :=
    (hy.continuousAt (x := v)).tendsto.comp hv
  have hφreal : Tendsto (fun j => (φ j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have htconv : Tendsto (fun j => t (φ j)) atTop atTop :=
    tendsto_atTop_add_const_right atTop (D + 1) hφreal
  have hsr : ∀ᶠ j in atTop, s ≤ r (φ j) := by
    filter_upwards [hφreal.eventually (eventually_ge_atTop s)] with j hj
    exact hj.trans ((le_add_of_nonneg_right zero_le_one).trans (hr (φ j)))
  have hxconv := (LineLimits.tendsto g hq true x).comp htconv
  have hvconv := (LineLimits.tendsto g hq true (y v)).comp htconv
  have hmove : Tendsto
      (fun j => LineLimits.distanceMinusTime g q true (t (φ j)) (y (u (φ j))))
      atTop (𝓝 (LineLimits.busemann g q true x - s)) :=
    (hxconv.sub_const s).congr' (hsr.mono fun j hj => (hsegment (φ j) s hs hj).symm)
  -- The common Lipschitz bound controls the error from using moving points.
  have hdist : Tendsto (fun j => lengthDistance g (y v) (y (u (φ j)))) atTop (𝓝 0) := by
    have hcontinuous : Continuous (fun z : M => lengthDistance g (y v) z) :=
      (lengthDistance_continuous g).comp (continuous_const.prodMk continuous_id)
    have hlimit : Tendsto (fun j => lengthDistance g (y v) (y (u (φ j)))) atTop
        (𝓝 (lengthDistance g (y v) (y v))) :=
      (hcontinuous.continuousAt (x := y v)).tendsto.comp hyconv
    rwa [lengthDistance_self] at hlimit
  have hclose := le_of_tendsto_of_tendsto ((hvconv.sub hmove).abs) hdist
    (Eventually.of_forall fun j => LineLimits.finite_lipschitz g q true (t (φ j)) (y v)
      (y (u (φ j))))
  change LineLimits.busemann g q true (y v) = LineLimits.busemann g q true x - s
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hclose (abs_nonneg _)))

end Geo0701.CalibratingRay
