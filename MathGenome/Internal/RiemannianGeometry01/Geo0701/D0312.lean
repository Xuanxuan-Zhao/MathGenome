import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.D0312
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RoundPoleCharts
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0412
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PoleDistanceSum
import MathGenome.Internal.RiemannianGeometry01.Geo0701.OpenCurvatureTransfer
import MathGenome.Internal.RiemannianGeometry01.Geo0701.MaximalRoundSpaceForm
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PolarVolumeIntegration

import MathGenome.Internal.RiemannianGeometry01.Geo0701.RoundPoleCharts
set_option autoImplicit false

namespace Geo0701.D0312

open Set
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
  P202.CompletenessData P202.CompleteExponentialData P202.MyersData P202.SpaceFormData
  P202.KillingHopfData P202.ConstantCurvaturePolarData
open P202.Geometry.CompleteExponentialMinimizers (lengthDistance_continuous lengthDistance_self)
open P202.Geometry.ExponentialNormalCoordinates (family_exists)
open P202.Geometry.PolarVolumeIntegration (positive_curvature_radius)
open Specs.Geo0701.PolarIsometry (BallIdentification)

universe u v

private theorem diameter_attained {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ConnectedSpace M] {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (hcompact : IsCompact (univ : Set M)) :
    ∃ p q : M, lengthDistance g p q = lengthDiameter g := by
  let distancePair := fun z : M × M => lengthDistance g z.1 z.2
  have hcompactPair : IsCompact (univ : Set (M × M)) := by
    simpa only [univ_prod_univ] using hcompact.prod hcompact
  obtain ⟨⟨p, q⟩, _, hmax⟩ := hcompactPair.exists_isMaxOn univ_nonempty
    (lengthDistance_continuous g).continuousOn
  have hub : distancePair (p, q) ∈ upperBounds (range distancePair) := by
    rintro _ ⟨z, rfl⟩
    exact isMaxOn_iff.mp hmax z (mem_univ z)
  have hmem : distancePair (p, q) ∈ range distancePair := mem_range_self (p, q)
  exact ⟨p, q, le_antisymm (le_csSup ⟨_, hub⟩ hmem) (csSup_le ⟨_, hmem⟩ hub)⟩

private theorem diameter_eq_of_crossIsometry {n : ℕ} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
    {g : RiemannianMetric S} {h : RiemannianMetric T} (e : CrossIsometry S T g h) :
    lengthDiameter g = lengthDiameter h := by
  unfold lengthDiameter
  congr 1
  ext r
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    exact ⟨(e.homeomorph x, e.homeomorph y), e.distance x y⟩
  · rintro ⟨⟨x, y⟩, rfl⟩
    refine ⟨(e.homeomorph.symm x, e.homeomorph.symm y), ?_⟩
    simpa only [Homeomorph.apply_symm_apply] using
      (e.distance (e.homeomorph.symm x) (e.homeomorph.symm y)).symm

/-- The bound and rigidity follow with the two-pole polar chart result as a premise. -/
theorem cheng_maximal_diameter_conditional
    (roundCharts : Specs.Geo0701.RoundPoleCharts.round_pole_chartsType.{u}) :
    Specs.Geo0701.D0312.cheng_maximal_diameterType.{u} := by
  intro n M _ _ S g C hC R hR hn k hk hRic hcomplete
  obtain ⟨_, hbound, hcompact, _⟩ := C0412.bonnet_myers S g C hC R hR hn k hk hRic hcomplete
  refine ⟨hbound, ?_, ?_⟩
  · intro heq
    obtain ⟨p, q, hpq⟩ := diameter_attained g hcompact
    have hpqRadius := hpq.trans heq
    obtain ⟨ha, hcurv, hrad⟩ := positive_curvature_radius k hk
    have hRic' : P202.PolarComparisonData.RicciLowerBound g R k := by
      intro x w
      rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
      exact hRic x w
    have hreal : (Specs.Geo0701.ModelFunctions.bValue k).toReal = Real.pi / Real.sqrt k := by
      simp [Specs.Geo0701.ModelFunctions.bValue, P202.PolarIntegrationData.rho, hk,
        div_nonneg Real.pi_pos.le (Real.sqrt_nonneg k)]
    have hsum := PoleDistanceSum.distanceSum S g hn hcomplete C hC R hR k hk hRic' p q
      (hpqRadius.trans hreal.symm)
    rw [hreal, ← hrad] at hsum
    obtain ⟨F, hF⟩ := family_exists S C
    obtain ⟨hpBall, hqBall, _, A, B, hB, G, _, hcharts⟩ :=
      roundCharts g hn hcomplete C hC R hR F hF p q k hk hRic' (hpqRadius.trans hrad.symm) hsum
    let : ConnectedSpace (Sphere n (Real.sqrt k)⁻¹) := hB.1
    obtain ⟨o', _, _, _, hpChart, hqChart⟩ := hcharts (Classical.choice inferInstance)
    obtain ⟨Q, hQ, hKmodel⟩ := hB.2.2.2.1
    have curvature_on_ball {z : M} {w : Sphere n (Real.sqrt k)⁻¹}
        (chart : BallIdentification g B.metric F G z w (Real.pi * (Real.sqrt k)⁻¹))
        (x : M) (hx : x ∈ P202.PolarIntegrationData.metricBall g z
          (Real.pi * (Real.sqrt k)⁻¹))
        (a b : TangentSpace S x)
        (hab : LinearIndependent ℝ ![a, b]) : sectionalCurvature g R x a b hab = k := by
      obtain ⟨L₀, hL₀⟩ := chart.1
      obtain ⟨f, j, hiso, _⟩ := chart.2 L₀ hL₀
      obtain ⟨_, L, hL, _⟩ := hiso.2.2.2.2.2.2.1 x hx
      obtain ⟨hImage, heqK⟩ := OpenCurvatureTransfer.sectionalCurvature_eq hiso
        C B.connection hC B.leviCivita R Q hR hQ x hx L hL a b hab
      exact heqK.trans ((hKmodel _ _ _ hImage).trans hcurv)
    have hne : p ≠ q := by
      intro hpEq
      rw [hpEq, lengthDistance_self] at hpqRadius
      exact (div_pos Real.pi_pos (Real.sqrt_pos.mpr hk)).ne' hpqRadius.symm
    have hK : ConstantSectional g R k := by
      intro x a b hab
      by_cases hx : x = q
      · apply curvature_on_ball hqChart x _ a b hab
        rw [hqBall]
        simpa only [mem_compl_iff, mem_singleton_iff, hx] using hne.symm
      · apply curvature_on_ball hpChart x _ a b hab
        rw [hpBall]
        exact hx
    obtain ⟨A', B', _, he⟩ := MaximalRoundSpaceForm.maximal_round_space_form
      n hn M S g C hC R hR k hk hK hcomplete p q hpqRadius
    exact ⟨A', B', he⟩
  · rintro ⟨A, B, ⟨e⟩⟩
    have ha : 0 < 1 / Real.sqrt k := one_div_pos.mpr (Real.sqrt_pos.mpr hk)
    have hrealized : ∃ (A' : EuclideanModel (n + 1))
        (B' : SphericalModel n (1 / Real.sqrt k) A'),
        Specs.Geo0701.ModelRadius.SphericalDistances B' := by
      rw [one_div]
      obtain ⟨_, A', B', _, _, hdist, _⟩ := (ModelRadius.models n hn).2.1 k hk
      exact ⟨A', B', hdist⟩
    obtain ⟨A', B', hdist⟩ := hrealized
    obtain ⟨i, _⟩ := SphereUniqueness.sphere_identity n hn (1 / Real.sqrt k) ha B B'
    rw [diameter_eq_of_crossIsometry e, diameter_eq_of_crossIsometry i, hdist.1, mul_one_div]

end Geo0701.D0312

universe v8_closure_08a1392bbbdc653c_u0
theorem _root_.«Geo0701».«D0312».«cheng_maximal_diameter» : _root_.«Specs».«Geo0701».«D0312».«cheng_maximal_diameterType».{v8_closure_08a1392bbbdc653c_u0} :=
  @_root_.«Geo0701».«D0312».«cheng_maximal_diameter_conditional».{v8_closure_08a1392bbbdc653c_u0} (@_root_.«Geo0701».«RoundPoleCharts».«round_pole_charts».{v8_closure_08a1392bbbdc653c_u0})
