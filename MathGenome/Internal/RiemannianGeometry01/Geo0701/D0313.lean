import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.D0313
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LineHarmonic
import MathGenome.Internal.RiemannianGeometry01.Geo0701.UnitGradient
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ParallelGradient
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LevelIsometry
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ProductFactor
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ProductLine
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GeodesicIVP

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace Geo0701.D0313

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MapData
  SmoothManifolds.MaximalFlowData SmoothManifolds.IntegralCurveData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CurveConnectionData P202.CompletenessData P202.CurvatureData P202.RicciData
  P202.KillingHopfData P202.ScalarData P202.PolarComparisonData
open Specs.Geo0701.ParallelFlow Set

universe u

private theorem reversed_line_is_integral {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    {C : Connection (tangentBundle S)} {b : GlobalSmooth S} {q : ℝ → Phase S}
    (hq : IsGeodesicOn S C univ q)
    (hvel : ∀ t : ℝ, (q t).2 = -(gradient g b).val (q t).1) :
    IsIntegralCurveOn (originalField S (gradient g b)) univ (fun t => (q (-t)).1) := by
  have hvelocity (t : ℝ) :
      HasVelocityWithinAt S (fun s => (q (-s)).1) univ t
        ((gradient g b).val (q (-t)).1) := by
    have hneg : HasDerivWithinAt (fun s : ℝ => -s) (-1) univ t :=
      (hasDerivAt_id' t).neg.hasDerivWithinAt
    have hv := P202.Geometry.CurveCovariantDerivative.velocity_reparam
      (φ := fun s : ℝ => -s) (hq (-t) (mem_univ _)).1 hneg (mapsTo_univ _ _)
    change HasVelocityWithinAt S (fun s => (q (-s)).1) univ t ((-1 : ℝ) • (q (-t)).2) at hv
    let X : TangentSpace S (q (-t)).1 := (gradient g b).val (q (-t)).1
    have heq : (-1 : ℝ) • (q (-t)).2 = X := by
      calc
        (-1 : ℝ) • (q (-t)).2 = (-1 : ℝ) • -X :=
          congrArg (fun v : TangentSpace S (q (-t)).1 => (-1 : ℝ) • v) (hvel (-t))
        _ = (1 : ℝ) • X := neg_smul_neg (1 : ℝ) X
        _ = X := one_smul ℝ X
    exact (congrArg (HasVelocityWithinAt S (fun s => (q (-s)).1) univ t) heq).mp hv
  apply P202.Geometry.GeodesicIVP.integral_of_chart_derivatives
    (originalField S (gradient g b)) isOpen_univ
  · intro t _
    exact (hvelocity t).1
  · intro t ht
    obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 (q (-t)).1
    refine ⟨e, he, hp, ?_⟩
    exact (P202.Geometry.CurveCovariantDerivative.velocity_coordinates
      (hvelocity t) ht e he hp).hasDerivAt Filter.univ_mem

theorem splitting : Specs.Geo0701.D0313.splittingType.{u} := by
  intro m M _ _ hm S g hcomplete C hC R hR hRic q hq
  have hn : 2 ≤ 1 + m := by omega
  have hRic' : RicciLowerBound g R 0 := by
    intro x v
    simpa only [mul_zero, zero_mul] using hRic x v
  obtain ⟨_, _, hb⟩ := LineHarmonic.busemann_harmonic g hn hcomplete hC hR hRic' hq
  let f := Specs.Geo0701.LineLimits.busemannValue g q true
  have hfs : f ∈ globalSmoothAlgebra S :=
    (SmoothManifolds.mem_globalSmoothAlgebra_iff S f).mpr fun x => (hb x).1
  let b : GlobalSmooth S := ⟨f, hfs⟩
  have hlap : ∀ x, laplacian g C b x = 0 := by
    intro x
    have h := LocalScalarCalculus.representative_calculus g C f x b
      (Filter.Eventually.of_forall (fun _ => rfl))
    exact h.2.2.2.2.symm.trans (hb x).2
  obtain ⟨hunit, hvel⟩ := UnitGradient.unit_gradient g C hC hcomplete q hq hfs
  have hnorm (x : M) : pairing g x ((gradient g b).val x) ((gradient g b).val x) = 1 := by
    rw [← P202.Geometry.MetricFoundation.tangentNorm_sq, hunit x, one_pow]
  obtain ⟨_, hparallel⟩ := ParallelGradient.harmonic_unit_gradient_parallel
    (SmoothManifolds.intrinsicBoundary_euclidean S) g C hC R hR hRic b hlap hnorm
  have hz : b.val (q 0).1 = 0 := by
    exact ((LineLimits.on_line g (hC := hC) hq 0).1).trans neg_zero
  have hsplit := LevelIsometry.level_isometry S g C b hC hcomplete hn
    ⟨(q 0).1, hz⟩ hunit hparallel
  obtain ⟨T, hι, k, P, h, Φ, E, hdimLevel, hind, hprod, hΦ, hflow, _, hf, hi, hmetric, hdist⟩ := hsplit
  clear hind hι hdimLevel
  -- Reindex the factor and product together so their metrics retain their types.
  have hdim : 1 + m - 1 = m := by omega
  generalize hd : 1 + m - 1 = d at T k P h hprod hf hi hmetric hdist
  have hdm : d = m := hd.symm.trans hdim
  clear hd hdim
  subst d
  let e : (ℝ × (f ⁻¹' ({0} : Set ℝ))) ≃ₜ M :=
    { toEquiv := E
      continuous_toFun := continuous_iff_continuousAt.mpr (fun p => (hf p).1)
      continuous_invFun := continuous_iff_continuousAt.mpr (fun x => (hi x).1) }
  have he : IsRiemannianIsometry h g e := by
    refine ⟨⟨⟨hf, ?_⟩, ⟨_, fun p => SmoothManifolds.differential_spec P S E hf p,
      hmetric⟩⟩, hi, hdist⟩
    intro p
    exact ⟨E.symm, hi (E p), E.symm_apply_apply p,
      Filter.Eventually.of_forall E.symm_apply_apply, Filter.Eventually.of_forall E.apply_symm_apply⟩
  obtain ⟨hconn, hcomp, hfactorRic⟩ :=
    ProductFactor.factor_properties hprod e he hcomplete C R hC hR hRic
  obtain ⟨D, hD, _⟩ := P202.Geometry.LeviCivita.exists_unique k
  obtain ⟨Q, hQ, _⟩ := P202.Geometry.CurvatureAlgebra.tensor_exists_unique D
  let y : f ⁻¹' ({0} : Set ℝ) := ⟨(q 0).1, hz⟩
  refine ⟨T, k, P, h, e, y, hconn, hcomp, ⟨D, Q, hD, hQ, hfactorRic D Q hD hQ⟩,
    hprod, he, rfl, ?_⟩
  have hr := reversed_line_is_integral hq.1 hvel
  have htraj := hΦ.unique_curve (q 0).1 (fun t => (q (-t)).1) 0 hr
    (by rw [neg_zero, hΦ.initial])
  intro t
  change E (-t, y) = (q t).1
  rw [hflow]
  simpa only [neg_neg] using (htraj (-t)).symm

theorem product_has_line : Specs.Geo0701.D0313.product_has_lineType.{u} :=
  ProductLine.slice_line

end Geo0701.D0313
