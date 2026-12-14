import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.D0314
import MathGenome.Internal.RiemannianGeometry01.Geo0701.MinimizingPolygon
import MathGenome.Internal.RiemannianGeometry01.Geo0701.SmoothMinimizingPolygon
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0701.D0314

open SmoothManifolds.AtlasData SmoothManifolds.ModelData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
open Geo0701.FreeLoops.Specs (Loop freelyHomotopic normalize length)
open Set unitInterval
open scoped ENNReal

open private polygon_prefix_length arclengthTime_one from MathGenome.Internal.RiemannianGeometry01.Geo0701.SmoothMinimizingPolygon
open private smooth_position from MathGenome.Internal.RiemannianGeometry01.Geo0701.ShortPolygons

universe u

theorem exists_minimizing_closed_geodesic : Specs.exists_minimizing_closed_geodesicType.{u} := by
  intro n M _ _ _ S _hn g α hα
  obtain ⟨C, δ, connector, hC, hδ, hsmall, hc⟩ := ShortLoopHomotopy.connector_exists g
  obtain ⟨k, v, polygon, hpoly, hclass, hpos, hmin⟩ :=
    MinimizingPolygon.minimize g C hδ connector hsmall hc α hα
  let homotopy := LoopClassTransport.freelyHomotopicEquivalence (M := M)
  have hpolyMin (γ : Loop M) (hγ : freelyHomotopic polygon γ) :
      length g polygon ≤ length g γ :=
    hmin γ (homotopy.trans hclass hγ)
  let L : ℝ := ∑ i, SmoothMinimizingPolygon.Specs.edgeLength g v i
  have hpolyLen : length g polygon = ENNReal.ofReal L := by
    rw [LoopLength.loop_length, unitInterval.univ_eq_Icc,
      polygon_prefix_length g C hC hδ connector hc v polygon hpoly 1, arclengthTime_one]
  have hL : 0 < L := by
    by_contra! h
    rw [hpolyLen, ENNReal.ofReal_eq_zero.mpr h] at hpos
    exact (lt_irrefl 0) hpos
  obtain ⟨q, β, hunit, _, htrace, hpolyβ, hlenEq, hlen, hintegral, _⟩ :=
    SmoothMinimizingPolygon.smooth g C hC hδ connector hsmall hc v polygon hpoly hpolyMin hL
  have hgeodesic : IsGeodesicOn S C univ q := hunit.1.2.1
  have hminL (γ : Loop M) (hγ : freelyHomotopic α γ) : ENNReal.ofReal L ≤ length g γ := by
    rw [← hpolyLen]
    exact hmin γ hγ
  refine ⟨C, L, q, β, hC, hunit, ?_, htrace, homotopy.trans hclass hpolyβ, hintegral,
    hlen, hminL, ?_⟩
  · intro t e he ht
    let J : D13Unified.OpenTimeInterval := ⟨⟨univ, ⟨0, mem_univ 0⟩, inferInstance⟩, isOpen_univ⟩
    exact smooth_position C J q (mem_univ 0) hgeodesic (mem_univ t) e he ht
  · intro a b hab c hclosed
    dsimp only
    intro hcClass
    apply (ENNReal.ofReal_le_ofReal_iff (P202.Geometry.LengthDistance.length_nonneg g c)).mp
    refine (hminL _ hcClass).trans ?_
    rw [LoopLength.normalize_length g hab _ hclosed c (fun _ => rfl)]
    exact LoopLength.piecewiseC1_bound g c

end Geo0701.D0314
