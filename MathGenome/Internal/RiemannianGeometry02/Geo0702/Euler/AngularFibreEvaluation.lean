import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularFibreEvaluation
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularFibreFrameRestriction
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.AngularFibreGeometry
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.AngularFibreOrientedBasis

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.AngularFibreFrameRestriction
/-! Assemble the fibre restriction on the common unit-fibre atlas. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace Geo0702.Euler.AngularFibreEvaluation

open SmoothManifolds.AtlasData SmoothManifolds.MapData
open Specs.Geo0702.Euler.AngularForm
open Specs.Geo0702.Euler.AngularFibreEvaluation (angularFibreAreaType)
open Specs.Geo0702.Euler.AngularFibreFrameRestriction (angularFibreFrameRestrictionType)
open P202.Geometry.PullbackConnections (pullFrame)
open Geo0702.Euler.AngularFibreGeometry (unitFibreGeometry)
open Geo0702.Euler.AngularFibreOrientedBasis
  (exists_positive_orthonormal_basis_first sphericalArea_eq_of_positive_orthonormal)

universe u v

/-- The adapted-frame restriction gives the angular form on the whole unit fibre. -/
theorem angularFibreArea_conditional (restriction : angularFibreFrameRestrictionType.{u,v}) :
    angularFibreAreaType.{u,v} := by
  classical
  intro n m a M _ S ι E _ _ _ B hm g o C hU T π hp P D
    g' o' s D₁ Ψ hg ho hs hD₁ hΨ
  let _ := P.space.topology
  have geometry := @unitFibreGeometry n m a M _ S ι E _ _ _ B hm g o hU
  have geometry := geometry hp
  have geometry := geometry g' o' hg ho
  have restrict := @restriction n m a M _ S ι E _ _ _ B hm g o C hU
  have restrict := restrict hp
  have restrict := restrict g' o' s D₁ Ψ
  have restrict := restrict hg ho hs hD₁ hΨ
  intro p
  let _ : TopologicalSpace (E p) := fibreTopology (r := 2*m) p
  have geometry := geometry p
  change ∃ Q : SmoothManifold (2*m-1) .euclidean (UnitFibre g p), _ at geometry
  let Q := Classical.choose geometry
  have hEmb := (Classical.choose_spec geometry).1
  have frames := (Classical.choose_spec geometry).2
  have hi : IsSmoothMap Q T (fibreInclusion g p) := hEmb.1
  have restrict := restrict p Q hi
  refine ⟨Q, hi, hEmb, ?_⟩
  intro e he heo
  have hcoord := (frames e he heo).1
  refine ⟨hcoord, ?_, ?_⟩
  · intro x V
    -- Use a basis whose first vector is the outward normal at this point.
    have hr : 1 < 2*m := by omega
    let w : E p := x.val
    have hw : g.form p w w = 1 := x.property
    have adapted := @exists_positive_orthonormal_basis_first (E p) _ _ (2*m) hr
      (g.form p) (g.symmetric p) (g.positive p) e (o.fiber p) w hw
    let f := Classical.choose adapted
    have hf₀ := (Classical.choose_spec adapted).1
    have hfo := (Classical.choose_spec adapted).2.1
    have hf := (Classical.choose_spec adapted).2.2
    have frame := frames f hf hfo
    have hfcoord := frame.1
    have harea := sphericalArea_eq_of_positive_orthonormal hm e f he hf
      (heo.trans hfo.symm) hcoord hfcoord x V
    refine frame.2.elim fun W onW => onW.elim fun hW openW =>
      openW.elim fun hpW atP => atP.elim fun b data => ?_
    have hb := data.2.1
    have hj := data.2.2.1
    have hc := data.2.2.2.1
    have hcb := data.2.2.2.2
    have hlocal := restrict f hf hfo hfcoord W hW hpW b hb
    have hx := hlocal hj hc
      (fun y i => congrArg (fun basis : Module.Basis (Fin (2*m)) ℝ (E p) => basis i)
        (hcb y)) x hf₀.symm
    exact (hx.2.2 V).trans (congrArg (angularCoefficient m * ·) harea.symm)
  · refine (frames e he heo).2.elim fun W onW => onW.elim fun hW openW =>
      openW.elim fun hpW atP => atP.elim fun b data => ?_
    let U : Set (Punctured (r := 2*m) (E := E)) := π ⁻¹' W
    let hV : IsOpen U := hW.preimage (continuous_iff_continuousAt.mpr (fun z => (hp z).1))
    let c := pullFrame B π hp P hW b
    have hb := data.2.1
    have hj := data.2.2.1
    have hc := data.2.2.2.1
    have hcb := data.2.2.2.2
    have hentries (y : UnitFibre g p) (i : Fin (2*m)) :=
      congrArg (fun basis : Module.Basis (Fin (2*m)) ℝ (E p) => basis i) (hcb y)
    refine ⟨U, hV, c, (fun _ => hpW), hj, hc, hentries, ?_⟩
    have hlocal := restrict e he heo hcoord W hW hpW b hb
    intro first A₀ A₁ Δ x hx
    have h := hlocal hj hc hentries x hx
    exact ⟨h.1, h.2.1⟩

end Geo0702.Euler.AngularFibreEvaluation

universe v8_closure_4ed368eed6a192c7_u0 v8_closure_4ed368eed6a192c7_u1
theorem _root_.«Geo0702».«Euler».«AngularFibreEvaluation».«angularFibreArea» : _root_.«Specs».«Geo0702».«Euler».«AngularFibreEvaluation».«angularFibreAreaType».{v8_closure_4ed368eed6a192c7_u0, v8_closure_4ed368eed6a192c7_u1} :=
  @_root_.«Geo0702».«Euler».«AngularFibreEvaluation».«angularFibreArea_conditional».{v8_closure_4ed368eed6a192c7_u0, v8_closure_4ed368eed6a192c7_u1} (@_root_.«Geo0702».«Euler».«AngularFibreFrameRestriction».«angularFibreFrameRestriction».{v8_closure_4ed368eed6a192c7_u0, v8_closure_4ed368eed6a192c7_u1})
