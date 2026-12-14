import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.InjectivityContinuous
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.BoundedPhases
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.JointCutContinuity
import MathGenome.Internal.RiemannianGeometry01.Geo0701.UnitDirections
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology

import MathGenome.Internal.RiemannianGeometry01.Geo0701.BoundedPhases
import MathGenome.Internal.RiemannianGeometry01.Geo0701.JointCutContinuity
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PointwiseInjectivity
set_option autoImplicit false

namespace Geo0701.InjectivityRadius

open SmoothManifolds.AtlasData
open P202.CutTimeData
open Geo0701Specs.InjectivityRadius Geo0701Specs.UnitTangent
open Set Filter
open scoped ENNReal Topology

universe u

/-- Joint cut-time continuity gives continuity of its attained fiberwise minimum. -/
theorem injAt_continuous_conditional
    (hcompact : Geo0701Specs.BoundedPhases.unitPhasesCompactType.{u})
    (hjoint : Geo0701Specs.JointCutContinuity.continuousType.{u})
    (hminimum : Specs.Geo0701.PointwiseInjectivity.injAtMinimum.{u}) :
    Geo0701Specs.InjectivityContinuous.continuousType.{u} := by
  intro n M inst conn S g hn hcomplete C hLC F hF
  let : LocallyCompactSpace M :=
    SmoothManifolds.TopologicalManifold.locallyCompactSpace S.topologicalManifold
  let : T2Space M := S.topologicalManifold.hausdorff
  let := unitTangentTopologyValue g
  have hcut : Continuous (jointCutValue g F) := hjoint S g hn hcomplete C hLC F hF
  have hmin (p : M) := (hminimum S g hn hcomplete C hLC F hF p).2
  have hle (w : unitTangentValue g) :
      injAtValue g F (unitProjectionValue g w) ≤ jointCutValue g F w := by
    obtain ⟨v, hv, hvmin⟩ := hmin w.val.1
    change injAtValue g F w.val.1 ≤ cutTime g F w.val.1 ⟨w.val.2, w.property⟩
    rw [hv]
    exact hvmin _
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨K, hK, hKp⟩ := exists_compact_mem_nhds p
    let bad : Set (unitTangentValue g) :=
      {w | unitProjectionValue g w ∈ K} ∩ jointCutValue g F ⁻¹' Iic a
    have hbad : IsCompact bad :=
      (hcompact g hK).inter_right (isClosed_Iic.preimage hcut)
    have himage : IsClosed (unitProjectionValue g '' bad) :=
      (hbad.image (unitProjection_continuous g)).isClosed
    have hp : p ∉ unitProjectionValue g '' bad := by
      rintro ⟨w, ⟨_, hw⟩, hwbase⟩
      exact ha.not_ge (hwbase ▸ (hle w).trans hw)
    filter_upwards [hKp, himage.isOpen_compl.mem_nhds hp] with q hq hqgood
    by_contra! hqa
    obtain ⟨v, hv, _⟩ := hmin q
    refine hqgood ⟨unitFiberInclusionValue g q v, ⟨hq, ?_⟩, rfl⟩
    change cutTime g F q v ≤ a
    rwa [← hv]
  · intro a ha
    obtain ⟨v, hv, _⟩ := hmin p
    obtain ⟨U, hp, s, hU, hs, hsbase, hsp⟩ := unitDirection_localSection g p v
    let V : Set U := {q | jointCutValue g F (s q) < a}
    have hV : IsOpen V := isOpen_Iio.preimage (hcut.comp hs)
    have hpV : (⟨p, hp⟩ : U) ∈ V := by
      change jointCutValue g F (s ⟨p, hp⟩) < a
      rw [hsp]
      change cutTime g F p v < a
      rwa [← hv]
    have hnear : Subtype.val '' V ∈ 𝓝 p :=
      (hU.isOpenMap_subtype_val V hV).mem_nhds ⟨⟨p, hp⟩, hpV, rfl⟩
    filter_upwards [hnear] with q hq
    obtain ⟨x, hx, rfl⟩ := hq
    have h := (hle (s x)).trans_lt (show jointCutValue g F (s x) < a from hx)
    have hxbase : unitProjectionValue g (s x) = x.val := hsbase x
    rwa [hxbase] at h

end Geo0701.InjectivityRadius

universe v8_closure_12aa3134de36585f_u0
theorem _root_.«Geo0701».«InjectivityRadius».«injAt_continuous» : _root_.«Geo0701Specs».«InjectivityContinuous».«continuousType».{v8_closure_12aa3134de36585f_u0} :=
  @_root_.«Geo0701».«InjectivityRadius».«injAt_continuous_conditional».{v8_closure_12aa3134de36585f_u0} (@_root_.«Geo0701».«isCompact_unitPhases».{v8_closure_12aa3134de36585f_u0}) (@_root_.«Geo0701».«jointCut_continuous».{v8_closure_12aa3134de36585f_u0}) (@_root_.«Geo0701».«PointwiseInjectivity».«inj_at_minimum».{v8_closure_12aa3134de36585f_u0})
