import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoDuality
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.InducedConnections

/-! Metric duality for a smooth nondegenerate metric of arbitrary signature. -/

namespace Geo0701.PseudoDuality

open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
open SmoothManifolds.FrameData SmoothManifolds.MetricSplittings
open P202.ConnectionData Geo0701.PseudoMetricData.Specs
open scoped Topology

universe u

theorem flat_smooth_conditional : Specs.flat_smoothType.{u} := by
  intro n M _ S g
  apply smooth_of_columns (tangentBundle S) (cotangentBundle S) g.form
  intro p
  obtain ⟨i, hp⟩ := (tangentBundle S).covers p
  have hOpen : IsOpen ((tangentBundle S).baseSet i) :=
    (tangentBundle S).trivialization_baseSet i ▸ ((tangentBundle S).trivialization i).open_baseSet
  refine ⟨i, i, hp, (cotangentDual S).baseSet i |>.symm ▸ hp, ?_⟩
  intro j
  have hGram := VectorSmoothAt.pi (fun k => g.smooth i j k p hp)
  refine hGram.congr ?_
  filter_upwards [hOpen.mem_nhds hp] with q hq
  funext k
  rw [(cotangentDual S).coordinates i q hq]

theorem sharp_smooth_conditional : Specs.sharp_smoothType.{u} := by
  intro n M _ S g
  have hInv := inverse_smooth (tangentBundle S) (cotangentBundle S)
    (fun p => (sharp g p).symm) (flat_smooth_conditional g)
  simpa only [LinearEquiv.symm_symm] using hInv

theorem flat_section_smooth_conditional : Specs.flat_section_smoothType.{u} := by
  intro n M _ S g X p
  exact SmoothManifolds.manifoldContDiffAt_comp
    (tangentBundle S).totalManifold.smoothStructure.property.1.1
    (X.property p) (flat_smooth_conditional g ⟨p, X.val p⟩)

theorem sharp_section_smooth_conditional : Specs.sharp_section_smoothType.{u} := by
  intro n M _ S g ω p
  exact SmoothManifolds.manifoldContDiffAt_comp
    (cotangentBundle S).totalManifold.smoothStructure.property.1.1
    (ω.property p) (sharp_smooth_conditional g ⟨p, ω.val p⟩)

theorem pairing_smooth_conditional : Specs.pairing_smoothType.{u} := by
  intro n M _ S g X Y
  let ω : Section (cotangentBundle S) :=
    ⟨fun p => g.form p (X.val p), flat_section_smooth_conditional g X⟩
  exact (P202.Geometry.InducedConnections.pairing (tangentBundle S) (cotangentDual S) ω Y).property

end Geo0701.PseudoDuality

universe v8_closure_e857abe9b223c161_u0
theorem _root_.«Geo0701».«PseudoDuality».«flat_section_smooth» : _root_.«Geo0701».«PseudoDuality».«Specs».«flat_section_smoothType».{v8_closure_e857abe9b223c161_u0} :=
  @_root_.«Geo0701».«PseudoDuality».«flat_section_smooth_conditional».{v8_closure_e857abe9b223c161_u0}
theorem _root_.«Geo0701».«PseudoDuality».«flat_smooth» : _root_.«Geo0701».«PseudoDuality».«Specs».«flat_smoothType».{v8_closure_e857abe9b223c161_u0} :=
  @_root_.«Geo0701».«PseudoDuality».«flat_smooth_conditional».{v8_closure_e857abe9b223c161_u0}
theorem _root_.«Geo0701».«PseudoDuality».«pairing_smooth» : _root_.«Geo0701».«PseudoDuality».«Specs».«pairing_smoothType».{v8_closure_e857abe9b223c161_u0} :=
  @_root_.«Geo0701».«PseudoDuality».«pairing_smooth_conditional».{v8_closure_e857abe9b223c161_u0}
theorem _root_.«Geo0701».«PseudoDuality».«sharp_section_smooth» : _root_.«Geo0701».«PseudoDuality».«Specs».«sharp_section_smoothType».{v8_closure_e857abe9b223c161_u0} :=
  @_root_.«Geo0701».«PseudoDuality».«sharp_section_smooth_conditional».{v8_closure_e857abe9b223c161_u0}
theorem _root_.«Geo0701».«PseudoDuality».«sharp_smooth» : _root_.«Geo0701».«PseudoDuality».«Specs».«sharp_smoothType».{v8_closure_e857abe9b223c161_u0} :=
  @_root_.«Geo0701».«PseudoDuality».«sharp_smooth_conditional».{v8_closure_e857abe9b223c161_u0}
