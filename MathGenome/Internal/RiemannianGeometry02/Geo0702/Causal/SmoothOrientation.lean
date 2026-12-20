import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.SmoothOrientation
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ConeTopology
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.SectionExtension
import Mathlib.Analysis.Convex.Combination
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal.SmoothOrientation

open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.TangentBundleData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.SectionExtension
  _root_.SmoothManifolds.SectionExtensionData
open _root_.P202.MetricData (tangentStructure tangentRealization)
open _root_.P202.ConnectionData (tangentBundle originalField)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.SmoothOrientation
open Set
open scoped Topology

universe u

open private openCone convex_openCone from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ConeAlgebra

private theorem convex_future {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : LorentzMetric S}
    (o : TimeOrientation g) (p : M) : Convex ℝ (o.future p) := by
  obtain ⟨e, _, hfuture, _, _, _⟩ := ConeAlgebra.adaptedCoordinates o p
  have he : o.future p = e ⁻¹' openCone := Set.ext hfuture
  rw [he]
  exact convex_openCone.linear_preimage e.toLinearMap

/-- A smooth partition of unity patches the locally defined future timelike fields. -/
theorem smoothFutureField : SmoothFutureFieldType.{u} := by
  intro n M _ S g o
  let _ := (tangentStructure S).topology
  classical
  choose U hU hpoint X hX hfuture using ConeTopology.existsLocalFutureField o
  obtain ⟨ρ, ⟨hsmooth, hnonneg, hfinite, hsum⟩, hsub⟩ :=
    SmoothManifolds.exists_smooth_partition S U hU (fun p => ⟨p, hpoint p⟩)
  let W : M → (p : M) → TangentSpace S p := fun i p => ρ i p • X i p
  have hW (i : M) : SmoothSection (tangentBundle S) (W i) := by
    refine weighted_section_smooth (tangentBundle S) (hsmooth i) ?_ (hsub i)
    intro p hp
    exact SmoothManifolds.manifoldContDiffAt_comp
      (tangentStructure S).manifold.smoothStructure.property.1.1
      (hX i p hp) ((tangentRealization S).smooth_from_original ⟨p, X i p⟩)
  have hsupp (i : M) : sectionSupport (W i) ⊆ sectionSupport (ρ i) := by
    apply closure_mono
    intro p hp
    exact fun hz : ρ i p = 0 => hp (by simp [W, hz])
  let Y : P202.ConnectionData.Field S :=
    ⟨fun p => ∑ᶠ i, W i p, section_finsum_smooth (tangentBundle S) W hW (hfinite.subset hsupp)⟩
  refine ⟨Y.val, (originalField S Y).smooth, fun p => ?_⟩
  change (∑ᶠ i, ρ i p • X i p) ∈ o.future p
  apply (convex_future o p).finsum_mem (z := fun i => X i p) (fun i => hnonneg i p) (hsum p)
  intro i hi
  exact hfuture i p (hsub i (subset_closure hi))

end Geo0702.Causal.SmoothOrientation
