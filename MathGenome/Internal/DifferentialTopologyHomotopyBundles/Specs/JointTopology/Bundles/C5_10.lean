import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C5_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BParallel
import Mathlib.Topology.Homotopy.Path

namespace JointTopology.Bundles.FlatTransport
open SmoothManifolds FormData Specs.Geo0702.Core.Principal
open scoped unitInterval
universe u

/-- Transport on endpoint-relative path classes, in traversal order.
The chart law applies to every horizontal section, independently of atlas. -/
def resultType : Prop :=
  ∀ {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] {S : Manifold n .euclidean M} {L : Manifold d .euclidean G}
    {H : LieStructure L} (B : SmoothPrincipalBundle S L H P)
    (ω : Connection B), GaugeData.IsFlat B ω →
  ∃ T : ∀ {x y : M}, Path.Homotopic.Quotient x y → ↥(B.proj ⁻¹' {x}) → ↥(B.proj ⁻¹' {y}),
    (∀ x, T (.refl x) = id) ∧
    (∀ {x y z : M} (a : Path.Homotopic.Quotient x y) (b : Path.Homotopic.Quotient y z) p,
      T (a.trans b) p = T b (T a p)) ∧
    (∀ {x y : M} (a : Path.Homotopic.Quotient x y) p, T a.symm (T a p) = p) ∧
    (∀ {x y : M} (a : Path.Homotopic.Quotient x y) (p : ↥(B.proj ⁻¹' {x})) (g : G),
      (T a ⟨B.action.act p.val g, (B.proj_act _ _).trans p.property⟩).val =
        B.action.act (T a p).val g) ∧
    (∀ {U : Set M} {hu : IsOpen U} (s : LocalSection B U hu), localForm B ω s = 0 →
      ∀ {x y : M} (a : Path x y) (h : ∀ t, a t ∈ U) (p : ↥(B.proj ⁻¹' {x})) (g : G),
      p.val = B.action.act (s.toFun ⟨a 0,h 0⟩) g →
      (T (.mk a) p).val = B.action.act (s.toFun ⟨a 1,h 1⟩) g) ∧
    ∀ (D : BParallel.Line.{u}) {x y : M} (a : Path x y) (f : ℝ → M),
      (∀ t : I, f t = a t) → BParallel.PathOn D S f 0 1 →
      ∀ (p : ↥(B.proj ⁻¹' {x})) q, BParallel.Transport D B ω f 0 1 p.val q ↔ (T (.mk a) p).val = q

end JointTopology.Bundles.FlatTransport
