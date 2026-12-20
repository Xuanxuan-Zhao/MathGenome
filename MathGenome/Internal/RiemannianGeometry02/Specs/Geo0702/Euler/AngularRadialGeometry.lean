import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularForm

/-! The embedded unit sphere and radial map of the original metric bundle. -/

set_option autoImplicit false

namespace Specs.Geo0702.Euler.AngularRadialGeometry

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
open _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
open _root_.SmoothManifolds.MapData _root_.SmoothManifolds.MapClassData
open Specs.Geo0702.Euler.AngularForm Specs.Geo0702.Euler.Pfaffian

universe u v

def RadialProjectionPuncturedSmooth : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E}
    (g : SmoothFiberMetric B) (hU : IsOpen (nonzeroSet r E)),
    let T := (frameDomainValue B.totalManifold (nonzeroSet r E) hU).manifold
    IsSmoothMap T T (fun z => (radialProjection g z).val)

def SphereBundleGeometry : Prop :=
  ∀ {n m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    (hm : 0 < m) (g : SmoothFiberMetric B) (hU : IsOpen (nonzeroSet (2*m) E)),
    let T := (frameDomainValue B.totalManifold (nonzeroSet (2*m) E) hU).manifold
    ∃ Q : SmoothManifold (n+(2*m-1)) a (SphereBundle g),
      IsSmoothEmbedding Q T Subtype.val ∧ IsSmoothMap T Q (radialProjection g)

end Specs.Geo0702.Euler.AngularRadialGeometry
