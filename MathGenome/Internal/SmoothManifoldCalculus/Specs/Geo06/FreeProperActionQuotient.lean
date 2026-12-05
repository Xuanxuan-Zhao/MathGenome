import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OpenSubmanifoldsAndProducts
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldMapClasses
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch08.FreeProperQuotient

/-! GEO-06 D04.03, on the orbit set with the coinduced quotient topology. -/
namespace Specs.Geo06.FreeProperActionQuotient

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.SmoothDescentData
open _root_.SmoothManifolds.FreeProperQuotientData (OrbitSpace orbitProjection IsSmoothCovering)
open Specs.Geo06.ManifoldMapClasses (IsProperValue IsSubmersionValue)
open Specs.Geo06.OpenSubmanifoldsAndProducts (ProductMapProperty)
open Topology

universe u v

/-- The ordinary product structures used to state smoothness of the group law
and action are characterized by the product mapping property. -/
def free_proper_action_quotientType : Prop :=
  ∀ {d n : ℕ} {a b c e : ModelKind} {G M : Type u}
    [TopologicalSpace G] [TopologicalSpace M] [Group G] [MulAction G M] [Nonempty M]
    (A : SmoothManifold d a G) (B : SmoothManifold n b M)
    (P : SmoothManifold (d + d) c (G × G))
    (R : SmoothManifold (d + n) e (G × M)),
    intrinsicBoundary A = ∅ → intrinsicBoundary B = ∅ →
    ProductMapProperty.{u,u,u} A A P → ProductMapProperty.{u,u,u} A B R →
    IsSmoothMap P A (fun z => z.1 * z.2) →
    IsSmoothMap A A (fun g => g⁻¹) →
    IsSmoothMap R B (fun z => z.1 • z.2) →
    (∀ (g : G) (x : M), g • x = x → g = 1) →
    IsProperValue (fun z : G × M => (z.2, z.1 • z.2)) →
    let q : M → OrbitSpace G M := orbitProjection
    d ≤ n ∧ IsClosed {z : M × M | q z.1 = q z.2} ∧ IsOpenQuotientMap q ∧
    T2Space (OrbitSpace G M) ∧ SecondCountableTopology (OrbitSpace G M) ∧
    ∃ Q : SmoothManifold (n - d) .euclidean (OrbitSpace G M),
      intrinsicBoundary Q = ∅ ∧
      IsSmoothMap B Q q ∧ IsSubmersionValue B.smoothStructure.val Q.smoothStructure.val q ∧
      HasSmoothLocalSections B Q q ∧
      (∀ {k : ℕ} {f : ModelKind} (T : SmoothManifold k f (OrbitSpace G M)),
        IsSmoothMap B T q → IsSubmersionValue B.smoothStructure.val T.smoothStructure.val q →
        k = n - d ∧ intrinsicBoundary T = ∅ ∧
          IsSmoothMap Q T id ∧ IsSmoothMap T Q id) ∧
      (∀ T : SmoothManifold (n - d) .euclidean (OrbitSpace G M),
        IsSmoothMap B T q → IsSubmersionValue B.smoothStructure.val T.smoothStructure.val q →
        T.smoothStructure = Q.smoothStructure) ∧
      (∀ {k : ℕ} {f : ModelKind} {N : Type v} [TopologicalSpace N]
        (T : SmoothManifold k f N) (h : OrbitSpace G M → N),
        IsSmoothMap Q T h ↔ IsSmoothMap B T (h ∘ q)) ∧
      (∀ {k : ℕ} {f : ModelKind} {N : Type v} [TopologicalSpace N]
        (T : SmoothManifold k f N) (h : M → N), IsSmoothMap B T h →
        (∀ (g : G) (x : M), h (g • x) = h x) →
        ∃! hbar : OrbitSpace G M → N, IsSmoothMap Q T hbar ∧ hbar ∘ q = h) ∧
      (DiscreteTopology G → IsSmoothCovering B Q q)

end Specs.Geo06.FreeProperActionQuotient
