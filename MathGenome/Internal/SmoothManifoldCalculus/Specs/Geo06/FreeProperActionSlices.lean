import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OpenSubmanifoldsAndProducts
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch08.FreeProperSlices

/-! The slice stage of GEO-06 D04.03. -/
namespace Specs.Geo06.FreeProperActionSlices

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.DifferentialData _root_.SmoothManifolds.FreeProperSliceData
open Specs.Geo06.OpenSubmanifoldsAndProducts (ProductMapProperty)
open Set

universe u

/-- Smoothness on ordinary product manifolds gives the bundled smooth action
interface. The products are characterized by their smooth projections and the
smoothness test for maps into them. -/
def smoothLieAction_of_productsType : Prop :=
  ∀ {d n : ℕ} {a b c e : ModelKind} {G M : Type u}
    [TopologicalSpace G] [TopologicalSpace M] [Group G] [MulAction G M]
    (A : SmoothManifold d a G) (B : SmoothManifold n b M)
    (P : SmoothManifold (d + d) c (G × G))
    (Q : SmoothManifold (d + n) e (G × M)),
    intrinsicBoundary A = ∅ → intrinsicBoundary B = ∅ →
    ProductMapProperty.{u,u,u} A A P → ProductMapProperty.{u,u,u} A B Q →
    IsSmoothMap P A (fun z => z.1 * z.2) →
    IsSmoothMap A A (fun g => g⁻¹) →
    IsSmoothMap Q B (fun z => z.1 • z.2) →
    Nonempty (SmoothLieAction A B)

/-- A free proper smooth action has an injective orbit differential at the
identity and a complementary slice of dimension `n - d` through each point.
The diffeomorphism recorded by `GlobalSlice` is the actual action map onto the
open saturation with its restricted ambient structure. Writing the inclusion
as `s ↦ 1 • s.val` gives its differential the same target fiber as the orbit
differential. -/
def free_proper_slicesType : Prop :=
  ∀ {d n : ℕ} {a b : ModelKind} {G M : Type u}
    [TopologicalSpace G] [TopologicalSpace M] [Group G] [MulAction G M]
    [Nonempty M] (A : SmoothManifold d a G) (B : SmoothManifold n b M),
    SmoothLieAction A B →
    (∀ (g : G) (p : M), g • p = p → g = 1) →
    (∀ K : Set (M × M), IsCompact K →
      IsCompact ((fun z : G × M => (z.2, z.1 • z.2)) ⁻¹' K)) →
    d ≤ n ∧
    ∀ p : M, ∃ L : TangentSpace A (1 : G) →ₗ[ℝ] TangentSpace B ((1 : G) • p),
      IsDifferential A B (fun g : G => g • p) 1 L ∧
      Function.Injective L ∧
      (∀ K : TangentSpace A (1 : G) →ₗ[ℝ] TangentSpace B ((1 : G) • p),
        IsDifferential A B (fun g : G => g • p) 1 K → K = L) ∧
      ∃ S : GlobalSlice A B p,
        ∃ J : TangentSpace S.slice (⟨p, S.contains⟩ : S.carrier) →ₗ[ℝ]
            TangentSpace B ((1 : G) • p),
          IsDifferential S.slice B (fun s : S.carrier => (1 : G) • s.val)
            ⟨p, S.contains⟩ J ∧
          IsCompl (LinearMap.range L) (LinearMap.range J)

end Specs.Geo06.FreeProperActionSlices
