import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LeafBundle

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Holonomy.HolonomyLieGroups

open Set Bundle _root_.Geo0702
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
  _root_.SmoothManifolds.LieBracketData
open P202.ConnectionData Geo0702.FrameData Specs.Geo0702.Core.Frames
open _root_.SmoothManifolds.PathIntegrationData (Subdivision)
open Specs.Geo0702.Core.OrthogonalGroup (Mat O dim)
open Specs.Geo0702.Holonomy.Accessible Specs.Geo0702.Holonomy.Horizontal
  Specs.Geo0702.Holonomy.HorizontalPaths Specs.Geo0702.Holonomy.ImmersedGroup
  Specs.Geo0702.Holonomy.LeafBundle Specs.Geo0702.Holonomy.LoopSets
open scoped Matrix

universe u v

/-- Put an endomorphism of the fibre in the coordinates of the given frame. -/
def inFrame {r : ℕ} {V : Type u} [AddCommGroup V] [Module ℝ V]
    (e : Euclidean r ≃ₗ[ℝ] V) (J : V ≃ₗ[ℝ] V) : Euclidean r ≃ₗ[ℝ] Euclidean r :=
  (e.trans J).trans e.symm

/-- Restricted holonomy in orthonormal coordinates. -/
def restrictedMatrices {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    {g : SmoothFiberMetric B} {C : Connection B}
    (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (q : {p : FrameTotal g // True}) : Set (ULift.{u} (O r)) :=
  {k | ∃ J : fiberOrthogonalGroupValue (g.form q.val.1),
    J ∈ restrictedHolonomyValue C g hC q.val.1 ∧
    ∀ z : Euclidean r, (J : E q.val.1 ≃ₗ[ℝ] E q.val.1) (q.val.2.val z) =
      q.val.2.val ((k.down : Mat r) *ᵥ z)}

/-- The orthonormal leaf with its intrinsic Lie group and principal bundle.
The connected component is taken in the topology of the submersion fibre. -/
def OrthonormalHolonomyLieGroups : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    (g : SmoothFiberMetric B) (C : Connection B)
    (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form),
    ∃ (L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r)))
      (H : LieGroupStructure L)
      (F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r))
        g (fun _ => True) L H)
      (ω : FrameConnection F C) (X : CoordinateLiftFamily F ω),
      letI := F.topology
      ∀ q : {p : FrameTotal g // True},
        ∃ D : OrbitAtlas.Atlas X.field q,
          LiftsHorizontalPaths X q D ∧ HorizontalEndpoints X q ∧ Projection X q D ∧
          HolonomyFiber X q hC ∧
          ∃ K : FiberGroup hC X q D, Nonempty (LeafPrincipal hC X q D K) ∧
            ∀ k : K.subgroup, k ∈ @connectedComponent K.subgroup K.topology 1 ↔
              k.val ∈ restrictedMatrices hC q

/-- The arbitrary frame after the fixed right change of basis. The image
consists of frames of the prescribed Gram matrix, which identifies with
the orthonormal frame bundle by the inverse change of basis. -/
def changeFrame {r : ℕ} {M : Type u} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    {g : ∀ p, LinearMap.BilinForm ℝ (E p)}
    (A : Euclidean r ≃ₗ[ℝ] Euclidean r)
    (q : {q : (p : M) × MetricFrame (r := r) (g p) // True}) :
    (p : M) × (Euclidean r ≃ₗ[ℝ] E p) :=
  ⟨q.val.1, A.trans q.val.2.val⟩

/-- D01.03 in fixed Gram coordinates. The fixed change of basis identifies
horizontal paths, their endpoints, and the equivariant principal bundle
presentation with the corresponding objects through the given frame. -/
def HolonomyLieGroupsType : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    (g : SmoothFiberMetric B) (C : Connection B)
    (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (p : M) (e : Euclidean r ≃ₗ[ℝ] E p),
    ∃ (L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r)))
      (H : LieGroupStructure L)
      (F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r))
        g (fun _ => True) L H)
      (ω : FrameConnection F C) (X : CoordinateLiftFamily F ω)
      (e₀ : MetricFrame (r := r) (g.form p)),
      letI := F.topology
      let q₀ : {q : FrameTotal g // True} := ⟨⟨p, e₀⟩, trivial⟩
      let A := e.trans e₀.val.symm
      ∃ (D : OrbitAtlas.Atlas X.field q₀) (K : FiberGroup hC X q₀ D)
        (Q : LeafPrincipal hC X q₀ D K)
        (coordinate : K.subgroup →* (Euclidean r ≃ₗ[ℝ] Euclidean r)),
        letI : TopologicalSpace (OrbitPoints X q₀) := D.topology
        letI := K.topology
        let f := changeFrame (g := g.form) A
        f q₀ = ⟨p, e⟩ ∧
        Function.Injective f ∧
        range f = {w | ∀ x y, g.form w.1 (w.2 x) (w.2 y) = g.form p (e x) (e y)} ∧
        (∀ q, Q.bundle.proj q = (f q.val).1) ∧
        LiftsHorizontalPaths X q₀ D ∧ Projection X q₀ D ∧
        range (fun q : OrbitPoints X q₀ => f q.val) =
          {q | ∃ (a b : ℝ) (hab : a ≤ b) (d : Subdivision a b)
            (c : Icc a b → {q : FrameTotal g // True}),
            HorizontalOn F ω hab d c ∧
            f (c ⟨a, left_mem_Icc.mpr hab⟩) = ⟨p, e⟩ ∧
            f (c ⟨b, right_mem_Icc.mpr hab⟩) = q} ∧
        (∀ q k, HEq (f (Q.bundle.action.act q k).val).2
          ((coordinate k).trans (f q.val).2)) ∧
        Function.Injective coordinate ∧
        range coordinate =
          (fun J : fiberOrthogonalGroupValue (g.form p) => inFrame e J.val) ''
            fullHolonomyValue C g hC p ∧
        coordinate '' (@connectedComponent K.subgroup K.topology 1) =
          (fun J : fiberOrthogonalGroupValue (g.form p) => inFrame e J.val) ''
            restrictedHolonomyValue C g hC p

end Specs.Geo0702.Holonomy.HolonomyLieGroups
