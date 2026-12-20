import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.OrbitAtlas
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.HorizontalPaths
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LoopSets

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Holonomy.Accessible

open Set Bundle _root_.Geo0702
open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
  _root_.SmoothManifolds.DifferentialData _root_.SmoothManifolds.LieBracketData
  _root_.SmoothManifolds.PathIntegrationData _root_.SmoothManifolds.VectorFieldData
open P202.ConnectionData
open Geo0702.FrameData Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (Mat O dim)
open Specs.Geo0702.Holonomy.Horizontal Specs.Geo0702.Holonomy.HorizontalPaths
open Specs.Geo0702.Holonomy.OrbitData
open Specs.Geo0702.Holonomy.LoopSets (fiberOrthogonalGroupValue fullHolonomyValue)
open scoped Matrix

universe u v

variable {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {C : Connection B}

local notation "P" => {p : FrameTotal g // True}

variable [TopologicalSpace (ULift.{u} (O r))]
  {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
  {H : LieGroupStructure L}
  (F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r))
    g (fun _ => True) L H)
  (ω : FrameConnection F C)

/-- A countable covering family of base charts and the actual horizontal
lifts of their coordinate fields on the full inverse images of the charts. -/
structure CoordinateLiftFamily where
  charts : ℕ → ModelChart n .euclidean M
  charts_mem : ∀ i, charts i ∈ S.smoothStructure.val
  covers : ∀ x : M, ∃ i, x ∈ (charts i).source
  field : letI := F.topology; ℕ × Fin n → LocalField F.bundle.totalManifold
  domain : letI := F.topology
    ∀ i j, ((field (i, j)).domain : Set P) = F.bundle.proj ⁻¹' (charts i).source
  lifts : letI := F.topology
    ∀ i j (p : (field (i, j)).domain),
      ∀ e : TangentSpace S (F.bundle.proj p.val) ≃ₗ[ℝ] Euclidean n,
      IsChartCoordinates S (F.bundle.proj p.val) (charts i) e →
      differential (openManifold F.bundle.totalManifold (field (i, j)).domain)
          F.bundle.totalManifold Subtype.val
          (openManifold_inclusion F.bundle.totalManifold (field (i, j)).domain)
          p ((field (i, j)).field.val p) =
        (ω.horizontalLift p.val (e.symm (Pi.single j 1))).val

variable {F ω}

section Leaf


/-- Each horizontal path starting on the orbit has a lift to the immersed
orbit with the same smooth pieces, including smoothness up to the ends. -/
def LiftsHorizontalPaths (X : CoordinateLiftFamily F ω) (u₀ : P) (D : @OrbitAtlas.Atlas _ P F.topology _ _ X.field u₀) : Prop :=
  letI := F.topology
  letI := D.topology
  ∀ {a b : ℝ} (hab : a ≤ b) (d : Subdivision a b) (c : Icc a b → P),
    HorizontalOn F ω hab d c → c ⟨a, left_mem_Icc.mpr hab⟩ ∈ orbit X.field u₀ →
    ∃ cQ : Icc a b → ↥(orbit X.field u₀), (∀ t, (cQ t).val = c t) ∧ Continuous cQ ∧
      ∀ i < d.count, SmoothOnInterval D.manifold (IccExtend hab cQ)
        (d.point i) (d.point (i + 1))

/-- Reachability uses arbitrary compact intervals and allows point paths. -/
def HorizontalEndpoints (X : CoordinateLiftFamily F ω) (u₀ : P) : Prop :=
  letI := F.topology
  ∀ q : P, q ∈ orbit X.field u₀ ↔
    ∃ (a b : ℝ) (hab : a ≤ b) (d : Subdivision a b) (c : Icc a b → P),
      HorizontalOn F ω hab d c ∧ c ⟨a, left_mem_Icc.mpr hab⟩ = u₀ ∧
        c ⟨b, right_mem_Icc.mpr hab⟩ = q

/-- The restricted bundle projection is smooth, onto, and has everywhere
surjective intrinsic differential. -/
def Projection (X : CoordinateLiftFamily F ω) (u₀ : P) (D : @OrbitAtlas.Atlas _ P F.topology _ _ X.field u₀) : Prop :=
  letI := F.topology
  letI := D.topology
  let proj : ↥(orbit X.field u₀) → M := fun q => F.bundle.proj q.val
  ∃ hp : IsSmoothMap D.manifold S proj,
    Function.Surjective proj ∧ ∀ q, Function.Surjective (differential D.manifold S proj hp q)

/-- Conjugation into the initial frame identifies the vertical fibre of
the orbit with the full loop-transport set. -/
def HolonomyFiber (X : CoordinateLiftFamily F ω) (u₀ : P) [ConnectedSpace M]
    (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form) : Prop :=
  letI := F.topology
  let p := u₀.val.1
  {q : P | q ∈ orbit X.field u₀ ∧ F.bundle.proj q = p} =
    {q : P | ∃ k : ULift.{u} (O r), F.bundle.action.act u₀ k = q ∧
      ∃ T : fiberOrthogonalGroupValue (g.form p), T ∈ fullHolonomyValue C g hC p ∧
        ∀ z : Euclidean r, (T : E p ≃ₗ[ℝ] E p) (u₀.val.2.val z) =
          u₀.val.2.val ((k.down : Mat r) *ᵥ z)}

end Leaf

/-- The accessible part of D01.03, on a single full frame bundle and a single
countable generating family, simultaneously for every initial frame. -/
def AccessibleLeafExists : Prop :=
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
      ∀ u₀ : {p : FrameTotal g // True},
        ∃ D : OrbitAtlas.Atlas X.field u₀,
          LiftsHorizontalPaths X u₀ D ∧ HorizontalEndpoints X u₀ ∧
            Projection X u₀ D ∧ HolonomyFiber X u₀ hC

end Specs.Geo0702.Holonomy.Accessible
