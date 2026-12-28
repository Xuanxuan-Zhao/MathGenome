import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SFramedFilling
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCollarExit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelField

noncomputable section
namespace JointTopology.Cancellation
open HandleData SurgeryData Crossing FramedFilling FirstChart FramedExpansion
  RimData FramedPolar Set Topology
open CancelData (Width Radius)
open Radial (longitude)
open scoped ContDiff
universe u
variable {d k q : ℕ} [NeZero k] [NeZero q] {L M : Closed.{u} d}
  {a : Framing L k (q+1)} {F : Framing M (k+1) q}

/-- The complete wall data on both sides of the cut are retained during
transport. The first chart extends across the rim, and the final radius
leaves an open margin in the larger family of upper disks. -/
structure Prepared (J : Replacement a M) (U : Framing M (k+1) q) where
  axes : Axes q
  e : Coordinates k
  chart : Chart e
  R : ℝ
  hR : 1 < R
  foot : Wide k (q+1) R → L.X
  footFull : Full L foot
  footEq : ∀ p, foot (includeWall hR p) = a.a p
  b : ℝ
  hb : 1 < b
  j : Wide (q+1) k b → M.X
  full : Full M j
  extendsFree : ∀ p, j (includeWall hb p) = J.insert p
  r : DRound.Rounding
  σ : ℝ
  w : Width
  cut : 8*w.val < σ
  small : σ < 1/4
  room : σ < R^2 - 1
  edgeRoom : σ < b^2 - 1
  ρ : ℝ
  rhoSmall : ρ < 1/4
  δ : Radius
  margin : δ.val < ρ
  w' : Width
  thin : w'.val < δ.val^2/4
  labelRoom : δ.val^2 + 2*w'.val < ρ^2
  T : Balls k q r w
  N : Framing M (k+1) q
  old : oldChart J N T ρ
  restrict : ∀ p : Wall (k+1) q, ∃ z : Disk q, ‖z.val‖ < 1 ∧
    ρ • z.val = δ.val • p.2.val ∧ U.a p = N.a (p.1,z)
  D : V (q+1) → ℝ
  smooth : ContDiff ℝ ∞ D
  large : ∀ y, 1 < D y
  l : ℝ
  m : ℝ
  pos : 0 < l
  gap : l < m
  unit : m < 1
  target : ∀ x : Disk k, ‖x.val‖ ≤ m → x.val ∈ e.target
  central : ∀ z : Disk q, ∀ x : V k, ‖x‖ ≤ m →
    let Z := ρ • z.val
    let p := (e.symm x,z)
    ∃ v : Wide (q+1) k b, N.a p = j v ∧ ‖v.2.val‖ < b ∧
      axes.split v.1.val = (-Real.sqrt (1-‖Z‖^2),Z) ∧
      D v.1.val = 3 - Real.sqrt (1-‖Z‖^2) ∧
      (∃ t : ℝ, 0 < t ∧ v.2.val = t • x ∧ ∃ s : ℝ, 0 < s ∧ (edge T ρ p).1 = s • x) ∧
      long D v.1 v.2.val = longitude Z (edge T ρ p) ∧
      (‖x‖ = l → longitude Z (edge T ρ p) = σ)
  exterior : ∀ p : Wall (k+1) q,
    (longitude (ρ • p.2.val) (edge T ρ p) ≤ σ ↔ ∃ x, ‖x‖ ≤ l ∧ p.1 = e.symm x) ∧
    (σ < longitude (ρ • p.2.val) (edge T ρ p) →
      N.a p ∈ range J.keep ∧ ∀ v, N.a p = j v → σ < long D v.1 v.2.val)
namespace LocalField
open CancelData
open scoped ContDiff
variable (r : DRound.Rounding) (e e' : Width) (δ : Radius)

/-- Include collars of both active faces. The flat part of the old plane
extends indefinitely in the coordinate model and is omitted here. -/
def patch : Set (Point k q) :=
  {p | 0 ≤ p.2.1 ∧ (-e.val ≤ P p ∨ (Y p ≤ 3 ∧ -e'.val ≤ Q δ p))}

end LocalField
end JointTopology.Cancellation
namespace JointTopology.Cancellation.FlowCollar
open HandleData Absorption CollarExit SmoothManifolds MapData ModelData
  TangentBundleData VectorFieldData MaximalFlowData Set Filter Topology
universe u
variable {d : ℕ} {Z : Type u} [TopologicalSpace Z]
  {S : Manifold (d+1) .euclidean Z} {D : Set Z} {h : Z → ℝ}
  {L : Closed.{u} d} {W : Body.{u} (d+1)}
local notation "ωs" => (⊤ : ℕ∞)

abbrev InSpace (S : Manifold (d+1) .euclidean Z) (X : Body.{u} (d+1))
    (g : X.X → Z) (x : X.X) :=
  MapData.ManifoldContDiffAt ωs X.smooth.smoothStructure.val S.smoothStructure.val g x

/-- A piece of a body realized in signed ambient coordinates. The chart
test uses germs of ambient maps with values locally on the retained side. -/
structure Region (S : Manifold (d+1) .euclidean Z) (R : Set Z) (W : Body.{u} (d+1)) where
  put : Z → W.X
  inj : InjOn put R
  cont : ContinuousOn put R
  test : ∀ (X : Body.{u} (d+1)) (f : X.X → W.X) (x : X.X) (z : Z),
    z ∈ R → f x = put z →
    (Germ X W f x ↔ ∃ g : X.X → Z, InSpace S X g x ∧
      ∀ᶠ y in 𝓝 x, g y ∈ R ∧ f y = put (g y))

/-- Parametrization of the zero section in the same ambient charts. -/
structure Ground (S : Manifold (d+1) .euclidean Z) (D : Set Z) (h : Z → ℝ)
    (L : Closed.{u} d) where
  i : L.X → Z
  inj : Function.Injective i
  image : range i = base D h
  push : ∀ (X : Body.{u} (d+1)) (f : X.X → L.X) x,
    BaseGerm (n := d+1) L X f x → InSpace S X (i ∘ f) x
  lift : ∀ (X : Body.{u} (d+1)) (g : X.X → Z) x,
    InSpace S X g x → (∀ᶠ y in 𝓝 x, g y ∈ base D h) →
    ∃ f : X.X → L.X, BaseGerm (n := d+1) L X f x ∧ i ∘ f =ᶠ[𝓝 x] g
def below (D : Set Z) (h : Z → ℝ) := {z | z ∈ D ∧ h z ≤ 0}

/-- Realization of the two domains in the signed ambient charts, before
choosing any flow or any time coordinates. -/
structure Realization (S : Manifold (d+1) .euclidean Z) (D : Set Z) (h : Z → ℝ)
    (L : Closed.{u} d) (W Y : Body.{u} (d+1)) where
  ground : Ground S D h L
  lower : Region S (below D h) W
  upper : Region S D Y
  lowerBoundary : ∀ z ∈ below D h, lower.put z ∈ boundary W.smooth ↔ h z = 0
  upperBoundary : ∀ z ∈ D, upper.put z ∈ boundary Y.smooth ↔ z ∈ frontier D
  old : W.X → Y.X
  inj : Function.Injective old
  same : ∀ z ∈ below D h, old (lower.put z) = upper.put z
  meet : ∀ z ∈ D, upper.put z ∈ range old → h z ≤ 0
  cover : ∀ y, y ∈ range old ∨ y ∈ upper.put '' added D h
  unchanged : ∀ (X : Body.{u} (d+1)) (f : X.X → W.X) x,
    f x ∉ lower.put '' base D h → (Germ X W f x ↔ Germ X Y (old ∘ f) x)
end JointTopology.Cancellation.FlowCollar
namespace JointTopology.Cancellation.FlowCollar
open HandleData CollarExit SmoothManifolds ModelData TangentBundleData VectorFieldData
  Set Filter Topology
open CancelData (Point Width Radius)
open scoped ContDiff
universe u
variable {d k q : ℕ} {Z : Type u} [TopologicalSpace Z]
  {S : Manifold (d+1) .euclidean Z} {D : Set Z} {h : Z → ℝ}
local notation "ℰ" => ModelData.Euclidean (d+1)
structure HeightAtlas [NeZero k] [NeZero q] (S : Manifold (d+1) .euclidean Z)
    (D : Set Z) (h : Z → ℝ) (r : DRound.Rounding) (w w' : Width) (δ : Radius) where
  decode : ℰ ≃L[ℝ] Point k q
  e : Z → ModelData.ModelChart (d+1) .euclidean Z
  valid : ∀ i, e i ∈ S.smoothStructure.val
  covers : ∀ i, i ∈ (e i).source
  main : Z → Bool
  same : ∀ i j, main i = true → main j = true → e i = e j
  height : ∀ i x, x ∈ (e i).source → h x = (decode (e i x).val).2.1
  model : ∀ i x, x ∈ (e i).source → main i = true →
    (x ∈ D ↔ decode (e i x).val ∈ CancelData.secondRegion r w w' δ)
  flat : ∀ i x, x ∈ (e i).source → main i = false → (x ∈ D ↔ h x ≤ 0)
  U : Set (Point k q)
  opened : IsOpen U
  contains : LocalField.patch w w' δ ⊆ U
  apart : ∀ i j x, x ∈ (e i).source → x ∈ (e j).source →
    main i = true → main j = false → decode (e i x).val ∉ U
  vertical : ∀ i j x, x ∈ (e i).source → x ∈ (e j).source →
    (main i = false ∨ main j = false) →
    ∃ γ : ℝ → Z, ContinuousAt γ 0 ∧ γ 0 = x ∧
      HasDerivAt (fun t => (e i (γ t)).val) (decode.symm (0,1,0)) 0 ∧
      HasDerivAt (fun t => (e j (γ t)).val) (decode.symm (0,1,0)) 0
end JointTopology.Cancellation.FlowCollar

namespace JointTopology.Cancellation
open HandleData SurgeryData FramedFilling FlowCollar Set Filter Topology
universe u

structure SignedModel {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
    {C : Cobordism A L} {D : Cobordism A M} {a : Framing L k (q+1)}
    {N : Framing M (k+1) q} (S : Step C.outgoing D.outgoing a)
    (p : Prepared S.endMap N) where
  Z : Type u
  [top : TopologicalSpace Z]
  S₀ : Manifold (d+1) .euclidean Z
  h : Z → ℝ
  D₁ : Set Z
  D₂ : Set Z
  sub : D₁ ⊆ D₂
  below_eq : below D₁ h = below D₂ h
  atlas : HeightAtlas (k := k) (q := q) S₀ D₂ h p.r p.w p.w' p.δ
  compact : IsCompact (CollarExit.added D₂ h)
  R₁ : Realization S₀ D₁ h L C.W D.W
  ground : ∀ x, R₁.lower.put (R₁.ground.i x) = C.outgoing.map x
  outgoing : R₁.upper.put '' (CollarExit.added D₁ h ∩ frontier D₁) = range D.outgoing.map
  incoming : ∀ x, R₁.old =ᶠ[𝓝 (C.incoming.map x)] S.glue.old
  embedding : IsOpenEmbedding (D₁.restrict R₁.upper.put)
  flat : ∀ j x, x ∈ (atlas.e j).source → atlas.main j = false → (x ∈ D₁ ↔ h x ≤ 0)
  i : Z
  main : atlas.main i = true
  first : ∀ z ∈ (atlas.e i).source,
    z ∈ D₁ ↔ atlas.decode (atlas.e i z).val ∈ CancelData.firstRegion p.r p.w
  diff : D₂ \ D₁ ⊆ (atlas.e i).source
  patch : LocalField.patch p.w p.w' p.δ ⊆
    (fun z => atlas.decode (atlas.e i z).val) '' (atlas.e i).source
  slices : ∀ z : V q, ‖z‖^2 ≤ p.δ.val^2 + p.w'.val →
    ∀ y ∈ CancelData.B (k := k) p.r p.w z,
      (y.1,y.2,z) ∈ (fun x => atlas.decode (atlas.e i x).val) '' (atlas.e i).source
  wall : ∀ v : Wall (k+1) q, ∃ z ∈ D₁ ∩ (atlas.e i).source,
    atlas.decode (atlas.e i z).val =
      ((edge p.T p.δ.val v).1,(edge p.T p.δ.val v).2,p.δ.val • v.2.val) ∧
    R₁.upper.put z = D.outgoing.map (N.a v)

attribute [instance] SignedModel.top

def signedModelType : Prop :=
  ∀ {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
    {C : Cobordism A L} {D : Cobordism A M} {a : Framing L k (q+1)}
    {N : Framing M (k+1) q} (_ : Collared C) (S : Step C.outgoing D.outgoing a),
    S.glue.old ∘ C.incoming.map = D.incoming.map →
    ∀ p : Prepared S.endMap N, Nonempty (SignedModel S p)

end JointTopology.Cancellation
