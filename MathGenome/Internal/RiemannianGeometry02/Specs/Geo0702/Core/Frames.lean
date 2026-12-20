import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.AssociatedBundle
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.OrthogonalGroup
import Mathlib.LinearAlgebra.Orientation

set_option autoImplicit false
open scoped Matrix
noncomputable section

namespace Geo0702.FrameData

open Set Bundle
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.BundleData SmoothManifolds.BundleMetricData SmoothManifolds.LieBracketData
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.PrincipalGluing

universe u v w
variable {V : Type w} [AddCommGroup V] [Module ℝ V]

/-- A frame is a linear isometry for the specified bilinear form on the fiber. -/
def MetricFrame {r : ℕ} (g : LinearMap.BilinForm ℝ V) :=
  {e : Euclidean r ≃ₗ[ℝ] V // ∀ x y, g (e x) (e y) = dotProduct x y}

/-- The underlying ordered basis of a frame. -/
def frameBasis {r : ℕ} (e : Euclidean r ≃ₗ[ℝ] V) : Module.Basis (Fin r) ℝ V :=
  (Pi.basisFun ℝ (Fin r)).map e

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

abbrev FrameTotal (g : SmoothFiberMetric B) := (p : M) × MetricFrame (r := r) (g.form p)

/-- A smooth choice of orientations, given by its locally positive ordered frames. -/
structure BundleOrientation (B : SmoothVectorBundle S r ι E) where
  fiber : ∀ p, Orientation ℝ (E p) (Fin r)
  local_positive : ∀ p : M, ∃ (U : Set M) (hU : IsOpen U) (_ : p ∈ U)
    (b : LocalFrame B U hU), ∀ x : U, (b.basis x).orientation = fiber x.val

/-- A positive frame for the given orientation. -/
def IsPositiveFrame {g : SmoothFiberMetric B} (o : BundleOrientation B) (p : FrameTotal g) : Prop :=
  (frameBasis p.2.val).orientation = o.fiber p.1

end Geo0702.FrameData

namespace Specs.Geo0702.Core.Frames

open Set Bundle
open Geo0702.FrameData
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.BundleData SmoothManifolds.BundleMetricData SmoothManifolds.LieBracketData
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.PrincipalGluing
open Specs.Geo0702.Core.OrthogonalGroup (Mat O SO dim CayleyGroupAtlas)

universe u v w

abbrev MetricFrameType := type_of% @MetricFrame
def metricFrameValue : MetricFrameType := @MetricFrame
abbrev frameBasisType := type_of% @frameBasis
def frameBasisValue : frameBasisType := @frameBasis
abbrev FrameTotalType := type_of% @FrameTotal
def frameTotalValue : FrameTotalType := @FrameTotal
abbrev BundleOrientationType := type_of% @BundleOrientation
def bundleOrientationValue : BundleOrientationType := @BundleOrientation
abbrev IsPositiveFrameType := type_of% @IsPositiveFrame
def isPositiveFrameValue : IsPositiveFrameType := @IsPositiveFrame

/-- Positive definite pairings admit a metric frame, including the empty basis. -/
def metricFrameExistsType : Prop :=
  ∀ {r : ℕ} {V : Type w} [AddCommGroup V] [Module ℝ V]
    (g : LinearMap.BilinForm ℝ V) (_b : Module.Basis (Fin r) ℝ V),
    (∀ x y, g x y = g y x) → (∀ x ≠ 0, 0 < g x x) → Nonempty (MetricFrame (r := r) g)

/-- Two arbitrary frames differ by an invertible basis change, which commutes
with transport and conjugates the matrices of endomorphisms of a fiber. -/
def changeInitialFrameType : Prop :=
  ∀ {r : ℕ} {V W : Type w} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e f : Euclidean r ≃ₗ[ℝ] V),
    ∃! A : Euclidean r ≃ₗ[ℝ] Euclidean r, f = A.trans e ∧
      (∀ T : V ≃ₗ[ℝ] W, f.trans T = A.trans (e.trans T)) ∧
      ∀ T : V ≃ₗ[ℝ] V,
        (f.trans T).trans f.symm =
          (A.trans ((e.trans T).trans e.symm)).trans A.symm

/-- The orthogonal matrix changing one metric frame into another is unique. -/
def orthogonalChangeType : Prop :=
  ∀ {r : ℕ} {V : Type w} [AddCommGroup V] [Module ℝ V]
    {g : LinearMap.BilinForm ℝ V} (e f : MetricFrame (r := r) g),
    ∃! A : O r, ∀ z, f.val z = e.val ((A : Mat r) *ᵥ z)

/-- Orthonormalization in any given smooth local frame. Positivity of the
determinant keeps its orientation. -/
def localOrthonormalFrameType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    (g : SmoothFiberMetric B) {U : Set M} {hU : IsOpen U} (b : LocalFrame B U hU),
    ∃ e : LocalFrame B U hU, ∀ x : U,
      (∀ i j, g.form x.val (e.basis x i) (e.basis x j) = if i = j then 1 else 0) ∧
      (e.basis x).orientation = (b.basis x).orientation

section Realization

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

/-- A principal bundle presented by its actual frames and right matrix action. -/
structure FramePrincipal {G : Type u} [Group G] [TopologicalSpace G]
    (A : G → Mat r) (g : SmoothFiberMetric B) (carrier : FrameTotal g → Prop)
    (L : SmoothManifold (dim r) .euclidean G) (H : LieGroupStructure L) where
  topology : TopologicalSpace {p : FrameTotal g // carrier p}
  bundle : @SmoothPrincipalBundle M G _ _ _ n (dim r) a S L H
    {p : FrameTotal g // carrier p} topology
  projection : ∀ p, bundle.proj p = p.val.1
  action : ∀ p h z,
    let eqBase := (projection (bundle.action.act p h)).symm.trans
      ((bundle.proj_act p h).trans (projection p))
    cast (congrArg E eqBase) ((bundle.action.act p h).val.2.val z) =
      p.val.2.val (A h *ᵥ z)
  local_frames : ∀ c ∈ bundle.charts,
    ∃ b : LocalFrame B c.baseSet c.isOpen_baseSet, ∀ x z,
      HEq ((c.section x).val.2.val z) ((b.basis x).equivFun.symm z)

/-- Evaluation on the standard representation, with the quotient's actual
topology and the original bundle's smooth structure. Its local coordinate
map is the smooth linear synthesis determined by the frame at identity. -/
structure AssociatedEvaluation {G P : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace P] (C : PrincipalBundle G M P)
    (eval : (p : P) → Euclidean r → E (C.proj p)) (A : G → Mat r) where
  representation : ContinuousRepresentation G (ULift.{u} (Euclidean r))
  representation_apply : ∀ h z, (representation.rep h z).down = A h *ᵥ z.down
  evaluation : AssociatedTotal C representation.rep ≃ₜ TotalSpace (Euclidean r) E
  evaluation_mk : ∀ p z, evaluation (associatedMk C representation.rep p ⟨z⟩) =
    ⟨C.proj p, eval p z⟩

/-- Both smooth frame groups use the lifted Cayley models, and the oriented
bundle embeds as precisely the positive frames of the orthogonal bundle. -/
def smoothFrameBundlesType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    (g : SmoothFiberMetric B)
    (Oatlas : CayleyGroupAtlas r (Matrix.orthogonalGroup (Fin r) ℝ))
    (SOatlas : CayleyGroupAtlas r (Matrix.specialOrthogonalGroup (Fin r) ℝ)),
    ∃ (L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r)))
      (H : LieGroupStructure L)
      (F : FramePrincipal (fun h : ULift.{u} (O r) => (h.down : Mat r)) g (fun _ => True) L H),
      letI := F.topology
      IsSmoothMap L Oatlas.manifold ULift.down ∧ IsSmoothMap Oatlas.manifold L ULift.up ∧
      Nonempty (AssociatedEvaluation F.bundle.toPrincipalBundle
        (fun p z => (F.projection p).symm ▸ p.val.2.val z) (fun h => (h.down : Mat r))) ∧
      ∀ o : BundleOrientation B,
        ∃ (L₀ : SmoothManifold (dim r) .euclidean (ULift.{u} (SO r)))
          (H₀ : LieGroupStructure L₀)
          (F₀ : FramePrincipal (fun h : ULift.{u} (SO r) => (h.down : Mat r))
            g (IsPositiveFrame o) L₀ H₀),
          letI := F₀.topology
          IsSmoothMap L₀ SOatlas.manifold ULift.down ∧
          IsSmoothMap SOatlas.manifold L₀ ULift.up ∧
          IsSmoothMap F₀.bundle.totalManifold F.bundle.totalManifold
            (fun p => ⟨p.val, trivial⟩) ∧
          Nonempty (AssociatedEvaluation F₀.bundle.toPrincipalBundle
            (fun p z => (F₀.projection p).symm ▸ p.val.2.val z) (fun h => (h.down : Mat r)))

/-- The fibers of the topological frame bundle of a pullback are the
isometric frames of the pulled back vector spaces, with the pulled back
orientation predicate when one is specified. -/
abbrev PulledFrames {N : Type u} (g : SmoothFiberMetric B)
    (carrier : FrameTotal g → Prop) (f : N → M) :=
  (x : N) × {p : MetricFrame (r := r) (g.form (f x)) // carrier ⟨f x, p⟩}

/-- Pullback over any continuous map, in particular from the CW model,
preserves the frame bundle, its projection, and its action. -/
def pullbackFramesType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    (g : SmoothFiberMetric B) {G : Type u} [Group G] [TopologicalSpace G]
    {L : SmoothManifold (dim r) .euclidean G} {H : LieGroupStructure L}
    {A : G → Mat r} {carrier : FrameTotal g → Prop} (F : FramePrincipal A g carrier L H)
    (f : N → M) (hf : Continuous f),
    letI := F.topology
    let C := pullback F.bundle.toPrincipalBundle f hf
    ∃ (t : TopologicalSpace (PulledFrames g carrier f)),
      letI := t
      ∃ (D : PrincipalBundle G N (PulledFrames g carrier f)) (e : PrincipalIso C D),
        (∀ p, D.proj p = p.1) ∧
        (∀ p z, HEq ((e.toHomeomorph p).2.val.val z) (p.val.2.val.2.val z)) ∧
        ∀ p h z, HEq ((D.action.act p h).2.val.val z) (p.2.val.val (A h *ᵥ z))

end Realization
end Specs.Geo0702.Core.Frames
