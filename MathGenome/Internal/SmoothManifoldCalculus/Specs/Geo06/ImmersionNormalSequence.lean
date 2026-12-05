import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ImmersionNormalBundle
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.EmbeddedSubmanifoldSlices

/-! The tangent and normal sequence and its identification over the embedded image,
GEO-06 D02.01. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace Specs.Geo06.ImmersionNormalSequence

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ConstantRankData _root_.SmoothManifolds.QuotientData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.ProductData
open Bundle
open Specs.Geo06.EmbeddedSubmanifoldSlices (asMixed)
open Specs.Geo06.IntrinsicBoundary (mixedIntrinsicBoundaryValue)
open Specs.Geo06.ManifoldMapClasses (IsImmersionValue IsSmoothEmbeddingValue
  IsSmoothlyEmbeddedInclusionValue)
open Specs.Geo06.TangentDifferential (differentialValue)

universe u

abbrev Boundaryless {m : ℕ} {a : ModelKind} {P : Type u} [TopologicalSpace P]
    (T : SmoothManifold m a P) : Prop :=
  mixedIntrinsicBoundaryValue (asMixed T.smoothStructure.val) = ∅

section Fibers

variable {m n : ℕ} {a b : ModelKind} {P M : Type u}
  [TopologicalSpace P] [TopologicalSpace M]
  {T : SmoothManifold m a P} {S : SmoothManifold n b M} {i : P → M}

abbrev normalImage (B : NormalBundle T S i) (p : P) :
    Submodule ℝ (TangentSpace S (i p)) :=
  LinearMap.range (B.differential p)

/-- The actual quotient fiber by the image of the tangent differential. -/
abbrev NormalFiber (B : NormalBundle T S i) (p : P) :=
  QuotientFiber (E := fun x : P => TangentSpace S (i x)) (normalImage B) p

abbrev normalProjection (B : NormalBundle T S i) (p : P) :=
  @quotientProjection P (fun x : P => TangentSpace S (i x))
    (fun _ => inferInstance) (fun _ => inferInstance) (normalImage B) p

abbrev NormalTotal (B : NormalBundle T S i) :=
  TotalSpace (Euclidean (n - m)) (NormalFiber B)

abbrev normalTopology (B : NormalBundle T S i) : TopologicalSpace (NormalTotal B) :=
  letI := B.ambientRealization.space.topology
  letI := B.pullback.space.topology
  B.quotient.topology

abbrev normalManifold (B : NormalBundle T S i) :
    @SmoothManifold (m + (n - m)) (productKind m a (n - m) .euclidean)
      (NormalTotal B) (normalTopology B) :=
  letI := B.ambientRealization.space.topology
  letI := B.pullback.space.topology
  letI := normalTopology B
  B.quotient.bundle.totalManifold

end Fibers

/-- The actual tangent differential and the canonical quotient projection are
smooth maps of bundles over the source, and their sequence is exact on each fiber. -/
def tangent_normal_exactType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {P M : Type u}
    [TopologicalSpace P] [TopologicalSpace M]
    (T : SmoothManifold m a P) (S : SmoothManifold n b M) (i : P → M),
    Boundaryless T → Boundaryless S →
    ∀ (hi : IsSmoothMap T S i),
    IsImmersionValue T.smoothStructure.val S.smoothStructure.val i →
    ∃ B : NormalBundle T S i,
      letI := B.ambientRealization.space.topology
      letI := B.sourceRealization.space.topology
      letI := B.pullback.space.topology
      letI := B.quotient.topology
      (∀ p, B.differential p = differentialValue T S i hi p) ∧
      IsSmoothSubbundle B.pullback.space.bundle m (fun p => LinearMap.range (B.differential p)) ∧
      IsSmoothMap B.sourceRealization.space.bundle.totalManifold
        B.pullback.space.bundle.totalManifold (fun q => ⟨q.proj, B.differential q.proj q.snd⟩) ∧
      IsSmoothMap B.pullback.space.bundle.totalManifold B.quotient.bundle.totalManifold
        (fun q => ⟨q.proj, normalProjection B q.proj q.snd⟩) ∧
      ∀ p, Function.Injective (B.differential p) ∧
        LinearMap.range (B.differential p) =
          LinearMap.ker (normalProjection B p) ∧
        Function.Surjective (normalProjection B p)

/-- The natural factorization of a function through its actual range. -/
abbrev rangeLift {P M : Type u} (i : P → M) (p : P) : Set.range i :=
  ⟨i p, ⟨p, rfl⟩⟩

/-- For an embedding the normal quotient is the normal quotient of the actual
embedded image. Both identifications are smooth in both directions. The fiber
map sends the class of an ambient tangent vector to the class of the same vector
modulo the image of the tangent differential of the subtype inclusion. -/
def embedded_image_normalType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {P M : Type u}
    [TopologicalSpace P] [TopologicalSpace M]
    (T : SmoothManifold m a P) (S : SmoothManifold n b M) (i : P → M),
    Boundaryless T → Boundaryless S →
    ∀ (_hi : IsSmoothEmbeddingValue T S i) (B : NormalBundle T S i),
    ∃ R : SmoothManifold m a (Set.range i),
      Boundaryless R ∧ IsSmoothlyEmbeddedInclusionValue R S ∧
      (∃ d : Diffeomorph T.smoothStructure.val R.smoothStructure.val, ∀ p, d.toEquiv p = rangeLift i p) ∧
      ∃ C : NormalBundle R S (Subtype.val : Set.range i → M),
        letI := normalTopology B
        letI := normalTopology C
        ∃ e : ∀ p, NormalFiber B p ≃ₗ[ℝ] NormalFiber C (rangeLift i p),
          (∀ p v, e p (normalProjection B p v) =
            normalProjection C (rangeLift i p) v) ∧
          ∃ D : Diffeomorph (normalManifold B).smoothStructure.val
              (normalManifold C).smoothStructure.val,
            ∀ q : NormalTotal B, D.toEquiv q =
              (⟨rangeLift i q.proj, e q.proj q.snd⟩ : NormalTotal C)

end Specs.Geo06.ImmersionNormalSequence
