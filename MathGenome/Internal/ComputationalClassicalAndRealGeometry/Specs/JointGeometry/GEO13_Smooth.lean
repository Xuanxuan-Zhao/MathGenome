import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch04.EuclideanTubular
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.BundleGluing
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Tangent.Bundle
import Mathlib.Topology.Compactness.Compact

/-! Ordinary smooth geometry for GEO-13, using ambient extensions at half-space
faces and ordinary topological compactness over the actual real numbers. -/

namespace JointGeometry.Smooth

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData (Euclidean ModelChart)
open _root_.SmoothManifolds.AtlasData (SmoothManifold)
open _root_.SmoothManifolds.MapData (ManifoldSmoothAt)
open _root_.SmoothManifolds.BoundaryData (intrinsicBoundary IsFaceRestriction)
open _root_.SmoothManifolds.EmbeddedData (euclideanChart)
open _root_.SmoothManifolds.TangentData (TangentSpace)
open _root_.SmoothManifolds.DifferentialData (IsDifferential IsChartCoordinates)
open _root_.SmoothManifolds.FiniteRegularityData (chartDerivative)
open _root_.SmoothManifolds.EuclideanTubularData (dotOrthogonal)
open scoped Topology

universe u v

abbrev Manifold := @SmoothManifold
abbrev IsSmoothMap := @SmoothManifolds.MapData.IsSmoothMap

abbrev Diffeomorph {n m : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold n a M) (T : Manifold m b N) :=
  SmoothManifolds.MapData.Diffeomorph S.smoothStructure.val T.smoothStructure.val

abbrev boundary := @intrinsicBoundary

def IsClosedManifold {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) : Prop :=
  CompactSpace M ∧ boundary S = ∅

abbrev Tangent := @TangentSpace
abbrev TangentBundle := @SmoothManifolds.TangentBundleData.TangentBundleStructure
abbrev VectorBundle := @SmoothManifolds.BundleData.SmoothVectorBundle
abbrev IsSmoothEmbedding := @SmoothManifolds.MapClassData.IsSmoothEmbedding

/-- The derivative image in standard ambient coordinates. The source tangent
space is full, including at points of the intrinsic boundary. -/
noncomputable def ambientTangent {n q : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] (S : Manifold n a M) (j : M → Euclidean q)
    (p : M) : Submodule ℝ (Euclidean q) :=
  LinearMap.range (chartDerivative
    (Classical.choose (S.smoothStructure.property.1.1 p)) (euclideanChart q) j p).toLinearMap

/-- Orthogonal complement with respect to the standard real dot product. -/
noncomputable def normalFiber {n q : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] (S : Manifold n a M) (j : M → Euclidean q)
    (p : M) : Submodule ℝ (Euclidean q) :=
  dotOrthogonal (ambientTangent S j p)

/-- In positive dimension, the induced boundary structure contains the
nonempty face restrictions of the original charts. In dimension zero the
boundary has no points. -/
def HasInducedBoundaryCharts {a : ModelKind} {M : Type u} [TopologicalSpace M] :
    (n : ℕ) → (S : Manifold n a M) → Manifold (n - 1) .euclidean (boundary S) → Prop
  | 0, _, _ => True
  | _ + 1, S, B =>
    ∀ c ∈ S.smoothStructure.val,
      Nonempty {p : boundary S // p.val ∈ c.source} →
      ∃ b ∈ B.smoothStructure.val, IsFaceRestriction S c b

/-- A finite disjoint union, with independent dimensions and model kinds on
its summands. Individual summands may be disconnected or empty. -/
structure FiniteManifold where
  count : ℕ
  Piece : Fin count → Type u
  topology : (i : Fin count) → TopologicalSpace (Piece i)
  dim : Fin count → ℕ
  kind : Fin count → ModelKind
  atlas : (i : Fin count) → @Manifold (dim i) (kind i) (Piece i) (topology i)

attribute [instance] FiniteManifold.topology

abbrev FiniteManifold.Carrier (A : FiniteManifold.{u}) := Σ i, A.Piece i

def FiniteManifold.boundary (A : FiniteManifold.{u}) : Set A.Carrier :=
  {p | p.2 ∈ JointGeometry.Smooth.boundary (A.atlas p.1)}

def FiniteManifold.IsClosed (A : FiniteManifold.{u}) : Prop :=
  CompactSpace A.Carrier ∧ A.boundary = ∅

/-- Locally land in one open summand of the target and be smooth there.
The target summand can vary on different parts of the same source summand. -/
def FiniteManifold.IsSmoothMap (A : FiniteManifold.{u}) (B : FiniteManifold.{v})
    (f : A.Carrier → B.Carrier) : Prop :=
  ∀ i (x : A.Piece i), ∃ (j : Fin B.count) (g : A.Piece i → B.Piece j),
    ManifoldSmoothAt (A.atlas i).smoothStructure.val (B.atlas j).smoothStructure.val g x ∧
    (fun y => f ⟨i, y⟩) =ᶠ[𝓝 x] (fun y => ⟨j, g y⟩)

structure FiniteManifold.Diffeomorph (A : FiniteManifold.{u}) (B : FiniteManifold.{v}) where
  toEquiv : A.Carrier ≃ B.Carrier
  smooth_toFun : A.IsSmoothMap B toEquiv
  smooth_invFun : B.IsSmoothMap A toEquiv.symm

end JointGeometry.Smooth

namespace Specs.JointGeometry.GEO13_Smooth

open _root_.JointGeometry.Smooth
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData (Euclidean)
open _root_.SmoothManifolds.BoundaryData (IsFaceRestriction)
open _root_.SmoothManifolds.EmbeddedData (euclideanChart)
open _root_.SmoothManifolds.DifferentialData (IsDifferential IsChartCoordinates)

universe u v

def closedManifoldType := (n : ℕ) → (a : ModelKind) → (M : Type u) →
  [TopologicalSpace M] → Type u

def closedManifoldValue : closedManifoldType.{u} :=
  fun n a M _ => {S : Manifold n a M // CompactSpace M ∧ boundary S = ∅}

def boundaryAtlasExistsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] (S : Manifold (n+1) a M),
    ∃ B : Manifold n .euclidean (boundary S),
      IsSmoothMap B S Subtype.val ∧
      ∀ c ∈ S.smoothStructure.val,
        Nonempty {p : boundary S // p.val ∈ c.source} →
        ∃ b ∈ B.smoothStructure.val, IsFaceRestriction S c b

/-- Boundary of every ordinary manifold, including dimension zero. For positive
dimension the face restrictions specify the induced atlas. -/
def inducedBoundaryExistsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] (S : Manifold n a M),
    ∃ B : Manifold (n - 1) .euclidean (boundary S),
      IsSmoothMap B S Subtype.val ∧ HasInducedBoundaryCharts n S B

def boundaryZeroType : Prop :=
  ∀ {a : ModelKind} {M : Type u} [TopologicalSpace M] (S : Manifold 0 a M), boundary S = ∅

def boundaryCompactType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : Manifold n a M), CompactSpace (boundary S)

def closedEuclideanType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M), IsClosedManifold S →
    ∃ E : Manifold n .euclidean M, ∃ e : Diffeomorph S E, e.toEquiv = Equiv.refl M

def euclideanAtlasExistsType : Prop :=
  ∀ q, ∃ T : Manifold q .euclidean (Euclidean q), euclideanChart q ∈ T.smoothStructure.val

def tangentBundleExistsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] (S : Manifold n a M),
    Nonempty (TangentBundle S)

def ambientTangentEqDifferentialType : Prop :=
  ∀ {n q : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
    (S : Manifold n a M) (T : Manifold q .euclidean (Euclidean q))
    (_hT : euclideanChart q ∈ T.smoothStructure.val)
    (j : M → Euclidean q), IsSmoothMap S T j → ∀ (p : M)
    (L : Tangent S p →ₗ[ℝ] Tangent T (j p))
    (F : Tangent T (j p) ≃ₗ[ℝ] Euclidean q),
      IsDifferential S T j p L → IsChartCoordinates T (j p) (euclideanChart q) F →
      ambientTangent S j p = LinearMap.range (F.toLinearMap.comp L)

def finiteManifoldCompactType : Prop :=
  ∀ A : FiniteManifold.{u}, CompactSpace A.Carrier ↔ ∀ i, CompactSpace (A.Piece i)

def finiteManifoldClosedType : Prop :=
  ∀ A : FiniteManifold.{u}, A.IsClosed ↔ ∀ i, IsClosedManifold (A.atlas i)

def finiteBoundaryCompactType : Prop :=
  ∀ A : FiniteManifold.{u}, CompactSpace A.Carrier → CompactSpace A.boundary

def finiteSmoothContinuousType : Prop :=
  ∀ (A : FiniteManifold.{u}) (B : FiniteManifold.{v})
    (f : A.Carrier → B.Carrier), A.IsSmoothMap B f → Continuous f

end Specs.JointGeometry.GEO13_Smooth
