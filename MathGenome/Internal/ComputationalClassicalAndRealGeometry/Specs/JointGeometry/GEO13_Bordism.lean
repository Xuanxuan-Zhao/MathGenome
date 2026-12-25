import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Smooth
import Mathlib.Data.Fin.Tuple.Basic

/-! Geometric, unoriented bordism in a fixed nonnegative dimension. -/

namespace Specs.JointGeometry.GEO13_Bordism

open _root_.JointGeometry.Smooth
open _root_.SmoothManifolds (ModelKind)

universe u

/-- One closed manifold, with a carrier coded by subsets of a countable basis.
The topology on the code is part of the data. -/
structure ClosedPiece (d : ℕ) where
  points : Set (Set ℕ)
  topology : TopologicalSpace points
  kind : ModelKind
  atlas : @Manifold d kind points topology
  closed : @IsClosedManifold d kind points topology atlas

/-- A small type of representatives. All summands have the same dimension. -/
structure Representative (d : ℕ) where
  count : ℕ
  piece : Fin count → ClosedPiece d

def representativeType := ℕ → Type
def representativeValue : representativeType := Representative

private structure ManifoldPiece where
  Carrier : Type u
  topology : TopologicalSpace Carrier
  dim : ℕ
  kind : ModelKind
  atlas : @Manifold dim kind Carrier topology

private def fromPieces (n : ℕ) (P : Fin n → ManifoldPiece.{u}) : FiniteManifold.{u} where
  count := n
  Piece i := (P i).Carrier
  topology i := (P i).topology
  dim i := (P i).dim
  kind i := (P i).kind
  atlas i := (P i).atlas

private def getPiece (A : FiniteManifold.{u}) (i : Fin A.count) :
    ManifoldPiece.{u} :=
  ⟨A.Piece i, A.topology i, A.dim i, A.kind i, A.atlas i⟩

private def ClosedPiece.toPiece {d : ℕ} (P : ClosedPiece d) : ManifoldPiece :=
  ⟨P.points, P.topology, d, P.kind, P.atlas⟩

/-- Forget the coding while retaining the disjoint-union smooth structure. -/
def Representative.manifold {d : ℕ} (A : Representative d) : FiniteManifold :=
  fromPieces A.count (fun i => (A.piece i).toPiece)

def manifoldType := {d : ℕ} → Representative d → FiniteManifold.{0}
def manifoldValue : manifoldType := @Representative.manifold

/-- A single ordinary manifold, viewed in the common finite-union interface. -/
def onePiece {d : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    (S : Manifold d a X) : FiniteManifold.{u} :=
  fromPieces 1 fun _ => ⟨X, inferInstance, d, a, S⟩

/-- This finite union carries the topology and smooth structure of its open summands. -/
def disjointUnion (A B : FiniteManifold.{u}) : FiniteManifold.{u} :=
  fromPieces (A.count + B.count) (Fin.addCases (getPiece A) (getPiece B))

def onePieceType := {d : ℕ} → {a : ModelKind} → {X : Type u} →
  [TopologicalSpace X] → Manifold d a X → FiniteManifold.{u}
def onePieceValue : onePieceType.{u} := @onePiece

def disjointUnionType := FiniteManifold.{u} → FiniteManifold.{u} → FiniteManifold.{u}
def disjointUnionValue : disjointUnionType.{u} := disjointUnion

/-- One compact smooth bordism, with its full intrinsic boundary equipped
with the induced atlas and identified with the disjoint union of the ends. -/
def HasBordism (d : ℕ) (A B : FiniteManifold.{u}) : Prop :=
  ∃ (W : Type u) (t : TopologicalSpace W) (k : ModelKind)
    (S : @Manifold (d + 1) k W t),
    letI : TopologicalSpace W := t
    CompactSpace W ∧
      ∃ T : Manifold d .euclidean (boundary S),
        IsSmoothMap T S Subtype.val ∧
        HasInducedBoundaryCharts (d + 1) S T ∧
        Nonempty ((onePiece T).Diffeomorph (disjointUnion A B))

def hasBordismType := ℕ → FiniteManifold.{u} → FiniteManifold.{u} → Prop
def hasBordismValue : hasBordismType.{u} := HasBordism

def bordantType := {d : ℕ} → Representative d → Representative d → Prop
def bordantValue : bordantType := fun {d} A B => HasBordism d A.manifold B.manifold

def emptyType := (d : ℕ) → Representative d
def emptyValue : emptyType := fun _ => ⟨0, fun i => i.elim0⟩

def sumType := {d : ℕ} → Representative d → Representative d → Representative d
def sumValue : sumType := fun A B => ⟨A.count + B.count, Fin.addCases A.piece B.piece⟩

def manifoldClosedType : Prop :=
  ∀ {d : ℕ} (A : Representative d), A.manifold.IsClosed

def sumManifoldType : Prop :=
  ∀ {d : ℕ} (A B : Representative d),
    (sumValue A B).manifold = disjointUnion A.manifold B.manifold

def emptyManifoldType : Prop :=
  ∀ d, IsEmpty (emptyValue d).manifold.Carrier

def representsType : Prop :=
  ∀ {d : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold d k M), IsClosedManifold S →
      ∃ A : Representative d, Nonempty ((onePiece S).Diffeomorph A.manifold)

/-- Every coded representative is the disjoint union of open smooth summands
in an ordinary closed manifold of the specified dimension. -/
def realizeType : Prop :=
  ∀ {d : ℕ} (A : Representative d),
    ∃ T : Manifold d .euclidean A.manifold.Carrier,
      IsClosedManifold T ∧ Nonempty (A.manifold.Diffeomorph (onePiece T))

end Specs.JointGeometry.GEO13_Bordism
