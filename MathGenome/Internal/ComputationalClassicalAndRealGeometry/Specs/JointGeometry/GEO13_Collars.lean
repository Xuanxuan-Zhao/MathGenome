import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Smooth
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CollarDouble
import Mathlib.Topology.UnitInterval

namespace JointGeometry.Collars

open Set Topology JointGeometry.Smooth
open SmoothManifolds (ModelKind)
open SmoothManifolds.CollarData (SmoothCollar)
open Specs.Geo06.CollarDouble (Double copy)

universe u

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M}

/-- The open image of the signed boundary product in the double. -/
abbrev collarImage (c : SmoothCollar S) : Set (Double S) :=
  copy S true '' c.neighborhood ∪ copy S false '' c.neighborhood

/-- One half of the double together with the signed collar across its boundary. -/
def enlargedHalf (c : SmoothCollar S) (s : Bool) : Set (Double S) :=
  range (copy S s) ∪ collarImage c

/-- A deformation from the identity to a map into a subspace, fixing that
subspace pointwise throughout. Both sets carry their subspace topologies. -/
structure StrongDeformationRetract {X : Type u} [TopologicalSpace X]
    (A U : Set X) : Prop where
  subset : A ⊆ U
  deformation : ∃ H : unitInterval × U → U, Continuous H ∧
    (∀ x : U, H (0, x) = x) ∧
    (∀ x : U, (H (1, x)).val ∈ A) ∧
    (∀ (t : unitInterval) (x : U), x.val ∈ A → H (t, x) = x)

end JointGeometry.Collars

namespace Specs.JointGeometry.GEO13_Collars

open Set Topology
open _root_.JointGeometry.Smooth _root_.JointGeometry.Collars
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.CollarData (SmoothCollar timeZero)
open Specs.Geo06.CollarDouble

universe u

def collarExistsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : Manifold n a M), ∃ B : Manifold (n - 1) .euclidean (boundary S),
    IsSmoothMap B S Subtype.val ∧
    HasInducedBoundaryCharts n S B ∧ Nonempty (SmoothCollar S)

def smoothDoubleExistsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : Manifold n a M),
    ∃ (c : SmoothCollar S) (j : SignedCollar c) (T : Manifold n .euclidean (Double S)),
      IsClosedManifold T ∧ IsDoubleAtlas j T ∧
      (∀ s, IsClosedEmbedding (copy S s)) ∧
      range (copy S true) ∪ range (copy S false) = univ ∧
      range (copy S true) ∩ range (copy S false) = seam S ∧
      (∀ x, reflect S (j.toHomeomorph x).val =
        (j.toHomeomorph (x.1, reflectTime x.2)).val)

def signedCollarSeamType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n a M} {c : SmoothCollar S} (j : SignedCollar c),
    (∀ q t, (j.toHomeomorph (q, t)).val ∈ seam S ↔ t.val = 0) ∧
    ∃ e : (boundary S) ≃ₜ (seam S), ∀ q,
      (e q).val = (j.toHomeomorph (q, signedTime true timeZero)).val

def collarOpenCoverType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n a M} {c : SmoothCollar S} (_j : SignedCollar c),
    (∀ s, IsOpen (enlargedHalf c s)) ∧
    enlargedHalf c true ∪ enlargedHalf c false = univ ∧
    enlargedHalf c true ∩ enlargedHalf c false = collarImage c ∧
    (∀ s, StrongDeformationRetract (range (copy S s)) (enlargedHalf c s)) ∧
    StrongDeformationRetract (seam S) (enlargedHalf c true ∩ enlargedHalf c false)

def doubleRetractionType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M), ∃ r : Double S → M,
    Continuous r ∧ ∀ s, Function.LeftInverse r (copy S s)

end Specs.JointGeometry.GEO13_Collars
