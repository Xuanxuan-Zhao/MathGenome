import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleDualReduction

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle
open JointTopology HandleData SurgeryData Topology Set
open scoped unitInterval ContDiff
open Classical

variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
structure Pieces (H : T.Replacement) where
  cyl : H.M.X × I → X
  cylinder : IsEmbedding cyl
  disk : Fin m → Handle q k → X
  disks : ∀ i, IsEmbedding (disk i)
  separate : Pairwise fun i j => Disjoint (range (disk i)) (range (disk j))
  glue : ∀ i p z, cyl p = disk i z ↔ ∃ w, p = (H.insert i w,1) ∧ wall w = z
  fixed : ∀ p, cyl p ∈ S ↔ p.1 ∈ boundary H.M.smooth
  away : ∀ i, Disjoint (range (disk i)) S
  product : ∀ z : H.M.X × I, z.1 ∉ ⋃ i, range (H.insert i) →
    matchesAt (pair (charts H.M.smooth) (ambient Subtype.val)) (tests A) cyl z
  zero : ∀ x, cyl (x,0) = H.upper x
  one : ∀ x, cyl (H.keep x,1) = T.cyl (x.val,0)
  free : ∀ i w, disk i (SurgeryData.free w) = T.cyl (T.foot i w,0)

namespace Pieces
variable {H : T.Replacement} (P : Pieces H)

def reverse : Trace A S q k m where
  N := H.M
  compact := H.compact
  cyl := P.cyl
  cylinder := P.cylinder
  foot := H.insert
  framed i := ⟨H.inserted i,H.insertSmooth i⟩
  apart := H.apart
  interiorFeet i := by
    rw [← H.side]
    apply disjoint_left.mpr
    rintro _ ⟨y,rfl⟩ hy
    change H.upper (H.insert i y) ∈ S at hy
    rw [H.newEnd] at hy
    exact disjoint_left.mp (T.away i) ⟨_,rfl⟩ hy
  disk := P.disk
  disks := P.disks
  separate := P.separate
  glue := P.glue
  fixed := P.fixed
  away := P.away
  product := P.product
  bottom := by rw [funext P.zero]; exact H.smooth

end Pieces

namespace Tubes
variable (C : AttachmentCharts T)

def transfer (i : Fin m) (U : Set T.N.X) : Set C.H.M.X :=
  range (C.H.insert i) ∪ C.H.keep '' {x | x.val ∈ U}

def tube (i : Fin m) := transfer C i (C.tube i)

end Tubes

namespace Pieces
variable (C : AttachmentCharts T) (P : Pieces C.H) (E : T.Enlargement)

/-- The part swept out from the inserted wall and its exterior band. -/
def sweep (i : Fin m) : Set X :=
  P.cyl '' {z | z.1 ∈ Tubes.transfer C i (E.footprint i)} ∪ range (P.disk i)

end Pieces

def RoundedSweeps (C : AttachmentCharts T) (E : T.Enlargement) : Prop :=
  ∃ P : Pieces C.H,
    (∀ x : ↥T.keptSet, x.val ∈ E.outside →
      ∀ t, P.cyl (C.H.keep x,t) = T.cyl (x.val,unitInterval.symm t)) ∧
    (∀ i, Pieces.sweep C P E i = E.block i) ∧ Rounded P.reverse

def reflected_of_rounded_sweepsSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] {d k q m : ℕ}
    {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m} (C : AttachmentCharts T),
    (∀ E : T.Enlargement, (∀ i, E.footprint i ⊆ C.tube i) → RoundedSweeps C E) →
      T.Reflected

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle
