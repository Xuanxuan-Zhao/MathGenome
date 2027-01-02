import Mathlib.Data.List.Forall2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleSchedule
noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology HandleData HandleOrder Set Structures Topology
open scoped unitInterval
open Classical
namespace Stages
variable {X : Type} [TopologicalSpace X] {d : ℕ} {A : Atlas X (d+1)}
variable {M N : Closed.{0} d} {C : Cobordism M N}

structure Place (A : Atlas X (d+1)) {M N : Closed.{0} d} (C : Cobordism M N) where
  e : C.W.X → X
  emb : IsEmbedding e
  plots : ∀ z, matchesAt (charts C.W.smooth) (tests A) e z

namespace Place
variable (E : Place A C)
def low := range (E.e ∘ C.incoming.map)
def high := range (E.e ∘ C.outgoing.map)


variable {k q n : ℕ} {f : M.X → N.X → Prop}

/-- Local realization with the two given boundary parametrizations.
The support condition is measured on the incoming end. -/
def BatchModel (b : HandleOrder.Batch k q C n f) : Prop :=
  ∀ (W : Body.{0} (d+1)) (E : Place (patches W.smooth.smoothStructure.val) C)
    (O : Set M.X), IsOpen O → {x | ¬ ∃ y, f x y} ⊆ O →
    ∃ (T : Trace (patches W.smooth.smoothStructure.val) ∅ k q n),
      T.low = E.low ∧ T.high = E.high ∧ T.region = range E.e ∧
      ∃ H : AttachmentCharts T,
        (∀ i z, z ∈ closure (H.tube i) → T.cyl (z,0) ∈ (E.e ∘ C.incoming.map) '' O) ∧
        let lo := E.e ∘ C.incoming.map
        let hi := E.e ∘ C.outgoing.map
        let V := range E.e
        Labels.moves V lo lo ∧ Labels.moves V hi hi ∧
        range lo = T.low ∧ range hi = T.high ∧
        (∀ x, matchesAt (charts M.smooth) (tests (patches W.smooth.smoothStructure.val)) lo x) ∧
        (∀ y, matchesAt (charts N.smooth) (tests (patches W.smooth.smoothStructure.val)) hi y) ∧
        (∀ x y, f x y ↔ ∃ z, z ∉ ⋃ i, range (T.foot i) ∧
          lo x = T.cyl (z,0) ∧ hi y = T.cyl (z,1)) ∧
        ∃ a : Fin n → Labels.Mark W.X M N k q, List.ofFn a = Labels.marks b E.e ∧
          ∀ i, Labels.moves V (a i).disk (T.disk i) ∧
            (∀ w x, (a i).foot w x ↔ lo x = T.cyl (T.foot i w,0)) ∧
            (∀ w y, (a i).free w y ↔ hi y = T.disk i (SurgeryData.free w))

def realizeSpec : Prop :=
  ∀ {d k q n : ℕ} {M N : Closed.{0} d} {C : Cobordism M N} {f : M.X → N.X → Prop}
    {b : HandleOrder.Batch k q C n f}, BatchModel b →
    ∀ {W : Body.{0} (d+1)} (E : Place (patches W.smooth.smoothStructure.val) C),
      ∃ T : Trace (patches W.smooth.smoothStructure.val) ∅ k q n,
        T.low = E.low ∧ T.high = E.high ∧ T.region = range E.e ∧
        Rounded T ∧ Labels.batch b E.e (range E.e) T

end Place
end Stages

namespace Labels
open SurgeryData
variable {X : Type} {d k q n : ℕ} {M N : Closed.{0} d} {C : Cobordism M N}
  {f : M.X → N.X → Prop}

/-- Both ordered families use the same label, even for empty walls. -/
structure OuterFaces (b : HandleOrder.Batch k q C n f) (j : C.W.X → X) where
  label : Fin n → Mark X M N k q
  order : List.ofFn label = marks b j
  lower : Fin n → Framing M k q
  upper : Fin n → Framing N q k
  foot : ∀ i z x, (label i).foot z x ↔ (lower i).a z = x
  free : ∀ i z y, (label i).free z y ↔ (upper i).a z = y
  lowerApart : Pairwise fun i t => Disjoint (range (lower i).a) (range (lower t).a)
  upperApart : Pairwise fun i t => Disjoint (range (upper i).a) (range (upper t).a)
  domain : ∀ x, (∃ y, f x y) ↔ x ∉ ⋃ i, range (lower i).a
  image : ∀ y, (∃ x, f x y) ↔ y ∉ ⋃ i, range (upper i).a

variable {b : HandleOrder.Batch k q C n f} {j : C.W.X → X}

def OuterFaces.oldOutside (F : OuterFaces b j) := (⋃ i, range (F.lower i).a)ᶜ
def OuterFaces.newOutside (F : OuterFaces b j) := (⋃ i, range (F.upper i).a)ᶜ

variable [TopologicalSpace X]
def follows (V : Set X) (a b : Mark X M N k q) : Prop :=
  a.foot = b.foot ∧ a.free = b.free ∧ moves V a.disk b.disk

def outerFacesSpec : Prop :=
  ∀ {X : Type} {d k q n : ℕ} {M N : Closed.{0} d} {C : Cobordism M N}
    {f : M.X → N.X → Prop}
    (b : HandleOrder.Batch k q C n f) (j : C.W.X → X),
    Nonempty (OuterFaces b j)

def transportSpec : Prop :=
  ∀ {X : Type} {d k q n : ℕ} {M N : Closed.{0} d} {C : Cobordism M N}
    {f : M.X → N.X → Prop} {b : HandleOrder.Batch k q C n f} {j : C.W.X → X}
    (F : OuterFaces b j),
    ∃ e : ↥F.oldOutside ≃ₜ ↥F.newOutside,
      (∀ x, f x.val (e x).val) ∧
      ∀ z, matchesAt (fun s g t => charts M.smooth s (Subtype.val ∘ g) t)
        (fun s g t => charts N.smooth s (Subtype.val ∘ g) t) e z

def originalBlocksSpec : Prop :=
  ∀ {X : Type} {d k q n : ℕ} {M N : Closed.{0} d} {C : Cobordism M N}
    {f : M.X → N.X → Prop} [TopologicalSpace X]
    (b : HandleOrder.Batch k q C n f) (j : C.W.X → X) (_ej : IsEmbedding j),
    (∀ a ∈ marks b j, IsEmbedding a.disk ∧ range a.disk ⊆ range j ∧
      Disjoint (range a.disk) (range (j ∘ C.incoming.map))) ∧
    (marks b j).Pairwise (fun a u => Disjoint (range a.disk) (range u.disk))

def followMarksSpec : Prop :=
  ∀ {X : Type} {d k q n : ℕ} {M N : Closed.{0} d} {C : Cobordism M N}
    {f : M.X → N.X → Prop} [TopologicalSpace X] {V : Set X} {j j' : C.W.X → X}
    (b : HandleOrder.Batch k q C n f) (_h : moves V j j'),
    List.Forall₂ (follows V) (marks b j) (marks b j')

def relocateSpec : Prop :=
  ∀ {X : Type} {d k q n : ℕ} {M N : Closed.{0} d} {C : Cobordism M N}
    {f : M.X → N.X → Prop} [TopologicalSpace X] {V : Set X} {j j' : C.W.X → X}
    {A : Atlas X (d+1)} {T : HandleBlockGeometry.Trace A ∅ k q n}
    {b : HandleOrder.Batch k q C n f} (_lab : batch b j' (range j') T)
    (_h : moves V j j'), batch b j V T

end Labels
end IndexGeometry.TOP08.HandleBlockGeometry
