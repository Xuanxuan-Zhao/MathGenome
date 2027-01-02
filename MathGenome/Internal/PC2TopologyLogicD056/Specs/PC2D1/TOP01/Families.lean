import Mathlib.Topology.UniformSpace.Equicontinuity
import Mathlib.Topology.Compactness.CompactlyCoherentSpace
import Mathlib.Topology.CompactOpen

open scoped SetRel Uniformity
noncomputable section
universe u v
namespace PC2D1.TOP01

def Expected.IsKSpaceType := ∀ (X : Type u) [TopologicalSpace X], Prop

def IsKSpace (X : Type u) [TopologicalSpace X] : Prop :=
  T2Space X ∧ CompactlyCoherentSpace X

def Expected.relBallType := ∀ {Y : Type v} (_E : Set (Y × Y)) (_y : Y), Set Y

def relBall {Y : Type v} (E : Set (Y × Y)) (y : Y) : Set Y :=
  UniformSpace.ball y E

def Expected.relImageType := ∀ {Y : Type v} (_E : Set (Y × Y)) (_L : Set Y), Set Y

def relImage {Y : Type v} (E : Set (Y × Y)) (L : Set Y) : Set Y :=
  ⋃ y ∈ L, relBall E y

def Expected.relCompType := ∀ {Y : Type v} (_D _E : Set (Y × Y)), Set (Y × Y)

def relComp {Y : Type v} (D E : Set (Y × Y)) : Set (Y × Y) :=
  D ○ E

def Expected.EqOnCompactsType := ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [UniformSpace Y] (_A : Set (X → Y)), Prop

def EqOnCompacts {X : Type u} [TopologicalSpace X] {Y : Type v} [UniformSpace Y] (A : Set (X → Y)) : Prop :=
  ∀ K : Set X, IsCompact K → A.EquicontinuousOn K

def Expected.JType := ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y] (_f : C(X, Y)), X → Y

def J {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y] (f : C(X, Y)) : X → Y :=
  ⇑f

def Expected.pointwiseTopologyType := ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y], TopologicalSpace C(X, Y)

abbrev pointwiseTopology (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] : TopologicalSpace C(X, Y) :=
  TopologicalSpace.induced J inferInstance

def Expected.productClosureType := ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y] (_F : Set C(X, Y)), Set (X → Y)

def productClosure {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y] (F : Set C(X, Y)) : Set (X → Y) :=
  closure (J '' F)

def Expected.pointwiseClosureType := ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y] (_F : Set C(X, Y)), Set C(X, Y)

def pointwiseClosure {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y] (F : Set C(X, Y)) : Set C(X, Y) :=
  @closure _ (pointwiseTopology X Y) F

def Expected.compactOpenClosureType := ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y] (_F : Set C(X, Y)), Set C(X, Y)

def compactOpenClosure {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y] (F : Set C(X, Y)) : Set C(X, Y) :=
  @closure _ ContinuousMap.compactOpen F

/-- The common neighborhood in K is U ∩ K. -/
def Expected.eqOnCompacts_iffType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [UniformSpace Y] (A : Set (X → Y)),
    EqOnCompacts A ↔
    ∀ K : Set X, IsCompact K → ∀ x ∈ K, ∀ E ∈ 𝓤 Y,
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ t ∈ U ∩ K, ∀ h ∈ A, (h x, h t) ∈ E

end PC2D1.TOP01
