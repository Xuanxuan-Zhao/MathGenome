import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BundleK
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BundleTransport
import Mathlib.Topology.Homotopy.Basic

namespace IndexGeometry.TOP05.BundleGroup
open BundleKSpec
universe u v w
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  {Z : Type w} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]

def Pulls (f : C(X,Y)) (p : K0 Y →+ K0 X) : Prop :=
  ∀ E : PlaneBundle ℂ Y, p (ofBundle E) = ofBundle (E.pullback f)

def complementType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (E : PlaneBundle ℂ X), ∃ F r, Nonempty ((E.sum F).Iso (.trivial ℂ X r))

def completionType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X],
    (∀ E F : PlaneBundle ℂ X, ofBundle (E.sum F) = ofBundle E + ofBundle F) ∧
    (∀ {E F : PlaneBundle ℂ X}, E.Iso F → ofBundle E = ofBundle F) ∧
    ofBundle (.trivial ℂ X 0) = 0 ∧
    ∀ {G : Type v} [AddCommGroup G] (f : PlaneBundle ℂ X → G),
      (∀ {E F}, PlaneBundle.Iso E F → f E = f F) →
      (∀ E F, f (E.sum F) = f E + f F) →
      ∃! g : K0 X →+ G, ∀ E, g (ofBundle E) = f E

def normalType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (x : K0 X), ∃ E r, x = ofBundle E - ofBundle (.trivial ℂ X r)

def equalityType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (E F A B : PlaneBundle ℂ X),
    ofBundle E - ofBundle F = ofBundle A - ofBundle B ↔
    ∃ r, Nonempty (((E.sum B).sum (.trivial ℂ X r)).Iso ((A.sum F).sum (.trivial ℂ X r)))

def pullType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {Y : Type v} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    (f : C(X,Y)), ∃! p, Pulls f p

def identityType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X],
    Pulls (ContinuousMap.id X) (AddMonoidHom.id _)

def compositionType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {Y : Type v} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {Z : Type w} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) (p : K0 Y →+ K0 X) (q : K0 Z →+ K0 Y),
    Pulls f p → Pulls g q → Pulls (g.comp f) (p.comp q)

def homotopyType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {Y : Type v} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    (f g : C(X,Y)) (p q : K0 Y →+ K0 X),
    f.Homotopic g → Pulls f p → Pulls g q → p = q
end IndexGeometry.TOP05.BundleGroup
