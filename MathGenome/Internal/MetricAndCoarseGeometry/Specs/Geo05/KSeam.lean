import Mathlib.Topology.MetricSpace.Gluing

open Function Metric Set

namespace Geo05.Specs

def glueLeftIsometry : Prop :=
  ∀ {A X Y : Type*} [MetricSpace A] [MetricSpace X] [MetricSpace Y] [Nonempty A]
    {i : A → X} {j : A → Y} (hi : Isometry i) (hj : Isometry j),
    Isometry (toGlueL hi hj)

def glueRightIsometry : Prop :=
  ∀ {A X Y : Type*} [MetricSpace A] [MetricSpace X] [MetricSpace Y] [Nonempty A]
    {i : A → X} {j : A → Y} (hi : Isometry i) (hj : Isometry j),
    Isometry (toGlueR hi hj)

def glueCrossDist : Prop :=
  ∀ {A X Y : Type*} [MetricSpace A] [MetricSpace X] [MetricSpace Y] [Nonempty A]
    {i : A → X} {j : A → Y} (hi : Isometry i) (hj : Isometry j),
    ∀ (x : X) (y : Y), dist (toGlueL hi hj x) (toGlueR hi hj y) =
      ⨅ a : A, dist x (i a) + dist y (j a)

def glueCover : Prop :=
  ∀ {A X Y : Type*} [MetricSpace A] [MetricSpace X] [MetricSpace Y] [Nonempty A]
    {i : A → X} {j : A → Y} (hi : Isometry i) (hj : Isometry j),
    range (toGlueL hi hj) ∪ range (toGlueR hi hj) = univ

def glueEq : Prop :=
  ∀ {A X Y : Type*} [MetricSpace A] [MetricSpace X] [MetricSpace Y] [Nonempty A]
    {i : A → X} {j : A → Y} (hi : Isometry i) (hj : Isometry j) [CompleteSpace A],
    ∀ (x : X) (y : Y), toGlueL hi hj x = toGlueR hi hj y ↔
      ∃ a : A, i a = x ∧ j a = y

def glueIntersection : Prop :=
  ∀ {A X Y : Type*} [MetricSpace A] [MetricSpace X] [MetricSpace Y] [Nonempty A]
    {i : A → X} {j : A → Y} (hi : Isometry i) (hj : Isometry j) [CompleteSpace A],
    range (toGlueL hi hj) ∩ range (toGlueR hi hj) = range (toGlueL hi hj ∘ i)

def glueLeftClosed : Prop :=
  ∀ {A X Y : Type*} [MetricSpace A] [MetricSpace X] [MetricSpace Y] [Nonempty A]
    {i : A → X} {j : A → Y} (hi : Isometry i) (hj : Isometry j) [CompleteSpace A],
    IsClosed (range (toGlueL hi hj))

def glueRightClosed : Prop :=
  ∀ {A X Y : Type*} [MetricSpace A] [MetricSpace X] [MetricSpace Y] [Nonempty A]
    {i : A → X} {j : A → Y} (hi : Isometry i) (hj : Isometry j) [CompleteSpace A],
    IsClosed (range (toGlueR hi hj))

/-- Gluing subsets via an isometric equivalence uses their inherited metrics. -/
def glueSubspaces : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] (S : Set X) (T : Set Y)
    [Nonempty S] [CompleteSpace S] [CompleteSpace T] (e : S ≃ᵢ T),
    let hi : Isometry ((↑) : S → X) := isometry_subtype_coe
    let hj : Isometry (fun a : S => (e a : Y)) := isometry_subtype_coe.comp e.isometry
    let L := toGlueL hi hj
    let R := toGlueR hi hj
    Isometry L ∧ Isometry R ∧
      (∀ (x : X) (y : Y), dist (L x) (R y) = ⨅ a : S, dist x (a : X) + dist y (e a : Y)) ∧
      range L ∪ range R = univ ∧
      (∀ (x : X) (y : Y), L x = R y ↔ ∃ a : S, (a : X) = x ∧ (e a : Y) = y) ∧
      range L ∩ range R = range (L ∘ ((↑) : S → X)) ∧
      IsClosed (range L) ∧ IsClosed (range R)

end Geo05.Specs
