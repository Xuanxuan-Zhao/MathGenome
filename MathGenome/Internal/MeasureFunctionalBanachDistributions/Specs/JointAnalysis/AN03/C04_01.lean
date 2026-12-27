import Mathlib.MeasureTheory.MeasurableSpace.Prod

open Set MeasurableSpace
universe u v w

namespace Specs.JointAnalysis.AN03.C04_01

def productSigmaType :=
  ∀ {X : Type u} {Y : Type v}, MeasurableSpace X → MeasurableSpace Y → MeasurableSpace (X × Y)

def productSigmaValue {X : Type u} {Y : Type v}
    (m : MeasurableSpace X) (n : MeasurableSpace Y) : MeasurableSpace (X × Y) :=
  m.prod n

def generated_rectangles : Prop :=
  ∀ {X : Type u} {Y : Type v} [m : MeasurableSpace X] [n : MeasurableSpace Y],
    m.prod n = generateFrom (image2 (· ×ˢ ·)
      {A : Set X | MeasurableSet A} {B : Set Y | MeasurableSet B})

def set_sections : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    {A : Set (X × Y)}, MeasurableSet A →
    (∀ x : X, MeasurableSet {y : Y | (x, y) ∈ A}) ∧
    (∀ y : Y, MeasurableSet {x : X | (x, y) ∈ A})

def function_sections : Prop :=
  ∀ {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {f : X × Y → Z}, Measurable f →
    (∀ x : X, Measurable (fun y : Y => f (x, y))) ∧
    (∀ y : Y, Measurable (fun x : X => f (x, y)))

end Specs.JointAnalysis.AN03.C04_01
