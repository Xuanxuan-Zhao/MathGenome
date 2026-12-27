import Mathlib.MeasureTheory.MeasurableSpace.Prod

open Set MeasurableSpace
universe u v w

namespace JointAnalysis.AN03.C04_01

abbrev productSigma {X : Type u} {Y : Type v}
    (m : MeasurableSpace X) (n : MeasurableSpace Y) : MeasurableSpace (X × Y) :=
  m.prod n

theorem generated_rectangles :
  ∀ {X : Type u} {Y : Type v} [m : MeasurableSpace X] [n : MeasurableSpace Y],
    m.prod n = generateFrom (image2 (· ×ˢ ·)
      {A : Set X | MeasurableSet A} {B : Set Y | MeasurableSet B}) := by
  intro X Y m n
  exact generateFrom_prod.symm

theorem set_sections :
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    {A : Set (X × Y)}, MeasurableSet A →
    (∀ x : X, MeasurableSet {y : Y | (x, y) ∈ A}) ∧
    (∀ y : Y, MeasurableSet {x : X | (x, y) ∈ A}) := by
  intro X Y m n A hA
  exact ⟨fun x => hA.preimage (measurable_const.prodMk measurable_id),
    fun y => hA.preimage (measurable_id.prodMk measurable_const)⟩

theorem function_sections :
  ∀ {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {f : X × Y → Z}, Measurable f →
    (∀ x : X, Measurable (fun y : Y => f (x, y))) ∧
    (∀ y : Y, Measurable (fun x : X => f (x, y))) := by
  intro X Y Z m n k f hf
  exact ⟨fun x => hf.comp (measurable_const.prodMk measurable_id),
    fun y => hf.comp (measurable_id.prodMk measurable_const)⟩

end JointAnalysis.AN03.C04_01
