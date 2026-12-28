import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Slices
import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory

open CategoryTheory SSet
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08
universe u

abbrev EdgeCategory (X : SSet.{u}) := Truncated.HomotopyCategory₂ ((truncation 2).obj X)

variable {X Y Z : SSet.{u}}
abbrev vertex (x : X _⦋0⦌) : EdgeCategory X := ⟨x⟩

abbrev edgeClass [Quasicategory X] {x y : X _⦋0⦌} (f : Edge x y) :
    vertex x ⟶ vertex y := Truncated.HomotopyCategory₂.homMk f.toTruncated

def RightHorns : Prop :=
  ∀ {X : SSet.{u}} [Quasicategory X] (x y : X _⦋0⦌) {n : ℕ} {i : Fin (n+2)},
    0 < i → ∀ a : (Λ[n+1,i] : SSet) ⟶ MapR x y,
      ∃ b : Δ[n+1] ⟶ MapR x y, a = Λ[n+1,i].ι ≫ b

structure EdgeTheory where
  points {X : SSet.{u}} (x y : X _⦋0⦌) : Edge x y ≃ (MapR x y) _⦋0⦌
  points_val {X : SSet.{u}} {x y : X _⦋0⦌} (f : Edge x y) :
    (points x y f).val = yonedaEquiv.symm f.edge
  paths {X : SSet.{u}} {x y : X _⦋0⦌} (f g : Edge x y) :
    π₀Rel (points x y f) (points x y g) ↔ Nonempty (Edge.CompStruct (.id x) g f)
  reverse {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌} {a b : (MapR x y) _⦋0⦌} :
    π₀Rel a b → π₀Rel b a
  components {X : SSet.{u}} [Quasicategory X] (x y : X _⦋0⦌) :
    π₀ (MapR x y) ≃ (vertex x ⟶ vertex y)
  represents {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌} (f : Edge x y) :
    components x y (π₀.mk (points x y f)) = edgeClass f
  unit {X : SSet.{u}} [Quasicategory X] (x : X _⦋0⦌) :
    edgeClass (.id x) = 𝟙 (vertex x)
  triangle {X : SSet.{u}} [Quasicategory X] {x y z : X _⦋0⦌}
      (f : Edge x y) (g : Edge y z) (h : Edge x z) :
    Nonempty (Edge.CompStruct f g h) ↔ edgeClass f ≫ edgeClass g = edgeClass h
  groupoid {X : SSet.{u}} [KanComplex X] {a b : EdgeCategory X} (f : a ⟶ b) : IsIso f
  push {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] (p : X ⟶ Y)
      {x y : X _⦋0⦌} : (vertex x ⟶ vertex y) → (vertex (p.app _ x) ⟶ vertex (p.app _ y))
  push_class {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] (p : X ⟶ Y)
      {x y : X _⦋0⦌} (f : Edge x y) : push p (edgeClass f) = edgeClass (f.map p)
  push_id {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] (p : X ⟶ Y)
      (x : X _⦋0⦌) : push p (𝟙 (vertex x)) = 𝟙 _
  push_comp {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] (p : X ⟶ Y)
      {x y z : X _⦋0⦌} (f : vertex x ⟶ vertex y) (g : vertex y ⟶ vertex z) :
    push p (f ≫ g) = push p f ≫ push p g
  identity {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌} (f : vertex x ⟶ vertex y) :
    push (𝟙 X) f = f
  composite {X Y Z : SSet.{u}} [Quasicategory X] [Quasicategory Y] [Quasicategory Z]
      (p : X ⟶ Y) (q : Y ⟶ Z) {x y : X _⦋0⦌} (f : vertex x ⟶ vertex y) :
    push (p ≫ q) f = push q (push p f)

def EdgeTheory.map (T : EdgeTheory.{u}) [Quasicategory X] [Quasicategory Y]
    (p : X ⟶ Y) : EdgeCategory X ⥤ EdgeCategory Y where
  obj a := vertex (p.app _ a.pt)
  map {a b} := T.push p (x := a.pt) (y := b.pt)
  map_id a := T.push_id p a.pt
  map_comp {a b c} := T.push_comp p (x := a.pt) (y := b.pt) (z := c.pt)

def EdgeResult : Prop := Nonempty EdgeTheory.{u}

end Specs.JointFoundations.FND08
