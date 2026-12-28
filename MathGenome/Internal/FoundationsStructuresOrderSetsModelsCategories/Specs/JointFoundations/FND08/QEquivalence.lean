import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.EdgeCategory

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08
universe u

def IsEquivalenceEdgeType := ∀ {X : SSet.{u}} [Quasicategory X]
    {x y : X _⦋0⦌}, Edge x y → Prop

def IsEquivalenceEdge {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌}
    (e : Edge x y) : Prop := IsIso (edgeClass e)

def IsNaturalEquivalenceType := ∀ {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y],
    (X ⟶ Y) → (X ⟶ Y) → (X ⊗ Δ[1] ⟶ Y) → Prop

/-- Restrict H to the time interval over each vertex and test its class in hY. -/
def IsNaturalEquivalence {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    (F G : X ⟶ Y) (H : X ⊗ Δ[1] ⟶ Y) : Prop :=
  SSet.ι₀ ≫ H = F ∧ SSet.ι₁ ≫ H = G ∧
    ∀ x : X _⦋0⦌, ∃ e : Edge (F.app _ x) (G.app _ x),
      yonedaEquiv.symm e.edge = CartesianMonoidalCategory.lift (SSet.const x) (𝟙 Δ[1]) ≫ H ∧
      IsEquivalenceEdge e

def NaturalEquivalenceType := ∀ {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y],
    (X ⟶ Y) → (X ⟶ Y) → Prop

def NaturalEquivalence {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    (F G : X ⟶ Y) : Prop :=
  ∃ H : X ⊗ Δ[1] ⟶ Y, IsNaturalEquivalence F G H

def CategoricalEquivalenceType := ∀ {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y],
    (X ⟶ Y) → Prop

def CategoricalEquivalence {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    (F : X ⟶ Y) : Prop :=
  ∃ G : Y ⟶ X, NaturalEquivalence (𝟙 X) (F ≫ G) ∧ NaturalEquivalence (G ≫ F) (𝟙 Y)

def IsIsofibrationType := ∀ {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y],
    (X ⟶ Y) → Prop

/-- Equality of underlying 1-simplices enforces strict lifting, including the target. -/
def IsIsofibration {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    (p : X ⟶ Y) : Prop :=
  IsInnerFibration p ∧
    ∀ (x : X _⦋0⦌) (y : Y _⦋0⦌) (e : Edge (p.app _ x) y), IsEquivalenceEdge e →
      ∃ (z : X _⦋0⦌) (a : Edge x z), IsEquivalenceEdge a ∧ p.app _ a.edge = e.edge

end Specs.JointFoundations.FND08
