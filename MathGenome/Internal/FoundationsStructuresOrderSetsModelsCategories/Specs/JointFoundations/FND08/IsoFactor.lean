import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.QEquivalence

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08.IsoFactor
universe u

def meet : Δ[1] ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) where
  app _ := TypeCat.ofHom fun z => stdSimplex.objMk
    ((stdSimplex.objEquiv z.1).toOrderHom ⊓ (stdSimplex.objEquiv z.2).toOrderHom)
  naturality _ _ _ := rfl

variable {A X Y : SSet.{u}} [Quasicategory Y]

def good (p : A ⊗ Δ[1] ⟶ Y) : Prop :=
  ∀ a : A _⦋0⦌, ∃ (x y : Y _⦋0⦌) (e : Edge x y),
    yonedaEquiv.symm e.edge = lift (SSet.const a) (𝟙 Δ[1]) ≫ p ∧ IsEquivalenceEdge e

/-- A family of paths on A belongs to the full subcategory precisely when
all its vertex paths are equivalences. Represent pairs with matching source. -/
def represents (F : X ⟶ Y) {Z : SSet.{u}} (r : Z ⟶ X) (p : Z ⊗ Δ[1] ⟶ Y) : Prop :=
  SSet.ι₀ ≫ p = r ≫ F ∧ good p ∧
  ∀ (B : SSet.{u}) (f : B ⟶ X) (h : B ⊗ Δ[1] ⟶ Y),
    SSet.ι₀ ≫ h = f ≫ F → good h →
    ∃! b : B ⟶ Z, b ≫ r = f ∧ b ▷ Δ[1] ≫ p = h

def result : Prop :=
  ∀ {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] (F : X ⟶ Y),
  ∃ (Z : SSet.{u}) (_hz : Quasicategory Z) (r : Z ⟶ X) (p : Z ⊗ Δ[1] ⟶ Y)
    (j : X ⟶ Z) (q : Z ⟶ Y) (H : Z ⊗ Δ[1] ⟶ Z),
    represents F r p ∧ q = SSet.ι₁ ≫ p ∧ j ▷ Δ[1] ≫ p = fst _ _ ≫ F ∧
    j ≫ q = F ∧ IsIsofibration q ∧ j ≫ r = 𝟙 X ∧
    H ≫ r = fst _ _ ≫ r ∧
    H ▷ Δ[1] ≫ p = (α_ Z Δ[1] Δ[1]).hom ≫ Z ◁ meet ≫ p ∧
    IsNaturalEquivalence (r ≫ j) (𝟙 Z) H ∧ CategoricalEquivalence j
end Specs.JointFoundations.FND08.IsoFactor
