import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanTest

open CategoryTheory Convexity
noncomputable section
namespace Specs.JointFoundations.FND08
universe u

abbrev cellDisk (m : ℕ) := ULift.{u} (StdSimplex ℝ (Fin (m+1)))

def cellBoundary (m : ℕ) : Set (cellDisk.{u} m) :=
  {t | ∃ i, t.down.weights i = 0}

abbrev cellInclusion (m : ℕ) :
    TopCat.of (cellBoundary.{u} m) ⟶ TopCat.of (cellDisk.{u} m) :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

def singularCellType : Prop :=
  ∀ (m : ℕ) {X Y : TopCat.{u}} (f : TopCat.of (cellBoundary m) ⟶ X)
    (l : X ⟶ Y) (r : TopCat.of (cellDisk m) ⟶ Y),
    IsPushout f (cellInclusion m) l r →
    ∀ {P : SSet.{u}} (a : Singular.obj X ⟶ P)
      (b : Singular.obj (TopCat.of (cellDisk m)) ⟶ P),
      IsPushout (Singular.map f) (Singular.map (cellInclusion m)) a b →
      ∀ p : P ⟶ Singular.obj Y, a ≫ p = Singular.map l →
        b ≫ p = Singular.map r → KanTest p

end Specs.JointFoundations.FND08
