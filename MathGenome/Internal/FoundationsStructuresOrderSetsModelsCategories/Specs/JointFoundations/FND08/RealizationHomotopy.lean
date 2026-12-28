import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Simplicial
import Mathlib.Topology.Homotopy.TopCat.ToSSet
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.HigherHomotopy

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Convexity Limits
open scoped Simplicial
namespace Specs.JointFoundations.FND08
universe u

def affineWeights : Prop :=
  ∀ {m n : SimplexCategory} (f : m ⟶ n) (t : StdSimplex ℝ (Fin (m.len + 1)))
    (j : Fin (n.len + 1)), (StdSimplex.map f t).weights j =
      ∑ i : Fin (m.len + 1), if f i = j then t.weights i else 0

abbrev chart (X : SSet.{u}) {n : SimplexCategoryᵒᵖ} (a : X.obj n) :
    SimplexCategory.toTop.obj n.unop ⟶ |X| :=
  SSet.toTopSimplex.inv.app n.unop ≫ SSet.toTop.map (SSet.yonedaEquiv.symm a)

/-- Universal property of the quotient of the coproduct in Top. -/
def realizationQuotient : Prop :=
  ∀ (X : SSet.{u}),
    (∀ {m n : SimplexCategory} (f : m ⟶ n) (a : X.obj (.op n)),
      chart X (X.map f.op a) = SimplexCategory.toTop.map f ≫ chart X a) ∧
    ∀ (T : TopCat.{u}) (c : ∀ n : SimplexCategoryᵒᵖ, X.obj n → (SimplexCategory.toTop.obj n.unop ⟶ T)),
      (∀ {m n : SimplexCategory} (f : m ⟶ n) (a : X.obj (.op n)),
        c _ (X.map f.op a) = SimplexCategory.toTop.map f ≫ c _ a) →
      ∃! g : |X| ⟶ T, ∀ n (a : X.obj n), chart X a ≫ g = c n a

def realizationAdjunction : Prop :=
  Nonempty (Realization.{u} ⊣ Singular) ∧
  Nonempty (SSet.stdSimplex.{u} ⋙ Realization ≅ SimplexCategory.toTop) ∧
  (∀ (X : SSet.{u}) n (a : X.obj n), ((sSetTopAdj.unit.app X).app n a).down = chart X a) ∧
  PreservesColimits Realization.{u}

abbrev prismMap (X : SSet.{u}) : |X ⊗ Δ[1]| ⟶ |X| ⊗ TopCat.I :=
  lift (Realization.map (fst X Δ[1]))
    (Realization.map (snd X Δ[1]) ≫ SSet.stdSimplex.toTopObjIsoI.hom)

def prismHomeomorphism : Prop :=
  (∀ X : SSet.{u}, IsIso (prismMap X)) ∧
  ∀ {X Y : SSet.{u}} (f : X ⟶ Y),
    Realization.map (f ▷ Δ[1]) ≫ prismMap Y = prismMap X ≫ Realization.map f ▷ TopCat.I

def realizationHomotopy : Prop :=
  ∀ {X Y : SSet.{u}} {f g : X ⟶ Y}, SimpliciallyHomotopic f g →
    Nonempty (TopCat.Homotopy (Realization.map f) (Realization.map g))

def singularHomotopy : Prop :=
  ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y}, TopCat.Homotopy f g →
    Nonempty (SSet.Homotopy (Singular.map f) (Singular.map g))

def basepointTransport : Prop :=
  P202Specs.Topology.ExpectedHigher.movingCubeLift.{u} ∧
  P202Specs.Topology.ExpectedHigher.basepointTransport.{u} ∧
  P202Specs.Topology.ExpectedHigher.unbasedHomotopy.{u,u}

def weakTwoOfThree : Prop :=
  ∀ {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
    let A := WeakHomotopyEquivalence f
    let B := WeakHomotopyEquivalence g
    let C := WeakHomotopyEquivalence (f ≫ g)
    (A → B → C) ∧ (A → C → B) ∧ (B → C → A)

def homotopyEquivalenceWeak : Prop :=
  ∀ {X Y : SSet.{u}} (f : X ⟶ Y), SimplicialHomotopyEquivalence f → WeakHomotopyEquivalence f

end Specs.JointFoundations.FND08
