import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Simplicial
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-! Auxiliary test for the Kan unit comparison in FND08-D01-A04. -/
open CategoryTheory MonoidalCategory
noncomputable section
namespace Specs.JointFoundations.FND08
universe u

def ExponentialPrecompType := ∀ {C D : SSet.{u}} (_c : C ⟶ D) (L : SSet.{u}),
  SimplicialExponential D L ⟶ SimplicialExponential C L

/-- Restrict a family of maps by changing its first argument along c. -/
def ExponentialPrecomp {C D : SSet.{u}} (c : C ⟶ D) (L : SSet.{u}) :
    SimplicialExponential D L ⟶ SimplicialExponential C L :=
  Functor.whiskerRight
    (NatTrans.op (Functor.whiskerLeft SSet.stdSimplex ((tensoringLeft SSet).map c)))
    (yoneda.obj L)

def KanTestType := ∀ {C D : SSet.{u}} (_c : C ⟶ D), Prop

/-- The auxiliary class W, tested against every Kan complex in the common universe. -/
def KanTest {C D : SSet.{u}} (c : C ⟶ D) : Prop :=
  ∀ L : SSet.{u}, IsKanComplex L → SimplicialHomotopyEquivalence (ExponentialPrecomp c L)

def FiniteSimplicialSetType := SSet.{u} → Prop

/-- Finiteness counts nondegenerate simplices across all dimensions together. -/
abbrev FiniteSimplicialSet (X : SSet.{u}) : Prop := X.Finite

end Specs.JointFoundations.FND08
