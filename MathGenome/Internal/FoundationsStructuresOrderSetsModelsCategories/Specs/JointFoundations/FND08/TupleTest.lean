import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.InertComparison

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Opposite Limits
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08.Operadic
universe u
attribute [local instance] uliftCategory

variable {E : SSet.{u}} (p : E ⟶ Base) (n : FinStar)

def IsComparison (F : (fiber p n).toSSet ⟶ powers p n) : Prop :=
  ∀ j : Fin n.size,
      let G := F ≫ Pi.π (fun _ : Fin n.size => (fiber p ⟨1⟩).toSSet) j ≫ (fiber p ⟨1⟩).ι
      ∃ H : (fiber p n).toSSet ⊗ Δ[1] ⟶ E,
        ι₀ ≫ H = (fiber p n).ι ∧ ι₁ ≫ H = G ∧ H ≫ p = snd _ _ ≫ line (rho (n := n) j) ∧
        ∀ t : (fiber p n).toSSet _⦋0⦌,
          ∃ e : Edge ((fiber p n).ι.app _ t) (G.app _ t),
            yonedaEquiv.symm e.edge = lift (SSet.const t) (𝟙 Δ[1]) ≫ H ∧ CoCartesian p e

/-- Vertices of the product encode tuples, including the unique empty tuple. -/
def Occurs [Quasicategory (powers p n)] (F : (fiber p n).toSSet ⟶ powers p n) : Prop :=
  ∀ y : (powers p n) _⦋0⦌, ∃ x, Nonempty (vertex (F.app _ x) ≅ vertex y)

def tupleTest : Prop :=
  ∀ {E : SSet.{u}} [Quasicategory E] (p : E ⟶ Base), InertLifts p → MappingSegal p →
    ∀ n : FinStar, ∃ (_ : Quasicategory (fiber p n).toSSet) (_ : Quasicategory (powers p n)),
      (∃ F, IsComparison p n F) ∧
      ∀ F, IsComparison p n F →
        (∀ x y, WeakHomotopyEquivalence (WideMapPost x y F)) ∧
        (CategoricalEquivalence F ↔ Occurs p n F)

def fiberTupleTest : Prop :=
  ∀ {E : SSet.{u}} [Quasicategory E] (p : E ⟶ Base), InertLifts p → MappingSegal p →
    (FiberSegal p ↔ ∀ n : FinStar, ∃ (_ : Quasicategory (powers p n)) (F : (fiber p n).toSSet ⟶ powers p n),
      IsComparison p n F ∧ Occurs p n F)
end Specs.JointFoundations.FND08.Operadic
