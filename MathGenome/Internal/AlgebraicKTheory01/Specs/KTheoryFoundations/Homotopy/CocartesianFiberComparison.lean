import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-! The strict-fiber comparison for a cocartesian projection over a contractible base. -/

open CategoryTheory CategoryTheory.Functor
open scoped Topology

universe u

namespace KTheoryFoundations.CocartesianFiberComparisonSpec

open TopologyModelSpec
open P202Specs.Topology (HasHomotopyInverse)

def FiberProjectionHasHomotopyInverse : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (y : Y),
    (ContinuousMap.id Y).Homotopic (ContinuousMap.const Y y) →
    HasHomotopyInverse (fiberProjection f y)

/-- The inclusion is the actual strict-fiber functor. Each pair of fiber models
must be related by a natural family of strongly cocartesian arrows. -/
def FiberInclusionOverContraction : Prop :=
  ∀ {W B : Type u} [SmallCategory W] [SmallCategory B] (p : W ⥤ B) (b : B),
    (∀ (X : W) (j : B) (g : p.obj X ⟶ j),
      ∃ (Y : W) (a : X ⟶ Y), p.IsStronglyCocartesian g a) →
    (ContinuousMap.id (classifyingSpace.obj (Cat.of B))).Homotopic
      (ContinuousMap.const _ (classifyingVertex b)) →
    (∀ {i j : B} (g : i ⟶ j),
      ∃ (D : Type u) (_ : SmallCategory D) (F : D ⥤ p.Fiber i) (G : D ⥤ p.Fiber j),
        ∃ k : F ⋙ Fiber.fiberInclusion ⟶ G ⋙ Fiber.fiberInclusion,
          (∀ X, p.IsStronglyCocartesian g (k.app X)) ∧
          HasHomotopyInverse (classifyingSpace.map F.toCatHom).hom ∧
          HasHomotopyInverse (classifyingSpace.map G.toCatHom).hom) →
    HasHomotopyInverse
      (classifyingSpace.map (Fiber.fiberInclusion : p.Fiber b ⥤ W).toCatHom).hom

end KTheoryFoundations.CocartesianFiberComparisonSpec
