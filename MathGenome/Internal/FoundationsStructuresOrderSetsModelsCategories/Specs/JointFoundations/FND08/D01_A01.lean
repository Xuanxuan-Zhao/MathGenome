import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.RightIso
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.SliceRestriction

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
namespace Specs.JointFoundations.FND08
open Blocks
universe u

def InvertibleSegment {X : SSet.{u}} [Quasicategory X] (a : Δ[1] ⟶ X) : Prop :=
  ∃ (x y : X _⦋0⦌) (e : Edge x y), yonedaEquiv.symm e.edge = a ∧ IsIso (edgeClass e)

def OuterLift {X Y : SSet.{u}} [Quasicategory X] (p : X ⟶ Y)
    {n : ℕ} (i : Fin (n+1)) (j : ⦋1⦌ ⟶ ⦋n⦌) : Prop :=
  ∀ (a : (Λ[n,i] : SSet) ⟶ X) (b : Δ[n] ⟶ Y), a ≫ p = Λ[n,i].ι ≫ b →
    ∀ e : Δ[1] ⟶ (Λ[n,i] : SSet), e ≫ Λ[n,i].ι = stdSimplex.map j →
      InvertibleSegment (e ≫ a) → ∃ z : Δ[n] ⟶ X, Λ[n,i].ι ≫ z = a ∧ z ≫ p = b

def BothOuter {X Y : SSet.{u}} [Quasicategory X] (p : X ⟶ Y) : Prop :=
  ∀ r : ℕ, OuterLift p (n := 2+r) 0 (left ⦋1⦌ ⦋r⦌) ∧
    OuterLift p (n := r+2) (Fin.last _) (right ⦋r⦌ ⦋1⦌)

def OneSidedLifts : Prop :=
  (∀ {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] (p : X ⟶ Y),
    IsRightFibration p → ∀ T : EdgeTheory.{u}, (T.map p).ReflectsIsomorphisms) ∧
  (∀ {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] (p : X ⟶ Y),
    IsInnerFibration p → BothOuter p) ∧
  (∀ (X : SSet.{u}) [Quasicategory X], BothOuter (terminal.from X)) ∧
  (∀ {X Y : SSet.{u}} (p : X ⟶ Y), IsRightFibration p →
    ∀ y : Δ[0] ⟶ Y, IsKanComplex (pullback p y))

end Specs.JointFoundations.FND08
