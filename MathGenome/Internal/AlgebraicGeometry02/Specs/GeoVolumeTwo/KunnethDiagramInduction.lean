import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Finset.Basic

open CategoryTheory CategoryTheory.Limits Opposite
universe u
namespace Specs.GeoVolumeTwo.KunnethDiagramInduction

def SkType := ∀ {D k : Type u} [CompleteLattice D] [Field k],
  D → ModuleCat.{u} k → (Dᵒᵖ ⥤ ModuleCat.{u} k)

def sk {D k : Type u} [CompleteLattice D] [Field k] (L : D) (R : ModuleCat.{u} k) :
    Dᵒᵖ ⥤ ModuleCat.{u} k where
  obj W := ModuleCat.of k (PLift (L ≤ W.unop) → R)
  map f := ModuleCat.ofHom
    { toFun := fun x h => x ⟨h.down.trans (leOfHom f.unop)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

def Induction : Prop :=
  ∀ {D k : Type u} [CompleteLattice D] [Field k] (S : Finset D)
    (Q : (Dᵒᵖ ⥤ ModuleCat.{u} k) → Prop),
    (∀ P : Dᵒᵖ ⥤ ModuleCat.{u} k, (∀ W ∈ S, IsZero (P.obj (op W))) → Q P) →
    (∀ L ∈ S, ∀ R : ModuleCat.{u} k, Q (sk L R)) →
    (∀ T : ShortComplex (Dᵒᵖ ⥤ ModuleCat.{u} k), T.ShortExact →
      (Q T.X₁ → Q T.X₂ → Q T.X₃) ∧ (Q T.X₁ → Q T.X₃ → Q T.X₂) ∧
      (Q T.X₂ → Q T.X₃ → Q T.X₁)) →
    ∀ P, Q P

end Specs.GeoVolumeTwo.KunnethDiagramInduction
