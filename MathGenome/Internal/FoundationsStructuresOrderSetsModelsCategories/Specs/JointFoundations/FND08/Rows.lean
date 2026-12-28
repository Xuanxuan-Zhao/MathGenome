import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanTestLaws
import Mathlib.Logic.Equiv.Fin.Basic

open CategoryTheory
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08
universe u
namespace Rows
variable (r : ℕ) [NeZero r]

def ord (a : SimplexCategory) := ⦋r * (a.len + 1) - 1⦌

def index (a : SimplexCategory) :
    Fin r × Fin (a.len + 1) ≃ Fin ((ord r a).len + 1) :=
  finProdFinEquiv.trans (finCongr (Nat.sub_add_cancel
    (Nat.mul_pos (NeZero.pos r) (Nat.succ_pos a.len))).symm)

lemma index_le (a : SimplexCategory) (h k : Fin r) (i j : Fin (a.len+1)) :
    index r a (h,i) ≤ index r a (k,j) ↔ h < k ∨ h = k ∧ i ≤ j := by
  change i.val + (a.len+1)*h.val ≤ j.val + (a.len+1)*k.val ↔ _
  have aux (x y : Fin r) (e : x < y) :
      (a.len+1)*x.val + (a.len+1) ≤ (a.len+1)*y.val := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ e
  rcases lt_trichotomy h k with e|rfl|e
  · have := aux _ _ e
    omega
  · omega
  · have := aux _ _ e
    omega

variable {a b : SimplexCategory}
def repeatMap (f : a ⟶ b) : ord r a ⟶ ord r b :=
  SimplexCategory.Hom.mk {
    toFun := fun x => index r b (Prod.map id f.toOrderHom ((index r a).symm x))
    monotone' := by
      intro x y
      obtain ⟨⟨h,i⟩,rfl⟩ := (index r a).surjective x
      obtain ⟨⟨k,j⟩,rfl⟩ := (index r a).surjective y
      simp only [Equiv.symm_apply_apply, Prod.map_apply, id_eq, index_le]
      exact Or.imp_right (And.imp_right (fun e => f.toOrderHom.monotone e))
  }

@[simp] lemma repeat_apply (f : a ⟶ b) (h : Fin r) (i : Fin (a.len+1)) :
    (repeatMap r f).toOrderHom (index r a (h,i)) =
      index r b (h,f.toOrderHom i) := by
  change index r b (Prod.map id f.toOrderHom ((index r a).symm (index r a (h,i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

def ordinalFunctor : SimplexCategory ⥤ SimplexCategory where
  obj := ord r
  map := repeatMap r
  map_id a := by
    ext x
    obtain ⟨⟨h,i⟩,rfl⟩ := (index r a).surjective x
    simp
  map_comp {a b c} f g := by
    ext x
    obtain ⟨⟨h,i⟩,rfl⟩ := (index r a).surjective x
    simp

def last : 𝟭 SimplexCategory ⟶ ordinalFunctor r where
  app a := SimplexCategory.Hom.mk {
    toFun := fun i => index r a (⟨r-1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩,i)
    monotone' := fun i j h => (index_le r a _ _ i j).2 (.inr ⟨rfl,h⟩)
  }
  naturality a b f := by
    ext i : 3
    exact (repeat_apply r f _ i).symm
end Rows

def subdivisionType := ∀ (r : ℕ) [NeZero r], SSet.{u} ⥤ SSet.{u}
def subdivision (r : ℕ) [NeZero r] : SSet.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringLeft _ _ _).obj (Rows.ordinalFunctor r).op

def lastRowType := ∀ (r : ℕ) [NeZero r], subdivision r ⟶ 𝟭 SSet.{u}
def lastRow (r : ℕ) [NeZero r] : subdivision r ⟶ 𝟭 SSet.{u} where
  app X := Functor.whiskerRight (NatTrans.op (Rows.last r)) X
  naturality X Y f := by
    ext n x
    exact ConcreteCategory.congr_hom (f.naturality ((NatTrans.op (Rows.last r)).app n)).symm x

def lastRowKanTestType : Prop :=
  ∀ (r : ℕ) [NeZero r] (P : SSet.{u}) [P.Finite], KanTest ((lastRow r).app P)
end Specs.JointFoundations.FND08
