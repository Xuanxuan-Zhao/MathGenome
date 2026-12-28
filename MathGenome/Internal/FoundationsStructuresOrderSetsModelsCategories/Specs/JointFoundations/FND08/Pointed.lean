import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Categories

open CategoryTheory
namespace Specs.JointFoundations.FND08

/-- Object labels for the skeleton of finite pointed sets. -/
structure FinStar where
  size : Nat

def FinStarType := Type
abbrev FinStarValue := FinStar
def pointedSetType := FinStar → Type
abbrev pointedSet (m : FinStar) := Option (Fin m.size)

def pointedMapType := FinStar → FinStar → Type
abbrev pointedMap (m n : FinStar) :=
  { f : pointedSet m → pointedSet n // f none = none }

def pointedCategoryType := CategoryData.{0,0} FinStar
instance pointedCategory : Category.{0} FinStar where
  Hom := pointedMap
  id _ := ⟨id, rfl⟩
  comp f g := ⟨g.val ∘ f.val, by simp [f.property, g.property]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def pointedFiberType :=
  ∀ {m n : FinStar}, (m ⟶ n) → Fin n.size → Type
abbrev pointedFiber {m n : FinStar} (f : m ⟶ n) (j : Fin n.size) :=
  { i : Fin m.size // f.val (some i) = some j }

def IsInertType := ∀ {m n : FinStar}, (m ⟶ n) → Prop
def IsInert {m n : FinStar} (f : m ⟶ n) : Prop :=
  ∀ j : Fin n.size, ∃! i : pointedSet m, f.val i = some j

def IsActiveType := ∀ {m n : FinStar}, (m ⟶ n) → Prop
def IsActive {m n : FinStar} (f : m ⟶ n) : Prop :=
  ∀ i : pointedSet m, f.val i = none ↔ i = none

def rhoType := ∀ {n : FinStar}, Fin n.size → (n ⟶ FinStar.mk 1)
def rho {n : FinStar} (j : Fin n.size) : n ⟶ FinStar.mk 1 :=
  ⟨fun i => if i = some j then some 0 else none, by simp⟩

def rho_inertType : Prop := ∀ {n : FinStar} (j : Fin n.size), IsInert (rho j)

def compositeFiberType :=
  ∀ {m n p : FinStar} (f : m ⟶ n) (g : n ⟶ p) (k : Fin p.size),
    pointedFiber (f ≫ g) k ≃ (Σ j : pointedFiber g k, pointedFiber f j.val)

/-- Tag each input with its intermediate output. The inverse forgets the tag. -/
def compositeFiber {m n p : FinStar} (f : m ⟶ n) (g : n ⟶ p) (k : Fin p.size) :
    pointedFiber (f ≫ g) k ≃ (Σ j : pointedFiber g k, pointedFiber f j.val) where
  toFun i := by
    have h : g.val (f.val (some i.val)) = some k := i.property
    have hs : (f.val (some i.val)).isSome := by
      cases e : f.val (some i.val) with
      | none => rw [e, g.property] at h; contradiction
      | some _ => rfl
    exact ⟨⟨(f.val (some i.val)).get hs, by rw [Option.some_get]; exact h⟩, ⟨i.val, (Option.some_get hs).symm⟩⟩
  invFun x := ⟨x.2.val, by
    change g.val (f.val (some x.2.val)) = some k
    rw [x.2.property, x.1.property]⟩
  left_inv _ := rfl
  right_inv x := by
    suffices ∀ a b : (Σ j : pointedFiber g k, pointedFiber f j.val),
        a.2.val = b.2.val → a = b from this _ _ rfl
    rintro ⟨a, i⟩ ⟨b, l⟩ h
    have hab : a = b := Subtype.ext (Option.some.inj
      (i.property.symm.trans ((congrArg (fun t => f.val (some t)) h).trans l.property)))
    subst b
    exact congrArg (Sigma.mk a) (Subtype.ext h)

end Specs.JointFoundations.FND08
