import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Slices
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Nerve

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Opposite
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08.MappingSpan
open Blocks
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u v
variable {X Y : SSet.{u}}

abbrev front (i : SimplexCategory) := stdSimplex.{u}.map (left i ⦋0⦌)
abbrev tip (i : SimplexCategory) := stdSimplex.{u}.map (right i ⦋0⦌)

/-- A cone of arrows to y, ending in the identity, with source x on its front. -/
def tests (x y : X _⦋0⦌) : Tests X where
  shape := {
    obj i := Std (cat i ⦋0⦌) ⊗ Δ[1]
    map f := stdSimplex.map (block f (𝟙 ⦋0⦌)) ▷ Δ[1]
    map_id _ := by simp
    map_comp _ _ := by simp [← comp_whiskerRight, ← Functor.map_comp] }
  holds i z := front i ≫ ι₀ ≫ z = SSet.const x ∧
    ι₁ ≫ z = SSet.const y ∧ tip i ▷ Δ[1] ≫ z = SSet.const y
  stable := by
    intro i j f z h
    obtain ⟨a,b,c⟩ := h
    constructor
    · rw [ι₀_comp_assoc, ← Category.assoc, ← Functor.map_comp, left_block,
        Functor.map_comp, Category.assoc, a, comp_const]
    constructor
    · rw [ι₁_comp_assoc,b,comp_const]
    · rw [← Category.assoc, ← comp_whiskerRight, ← Functor.map_comp, right_block,
        Category.id_comp (right j ⦋0⦌),c]

abbrev Apex (x y : X _⦋0⦌) := (tests x y).space

variable (x y : X _⦋0⦌)
def wide : Apex x y ⟶ WideMap x y :=
  Tests.change (tests x y) (wideTests x y)
    { app i := front i ▷ Δ[1]
      naturality i j f := by
        change stdSimplex.map f ▷ _ ≫ front j ▷ _ = front i ▷ _ ≫ stdSimplex.map _ ▷ _
        simp [front, ← comp_whiskerRight, ← Functor.map_comp] } (𝟙 X) (by
      rintro i z ⟨a,b,c⟩
      constructor
      · change ι₀ ≫ front i ▷ _ ≫ z ≫ 𝟙 X = _
        rw [Category.comp_id,ι₀_comp_assoc,a]
      · change ι₁ ≫ front i ▷ _ ≫ z ≫ 𝟙 X = _
        rw [Category.comp_id,ι₁_comp_assoc,b,comp_const])

def rightMap : Apex x y ⟶ MapR x y :=
  Tests.change (tests x y) (rightTests x y)
    { app _ := ι₀
      naturality _ _ f := (ι₀_comp _).symm } (𝟙 X) (by
      rintro i z ⟨a,b,c⟩
      constructor
      · change front i ≫ ι₀ ≫ z ≫ 𝟙 X = _
        rw [Category.comp_id,a]
      · change tip i ≫ ι₀ ≫ z ≫ 𝟙 X = _
        rw [Category.comp_id,← ι₀_comp_assoc,c,comp_const])

def post (p : X ⟶ Y) : Apex x y ⟶ Apex (p.app _ x) (p.app _ y) :=
  Tests.post _ _ p rfl (by
    rintro i z ⟨a,b,c⟩
    erw [eqToHom_refl,NatTrans.id_app,Category.id_comp]
    exact ⟨by rw [← Category.assoc (ι₀),← Category.assoc,a,const_comp],
      by rw [← Category.assoc,b,const_comp], by rw [← Category.assoc,c,const_comp]⟩)

def Good (f : X ⟶ Y) := IsTrivialKanFibration f ∧ WeakHomotopyEquivalence f

def total : Prop :=
  (∀ {X : SSet.{u}} [Quasicategory X] (x y : X _⦋0⦌),
    Good (wide x y) ∧ Good (rightMap x y)) ∧
  (∀ {X Y : SSet.{u}} (x y : X _⦋0⦌) (p : X ⟶ Y),
    post x y p ≫ wide _ _ = wide x y ≫ WideMapPost x y p ∧
    post x y p ≫ rightMap _ _ = rightMap x y ≫ MapRPost x y p)

def over {T : SSet.{u}} (P : T _⦋0⦌ → Prop) : T.Subcomplex where
  obj i := {a | ∀ f : ⦋0⦌ ⟶ i.unop, P (T.map f.op a)}
  map h := by
    intro a ha f
    simpa using ha (f ≫ h.unop)

def wideEdge (s : (WideMap x y) _⦋0⦌) : Δ[1] ⟶ X :=
  lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 _) ≫ s.val

def rightEdge (s : (MapR x y) _⦋0⦌) : Δ[1] ⟶ X := s.val

def restricted : Prop :=
  ∀ {C : Type u} [Category.{v} C] {E : SSet.{max u v}} [Quasicategory E]
    (x y : E _⦋0⦌) (p : E ⟶ nerve C) (a : Δ[1] ⟶ nerve C),
    let W := over (fun s => wideEdge x y s ≫ p = a)
    let R := over (fun s => rightEdge x y s ≫ p = a)
    let D := W.preimage (wide x y)
    D = R.preimage (rightMap x y) ∧
    ∃ (l : (D : SSet) ⟶ W) (r : (D : SSet) ⟶ R),
      l ≫ W.ι = D.ι ≫ wide x y ∧ r ≫ R.ι = D.ι ≫ rightMap x y ∧ Good l ∧ Good r

end Specs.JointFoundations.FND08.MappingSpan
