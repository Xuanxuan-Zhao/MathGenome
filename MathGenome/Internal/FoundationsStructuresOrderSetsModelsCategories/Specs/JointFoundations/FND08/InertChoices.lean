import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.InfinityOperads

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Limits
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08.Choices
open Operadic WideComposition
universe u
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {E T : SSet.{u}} {x y z w : E _⦋0⦌}

def units : Prop :=
  ∀ {E T : SSet.{u}} [Quasicategory E] {x y : E _⦋0⦌}
    (f h : T ⟶ WideMap x y),
    ( (∃ i : T ⟶ WideMap x x, fixes (.id x) i ∧ composite i f h) ∨
      (∃ i : T ⟶ WideMap y y, fixes (.id y) i ∧ composite f i h) ) →
      SimpliciallyHomotopic h f

def associativity : Prop :=
  ∀ {E T : SSet.{u}} [Quasicategory E] {x y z w : E _⦋0⦌}
    (f : T ⟶ WideMap x y) (g : T ⟶ WideMap y z) (h : T ⟶ WideMap z w)
    (u : T ⟶ WideMap x z) (v : T ⟶ WideMap y w) (l r : T ⟶ WideMap x w),
    composite f g u → composite g h v → composite u h l → composite f v r →
    SimpliciallyHomotopic l r

variable (p : E ⟶ Base) [Quasicategory E]
/-- Explicit two-sided inverse over the identity. The inverse triangles lie in
the fiber since their images in the ordinary nerve have identity short sides. -/
def vertical (n : FinStar) (e : Edge y z) : Prop :=
  yonedaEquiv.symm e.edge ≫ p = line (𝟙 n) ∧
  ∃ d : Edge z y, yonedaEquiv.symm d.edge ≫ p = line (𝟙 n) ∧
    Nonempty (Edge.CompStruct e d (.id y)) ∧ Nonempty (Edge.CompStruct d e (.id z))

def comparison : Prop :=
  ∀ {E : SSet.{u}} [Quasicategory E] (p : E ⟶ Base)
    {x y z : E _⦋0⦌} {m n : FinStar} (a : m ⟶ n) (e : Edge x y) (f : Edge x z),
    yonedaEquiv.symm e.edge ≫ p = line a → yonedaEquiv.symm f.edge ≫ p = line a →
    CoCartesian p e → CoCartesian p f →
    ∃ c : Edge y z, vertical p n c ∧ Nonempty (Edge.CompStruct e c f)

def post (a : arity p x ⟶ arity p y) (c : Edge y z)
    (h : M p x y a ⟶ M p x z a) : Prop :=
  ∃ g : M p x y a ⟶ WideMap y z, fixes c g ∧
    composite (relative p x y a).ι g (h ≫ (relative p x z a).ι)

def postEquivalence : Prop :=
  ∀ {E : SSet.{u}} [Quasicategory E] (p : E ⟶ Base)
    {x y z : E _⦋0⦌} {n : FinStar} (c : Edge y z), vertical p n c →
    ∀ a : arity p x ⟶ arity p y,
    (∃ h, post p a c h) ∧ ∀ h, post p a c h → SimplicialHomotopyEquivalence h

abbrev Index (y : E _⦋0⦌) := Fin (arity p y).size
def projections (y : E _⦋0⦌) (ys : Index p y → E _⦋0⦌)
    (e : ∀ j, Edge y (ys j)) : Prop :=
  ∀ j, yonedaEquiv.symm (e j).edge ≫ p = line (rho (n := arity p y) j) ∧ CoCartesian p (e j)

def test (y : E _⦋0⦌) (ys : Index p y → E _⦋0⦌)
    (e : ∀ j, Edge y (ys j)) (x : E _⦋0⦌) (a : arity p x ⟶ arity p y) : Prop :=
  let B := fun j : Index p y => M p x (ys j) (a ≫ rho j)
  ∃ h : M p x y a ⟶ ∏ᶜ B, SimplicialHomotopyEquivalence h ∧
    ∀ j, ∃ g : M p x y a ⟶ WideMap y (ys j), fixes (e j) g ∧
      composite (relative p x y a).ι g
        (h ≫ Pi.π B j ≫ (relative p x (ys j) (a ≫ rho j)).ι)

def realizes {I : Type} (ys ts : I → E _⦋0⦌) : Prop :=
  ∀ j, ∃ c : Edge (ys j) (ts j), vertical p ⟨1⟩ c

def independence : Prop :=
  ∀ {E : SSet.{u}} [Quasicategory E] (p : E ⟶ Base)
    (y : E _⦋0⦌) (ys zs : Index p y → E _⦋0⦌)
    (e : ∀ j, Edge y (ys j)) (f : ∀ j, Edge y (zs j)),
    projections p y ys e → projections p y zs f →
    (∀ (x : E _⦋0⦌) (a : arity p x ⟶ arity p y), test p y ys e x a ↔ test p y zs f x a) ∧
    (∀ ts, realizes p ys ts ↔ realizes p zs ts)
end Specs.JointFoundations.FND08.Choices
