import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Pointed
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.WideComposition
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.QEquivalence

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Opposite
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08.Operadic
universe u
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
attribute [local instance] uliftCategory
abbrev Base := Nerve (ULift.{u} FinStar)
abbrev pt (m : FinStar) : Base.{u} _⦋0⦌ := nerveEquiv.symm (ULift.up m)
variable {E V : SSet.{u}} (p : E ⟶ Base) {x y : E _⦋0⦌} {m n : FinStar}

abbrev arity (x : E _⦋0⦌) : FinStar := (nerveEquiv (p.app _ x)).down
def arrow (e : Edge x y) : arity p x ⟶ arity p y := nerve.homEquiv (e.map p)
def line (a : m ⟶ n) : Δ[1] ⟶ Base.{u} :=
  yonedaEquiv.symm (nerve.edgeMk (x := ULift.up m) (y := ULift.up n) a).edge

def fiber (m : FinStar) := (Subcomplex.ofSimplex (pt m)).preimage p

/-- The entire prism projects to the prescribed arrow, constant in the parameter. -/
def relative (x y : E _⦋0⦌) (a : m ⟶ n) : (WideMap x y).Subcomplex where
  obj i := { d | d.val ≫ p = snd _ _ ≫ line a }
  map {i j} h := by
    intro d hd
    change d.val ≫ p = snd _ _ ≫ line a at hd
    change (stdSimplex.map h.unop ▷ Δ[1] ≫ d.val) ≫ p = snd _ _ ≫ line a
    rw [Category.assoc, hd]
    simp

abbrev M (x y : E _⦋0⦌) (a : m ⟶ n) := (relative p x y a).toSSet

open WideComposition
/-- Represent composition by the long side of a lift through the short sides. -/
def composite {T : SSet.{u}} {x y z : E _⦋0⦌}
    (f : T ⟶ WideMap x y) (g : T ⟶ WideMap y z) (h : T ⟶ WideMap x z) : Prop :=
  ∃ d : T ⟶ Tri x y z, d ≫ short x y z = lift f g ∧ d ≫ long x y z = h

def fixes {T : SSet.{u}} (e : Edge x y) (f : T ⟶ WideMap x y) : Prop :=
  ∃ v : (WideMap x y) _⦋0⦌, v.val = snd _ _ ≫ yonedaEquiv.symm e.edge ∧ f = SSet.const v

def CoCartesian (e : Edge x y) : Prop :=
  ∀ (z : E _⦋0⦌) (b : arity p y ⟶ arity p z),
    ∃ (f : M p y z b ⟶ WideMap x y)
      (h : M p y z b ⟶ M p x z (arrow p e ≫ b)),
      fixes e f ∧ composite f (relative p y z b).ι (h ≫ (relative p x z _).ι) ∧
        SimplicialHomotopyEquivalence h

def InertEdge (e : Edge x y) : Prop := IsInert (arrow p e) ∧ CoCartesian p e

def HasLift (x : E _⦋0⦌) (a : arity p x ⟶ n) : Prop :=
  ∃ (y : E _⦋0⦌) (e : Edge x y), yonedaEquiv.symm e.edge ≫ p = line a ∧ CoCartesian p e

open Limits
abbrev powers (n : FinStar) := ∏ᶜ fun _ : Fin n.size => (fiber p ⟨1⟩).toSSet

def MappingSegal : Prop :=
  ∀ (y : E _⦋0⦌) (ys : Fin (arity p y).size → E _⦋0⦌)
    (e : ∀ j, Edge y (ys j)),
    (∀ j, yonedaEquiv.symm (e j).edge ≫ p = line (rho (n := arity p y) j) ∧
      CoCartesian p (e j)) →
    ∀ (x : E _⦋0⦌) (a : arity p x ⟶ arity p y),
    let B := fun j : Fin (arity p y).size => M p x (ys j) (a ≫ rho j)
    ∃ h : M p x y a ⟶ ∏ᶜ B, SimplicialHomotopyEquivalence h ∧
      ∀ j, ∃ g : M p x y a ⟶ WideMap y (ys j), fixes (e j) g ∧
        composite (relative p x y a).ι g
          (h ≫ Pi.π B j ≫ (relative p x (ys j) (a ≫ rho j)).ι)

/-- Each coordinate is induced by a natural family of coCartesian lifts. -/
def FiberSegal : Prop :=
  ∀ n : FinStar,
    ∃ (_ : Quasicategory (fiber p n).toSSet) (_ : Quasicategory (powers p n))
      (F : (fiber p n).toSSet ⟶ powers p n),
      CategoricalEquivalence F ∧ ∀ j : Fin n.size,
      let G := F ≫ Pi.π (fun _ : Fin n.size => (fiber p ⟨1⟩).toSSet) j ≫ (fiber p ⟨1⟩).ι
      ∃ H : (fiber p n).toSSet ⊗ Δ[1] ⟶ E,
        ι₀ ≫ H = (fiber p n).ι ∧ ι₁ ≫ H = G ∧ H ≫ p = snd _ _ ≫ line (rho (n := n) j) ∧
        ∀ t : (fiber p n).toSSet _⦋0⦌,
          ∃ e : Edge ((fiber p n).ι.app _ t) (G.app _ t),
            yonedaEquiv.symm e.edge = lift (SSet.const t) (𝟙 Δ[1]) ≫ H ∧ CoCartesian p e

def InfinityOperad : Prop :=
  Quasicategory E ∧
  (∀ (x : E _⦋0⦌) (n : FinStar) (a : arity p x ⟶ n), IsInert a → HasLift p x a) ∧
  MappingSegal p ∧ FiberSegal p

def SymmetricMonoidal : Prop :=
  InfinityOperad p ∧ ∀ (x : E _⦋0⦌) (n : FinStar) (a : arity p x ⟶ n), HasLift p x a

variable (q : V ⟶ Base.{u})
def PreservesInert (F : E ⟶ V) : Prop :=
  ∀ {x y : E _⦋0⦌} (e : Edge x y), InertEdge p e → InertEdge q (e.map F)

/-- Parameterized functors over the base, with an optional vertex predicate. -/
def funTests (R : (E ⟶ V) → Prop) : Tests V where
  shape := stdSimplex ⋙ tensorLeft E
  holds i d := d ≫ q = fst _ _ ≫ p ∧
    ∀ t : (Std i) _⦋0⦌, R (lift (𝟙 E) (SSet.const t) ≫ d)
  stable := by
    intro i j h d hd
    obtain ⟨he, hv⟩ := hd
    change (E ◁ stdSimplex.map h ≫ d) ≫ q = fst _ _ ≫ p ∧ _
    constructor
    · rw [Category.assoc, he]
      simp
    · intro t
      change R (lift (𝟙 E) (SSet.const t) ≫ E ◁ stdSimplex.map h ≫ d)
      rw [← Category.assoc]
      simpa using hv ((stdSimplex.map h).app _ t)

def FunOver := (funTests p q (fun _ => True)).space
def InertFun := (funTests p q (PreservesInert p q)).space
end Specs.JointFoundations.FND08.Operadic

namespace Specs.JointFoundations.FND08.Operadic
universe u
def BaseType := SSet.{u}
def relativeType := ∀ {E : SSet.{u}}, (E ⟶ Base) → ∀ {m n : FinStar} (x y : E _⦋0⦌),
    (m ⟶ n) → (WideMap x y).Subcomplex
def fiberType := ∀ {E : SSet.{u}}, (E ⟶ Base) → FinStar → E.Subcomplex
def CoCartesianType := ∀ {E : SSet.{u}}, (E ⟶ Base) → ∀ {x y : E _⦋0⦌}, Edge x y → Prop
def InertEdgeType := CoCartesianType.{u}
def MappingSegalType := ∀ {E : SSet.{u}}, (E ⟶ Base) → Prop
def FiberSegalType := MappingSegalType.{u}
def InfinityOperadType := MappingSegalType.{u}
def SymmetricMonoidalType := MappingSegalType.{u}
def PreservesInertType := ∀ {E V : SSet.{u}}, (E ⟶ Base) → (V ⟶ Base) → (E ⟶ V) → Prop
def FunOverType := ∀ {E V : SSet.{u}}, (E ⟶ Base) → (V ⟶ Base) → SSet.{u}
def InertFunType := FunOverType.{u}
end Specs.JointFoundations.FND08.Operadic
