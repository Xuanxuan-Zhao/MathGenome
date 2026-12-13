import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCategories
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotInversionDescent
open Mot Mot.Relations SSet
namespace Interface
abbrev Arr (C : SSet.{u}) := Mapping Δ[1] C
abbrev Tri (C : SSet.{u}) := Mapping Δ[2] C
abbrev src (C : SSet.{u}) := evalAt C 1 0
abbrev tgt (C : SSet.{u}) := evalAt C 1 1
abbrev Good {C : SSet.{u}} (e : Arrow C) := SmallCategories.invertible e
variable {A B C E : SSet.{u}}
def fullPart (W : Vertex A → Prop) : A.Subcomplex where
  obj n := { x | ∀ j : ⦋0⦌ ⟶ n.unop, W (A.map j.op x) }
  map := by
    intro n m i x h j
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
    exact h (j ≫ i.unop)
def rawEdge (a : Vertex (Arr C)) : Arrow C :=
  SSet.yonedaEquiv ((ρ_ _).inv ≫ uncurry (SSet.const (X := 𝟙_ SSet) a))
def edgeMap {x y : Vertex Categories.{u}} (e : Edge x y) : underlying x ⟶ underlying y :=
  eqToHom (congrArg underlying e.src_eq.symm) ≫ edgeFunctor e.edge ≫
    eqToHom (congrArg underlying e.tgt_eq)
end Interface
open Interface
namespace Cores
variable {A B E : SSet.{u}}
def sends (L : A ⟶ B) (F : A ⟶ E) :=
  ∀ a : Relations.Arrow A, Good (L.app _ a) → Good (F.app _ a)
end Cores
namespace Localization
variable {A B C : SSet.{u}}

structure Data (p : A ⟶ B) where
  right : B ⟶ A
  unit : A ⟶ Arr A
  start : unit ≫ src A = 𝟙 A
  finish : unit ≫ tgt A = p ≫ right
  inverted : ∀ x, Good (p.app _ (component unit x))
  counit : B ⟶ Arr B
  left : counit ≫ src B = 𝟙 B
  rightEnd : counit ≫ tgt B = right ≫ p
  good : ∀ x, Good (component counit x)
end Localization
namespace Relative
variable {C T U : SSet.{u}} {x y z : Vertex C}

def part (x z : Vertex C) (P : Vertex (Arr C) → Prop) :=
  fullPart (fun a : Vertex (mappingSpace x z) => P a.val.2)

def Classifies (x y z : Vertex C) (p : Vertex (Arr C)) (P : Vertex (Arr C) → Prop) : Prop :=
  ∃ (e : mappingSpace y z ⟶ (part x z P).toSSet) (a : mappingSpace y z ⟶ Tri C),
    Mot.WeakEquivalence e ∧ a ≫ edgeRestriction C 2 = SSet.const p ∧
    a ≫ edgeRestriction C 0 = forgetEndpoints _ _ ∧
    a ≫ edgeRestriction C 1 = e ≫ (part x z P).ι ≫ forgetEndpoints _ _
end Relative
namespace Components
open Cores GeoVolumeTwo.MotInversionDescent.Localization
variable {A B D : Vertex Categories.{u}}

def Eligible (p : Edge A B) (D : Vertex Categories.{u}) (a : Vertex (Arr Categories.{u})) :=
  ∀ f : Edge A D, f.edge = rawEdge a → sends (edgeMap p) (edgeMap f)

def Precomposition : Prop :=
  ∀ {A B : Vertex Categories.{u}} (p : Edge A B), Data (edgeMap p) →
    ∀ D : Vertex Categories.{u}, Relative.Classifies A B D
      (Named (SSet.yonedaEquiv.symm p.edge)) (Eligible p D)
end Components
end GeoVolumeTwo.MotInversionDescent
