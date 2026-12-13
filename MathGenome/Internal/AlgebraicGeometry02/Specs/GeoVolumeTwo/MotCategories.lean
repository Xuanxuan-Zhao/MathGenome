import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRelations
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCompact

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.SmallCategories

/-- Take the core in the parameter direction only. In particular the objects
at level one are arbitrary arrows, with no invertibility test on the arrow. -/
def invertible {C : SSet.{u}} (a : C _⦋1⦌) : Prop :=
  IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' a))

def core (C : SSet.{u}) : C.Subcomplex where
  obj n := { x | ∀ a : ⦋1⦌ ⟶ n.unop,
    invertible (C.map a.op x) }
  map := by
    intro n m f x hx a
    change invertible (C.map a.op (C.map f x))
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact hx (a ≫ f.unop)

abbrev level (m : ℕ) (C : SSet.{u}) := (core (Mapping Δ[m] C)).toSSet

/-- Postcomposition on mapping spaces in the coherent nerve. -/
def Tests (d : ℕ → Vertex Categories.{u}) (a : Relations.Arrow Categories.{u}) : Prop :=
  ∀ m, ∃ (p : mappingSpace (d m) (Categories.δ 1 a) ⟶ mappingSpace (d m) (Categories.δ 0 a))
    (h : mappingSpace (d m) (Categories.δ 1 a) ⟶ Mapping Δ[2] Categories),
    WeakEquivalence p ∧ h ≫ edgeRestriction _ 2 = forgetEndpoints _ _ ∧
    h ≫ edgeRestriction _ 0 = SSet.const (Named (SSet.yonedaEquiv.symm a)) ∧
    h ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _

namespace Expected

def objects : Prop :=
  ∀ C : SSet.{u}, C.Quasicategory → ∃ x : Vertex Categories.{u}, underlying x = C

def presentable : Prop := Presentable.{u+1,u} Categories.{u}

def levels : Prop :=
  ∃ d : ℕ → Vertex Categories.{u}, (∀ m, underlying (d m) = Δ[m]) ∧
    ∀ m (x : Vertex Categories.{u}), (level m (underlying x)).KanComplex ∧
      ∃ e : mappingSpace (d m) x ⟶ SSet.uliftFunctor.{u+1,u}.obj (level m (underlying x)),
        WeakEquivalence e

def detection : Prop :=
  ∀ d : ℕ → Vertex Categories.{u}, (∀ m, underlying (d m) = Δ[m]) →
    ∀ a : Relations.Arrow Categories.{u},
      (Tests d a ↔ IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' a))) ∧
      (IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' a)) ↔
        CategoricalEquivalence (edgeFunctor a))

end Expected
end GeoVolumeTwo.Mot.SmallCategories
