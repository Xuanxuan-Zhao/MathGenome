import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotLocal

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based
open Motivic Relations MotSite SSet.HomotopyCategory
variable {A C D : SSet.{u+1}}

def Terminal (t : Vertex C) : Prop := ∀ x, Contractible (mappingSpace x t)
def Initial (t : Vertex C) : Prop := ∀ x, Contractible (mappingSpace t x)
abbrev Under (t : Vertex C) := paths (SSet.const (X := C) t) (𝟙 C)
abbrev forget (t : Vertex C) : Under t ⟶ C := first _ _
abbrev sectionMap (t : Vertex C) : Under t ⟶ Mapping Δ[1] C := second _ _

/-- Universal arrows witnessed by a natural unit. -/
def Adj (L : A ⟶ C) (R : C ⟶ A) : Prop :=
  ∃ η : A ⟶ Mapping Δ[1] A, η ≫ evalAt _ 1 0 = 𝟙 _ ∧ η ≫ evalAt _ 1 1 = L ≫ R ∧
    ∀ x : Vertex A, ∃ c : Vertex (paths (SSet.const x) R),
      c.val.1 = L.app _ x ∧ c.val.2 = η.app _ x ∧ Initial c

def Separate (F : C ⊗ C ⟶ D) : Prop :=
  ∀ x : Vertex C, Preserves.{u+1,u} (lift (SSet.const x) (𝟙 C) ≫ F) ∧
    Preserves.{u+1,u} (lift (𝟙 C) (SSet.const x) ≫ F)

namespace Expected
def adjointPreserves : Prop :=
  ∀ {A C : SSet.{u+1}} [A.Quasicategory] [C.Quasicategory]
    {L : A ⟶ C} {R : C ⟶ A}, Adj L R → Preserves.{u+1,u} L

def productSeparate : Prop :=
  ∀ {k : Type u} [Field k] (_M : Model k) (p : P k ⊗ P k ⟶ P k),
    Adj (lift (𝟙 _) (𝟙 _)) p → Separate p
end Expected
end GeoVolumeTwo.Mot.Based
