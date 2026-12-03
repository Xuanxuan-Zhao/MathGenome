import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.ExactStructure
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Exact.Basic
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Preadditive.Opposite
import Mathlib.CategoryTheory.Sites.Coverage

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace KTheoryFoundations
namespace Specs.SC01Sheaves
set_option linter.checkUnivs false

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

/-- The coverage whose covering families are the singleton deflations. -/
def coverageValue (A : ExactStructureData E) : Coverage E where
  coverings X := { R | ∃ (Y : E) (p : Y ⟶ X),
    ExactStructureData.IsSecondLeg A.IsConflation p ∧ R = Presieve.singleton p }
  pullback := by
    rintro X Y f R ⟨W, p, hp, rfl⟩
    obtain ⟨P, q, r, sq, hr⟩ := A.admissibleEpi_pullback hp f
    refine ⟨Presieve.singleton r, ⟨P, r, hr, rfl⟩, ?_⟩
    rintro Z g ⟨⟩
    exact ⟨W, q, p, Presieve.singleton_self _, sq.w⟩

/-- The sieves containing at least one deflation. -/
def topologyValue (A : ExactStructureData E) : GrothendieckTopology E where
  sieves X := { S | ∃ (Y : E) (p : Y ⟶ X),
    ExactStructureData.IsSecondLeg A.IsConflation p ∧ S p }
  top_mem' X := ⟨X, 𝟙 X, A.admissibleEpi_id X, trivial⟩
  pullback_stable' := by
    rintro X Y S f ⟨W, p, hp, hS⟩
    obtain ⟨P, q, r, sq, hr⟩ := A.admissibleEpi_pullback hp f
    exact ⟨P, r, hr, show S (r ≫ f) from sq.w ▸ S.downward_closed hS q⟩
  transitive' := by
    rintro X S ⟨Y, p, hp, hS⟩ R h
    obtain ⟨Z, q, hq, hR⟩ := h hS
    exact ⟨Z, q ≫ p, A.admissibleEpi_comp hq hp, hR⟩

/-- Exactness at both nonterminal terms of the sequence of sections of a conflation. -/
def leftExactValue (A : ExactStructureData E) (F : Eᵒᵖ ⥤ AddCommGrpCat.{max u v}) : Prop :=
  ∀ ⦃S : ShortComplex E⦄, A.IsConflation S →
    Function.Injective (F.map S.g.op) ∧ Function.Exact (F.map S.g.op) (F.map S.f.op)

def additiveSheafProperty (A : ExactStructureData E) :
    ObjectProperty (Sheaf (topologyValue A) AddCommGrpCat.{max u v}) :=
  fun F => F.obj.Additive

/-- The full subcategory of abelian-group-valued sheaves on additive presheaves. -/
abbrev additiveSheavesValue (A : ExactStructureData E) :=
  (additiveSheafProperty A).FullSubcategory

def CoverageType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E],
    ExactStructureData E → Coverage E

def TopologyType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E],
    ExactStructureData E → GrothendieckTopology E

def LeftExactType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E],
    ExactStructureData E → (Eᵒᵖ ⥤ AddCommGrpCat.{max u v}) → Prop

def AdditiveSheavesType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E],
    ExactStructureData E → Type (max (u+1) (v+1))

def TopologyOfCoverage : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E), (coverageValue A).toGrothendieck = topologyValue A

def IsSheafIffLeftExact : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E) (F : Eᵒᵖ ⥤ AddCommGrpCat.{max u v}) [F.Additive],
    Presheaf.IsSheaf (topologyValue A) F ↔ leftExactValue A F

def AbelianAdditiveSheaves : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E), Nonempty (Abelian (additiveSheavesValue A))

def EpiIffLocalLifting : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E) {F G : additiveSheavesValue A} (f : F ⟶ G),
    Epi f ↔ ∀ (X : E) (s : G.obj.obj.obj (op X)),
      ∃ (Y : E) (p : Y ⟶ X), ExactStructureData.IsSecondLeg A.IsConflation p ∧
        ∃ t : F.obj.obj.obj (op Y), f.hom.hom.app (op Y) t = G.obj.obj.map p.op s

end Specs.SC01Sheaves
end KTheoryFoundations
