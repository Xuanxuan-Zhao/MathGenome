import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Subobject.Basic

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v

namespace KTheoryFoundations.Specs.D04Serre

variable {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A)

abbrev subcategory := P.FullSubcategory
abbrev inclusion : subcategory P ⥤ A := P.ι

variable [P.IsSerreClass]

abbrev quotient := P.isoModSerre.Localization
noncomputable abbrev quotientFunctor : A ⥤ quotient P := P.isoModSerre.Q

noncomputable instance quotientAbelian : Abelian (quotient P) :=
  ObjectProperty.SerreClassLocalization.abelian (quotientFunctor P) P

instance quotientPreservesFiniteLimits : PreservesFiniteLimits (quotientFunctor P) :=
  ObjectProperty.SerreClassLocalization.preservesFiniteLimits (quotientFunctor P) P

instance quotientPreservesFiniteColimits : PreservesFiniteColimits (quotientFunctor P) :=
  ObjectProperty.SerreClassLocalization.preservesFiniteColimits (quotientFunctor P) P

/-- The domain is a subobject of M with Serre quotient. The codomain is a
quotient of N by a Serre subobject, presented by its epimorphism. -/
structure Stage (M N : A) where
  source : A
  target : A
  inclusion : source ⟶ M
  projection : N ⟶ target
  [mono_inclusion : Mono inclusion]
  [epi_projection : Epi projection]
  source_quotient : P (cokernel inclusion)
  target_kernel : P (kernel projection)

attribute [instance] Stage.mono_inclusion Stage.epi_projection

/-- A transition shrinks the domain and further quotients the codomain. -/
structure Refinement {M N : A} (S T : Stage P M N) where
  restrict : T.source ⟶ S.source
  descend : S.target ⟶ T.target
  restrict_inclusion : restrict ≫ S.inclusion = T.inclusion
  projection_descend : S.projection ≫ descend = T.projection

namespace Stage

variable {P} {M N : A} (S : Stage P M N)

/-- The object at a stage is the Hom group in A. -/
abbrev Hom := S.source ⟶ S.target

lemma inclusion_mem : P.isoModSerre S.inclusion :=
  P.isoModSerre_of_mono _ S.source_quotient

lemma projection_mem : P.isoModSerre S.projection :=
  P.isoModSerre_of_epi _ S.target_kernel

/-- Evaluate a representative by inverting the two structure maps. -/
noncomputable def evaluate (g : S.Hom) :
    (quotientFunctor P).obj M ⟶ (quotientFunctor P).obj N :=
  (Localization.isoOfHom (quotientFunctor P) _ S.inclusion S.inclusion_mem).inv ≫
    (quotientFunctor P).map g ≫
    (Localization.isoOfHom (quotientFunctor P) _ S.projection S.projection_mem).inv

end Stage

namespace Refinement

variable {P} {M N : A} {S T : Stage P M N}

/-- Transition on Hom groups by restriction and postcomposition. -/
def hom (r : Refinement P S T) : S.Hom →+ T.Hom where
  toFun g := r.restrict ≫ g ≫ r.descend
  map_zero' := by simp
  map_add' _ _ := by simp [Preadditive.comp_add, Preadditive.add_comp]

end Refinement

/-- The category of stages and their restriction and quotient transitions. -/
instance stageCategory {M N : A} : Category (Stage P M N) where
  Hom := Refinement P
  id S := ⟨𝟙 S.source, 𝟙 S.target, by simp, by simp⟩
  comp r t :=
    ⟨t.restrict ≫ r.restrict, r.descend ≫ t.descend,
      by rw [Category.assoc, r.restrict_inclusion, t.restrict_inclusion],
      by rw [← Category.assoc, r.projection_descend, t.projection_descend]⟩
  id_comp := by
    rintro _ _ ⟨a, b, ha, hb⟩
    simp
  comp_id := by
    rintro _ _ ⟨a, b, ha, hb⟩
    simp
  assoc := by
    rintro _ _ _ _ ⟨a, b, ha, hb⟩ ⟨c, d, hc, hd⟩ ⟨e, f, he, hf⟩
    simp [Category.assoc]

/-- The diagram whose transition homomorphisms restrict and postcompose. -/
def homDiagram (M N : A) : Stage P M N ⥤ AddCommGrpCat.{max u v} where
  obj S := AddCommGrpCat.of (ULift.{u} S.Hom)
  map r := AddCommGrpCat.ofHom
    { toFun := fun g => ⟨Refinement.hom r g.down⟩
      map_zero' := ULift.ext (map_zero r.hom)
      map_add' x y := ULift.ext (map_add r.hom x.down y.down) }
  map_id _ := by
    apply AddCommGrpCat.ext
    intro g
    apply ULift.ext
    change 𝟙 _ ≫ g.down ≫ 𝟙 _ = g.down
    simp
  map_comp r t := by
    apply AddCommGrpCat.ext
    intro g
    apply ULift.ext
    change (t.restrict ≫ r.restrict) ≫ g.down ≫ (r.descend ≫ t.descend) =
      t.restrict ≫ (r.restrict ≫ g.down ≫ r.descend) ≫ t.descend
    simp [Category.assoc]

def FilteredHomColimit : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass] (M N : A),
    IsFiltered (Stage P M N) ∧
    ∃ ι : homDiagram P M N ⟶
          (Functor.const _).obj (AddCommGrpCat.of ((quotientFunctor P).obj M ⟶ (quotientFunctor P).obj N)),
      (∀ (S : Stage P M N) (g : S.Hom), ι.app S ⟨g⟩ = S.evaluate g) ∧
        Nonempty (IsColimit ⟨_, ι⟩)

set_option linter.checkUnivs false

def SubcategoryType := ∀ {A : Type u} [Category.{v} A] (_P : ObjectProperty A), Type u
def subcategoryValue : SubcategoryType := fun P => P.FullSubcategory

def InclusionType :=
  ∀ {A : Type u} [Category.{v} A] (P : ObjectProperty A), P.FullSubcategory ⥤ A
def inclusionValue : InclusionType := fun P => P.ι

def QuotientType :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass], Type u
def quotientValue : QuotientType := fun P _ => P.isoModSerre.Localization

def QuotientFunctorType :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass],
    A ⥤ quotient P
noncomputable def quotientFunctorValue : QuotientFunctorType := fun P _ => P.isoModSerre.Q

def SubcategoryAbelian : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass],
    Nonempty (Abelian (subcategory P))

def InclusionExact : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass],
    PreservesFiniteLimits (inclusion P) ∧ PreservesFiniteColimits (inclusion P)

def QuotientAbelianType :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass],
    Abelian (quotient P)
noncomputable def quotientAbelianValue : QuotientAbelianType := fun P _ => quotientAbelian P

def QuotientExact : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass],
    PreservesFiniteLimits (quotientFunctor P) ∧ PreservesFiniteColimits (quotientFunctor P)

def EssentiallySurjective : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass],
    (quotientFunctor P).EssSurj

def ZeroObjectTest : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass] (X : A),
    IsZero ((quotientFunctor P).obj X) ↔ P X

def ZeroRestriction : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass],
    Nonempty (inclusion P ⋙ quotientFunctor P ≅ 0)

def InvertedMaps : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
    {X Y : A} (f : X ⟶ Y),
    IsIso ((quotientFunctor P).map f) ↔ P (kernel f) ∧ P (cokernel f)

def ZeroMapTest : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
    {X Y : A} (f : X ⟶ Y),
    (quotientFunctor P).map f = 0 ↔ P (Abelian.image f)

def CommonStage : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
    {M N : A} (S T : Stage P M N),
    ∃ U : Stage P M N, Nonempty (Refinement P S U) ∧ Nonempty (Refinement P T U)

def UniqueRefinement : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A)
    {M N : A} (S T : Stage P M N),
    Subsingleton (Refinement P S T)

def EqualityAtCommonStage : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
    {M N : A} {S T : Stage P M N} (f : S.Hom) (g : T.Hom),
    S.evaluate f = T.evaluate g ↔
      ∃ (U : Stage P M N) (r : Refinement P S U) (t : Refinement P T U), r.hom f = t.hom g

def LeftFractionComparison : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
    {M N : A} (f : P.isoModSerre.LeftFraction M N),
    ∃ (S : Stage P M N) (g : S.Hom),
      S.evaluate g = f.map (quotientFunctor P) (Localization.inverts (quotientFunctor P) _)

def RightFractionComparison : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
    {M N : A} (f : P.isoModSerre.RightFraction M N),
    ∃ (S : Stage P M N) (g : S.Hom),
      S.evaluate g = f.map (quotientFunctor P) (Localization.inverts (quotientFunctor P) _)

def Representation : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
    {M N : A} (f : (quotientFunctor P).obj M ⟶ (quotientFunctor P).obj N),
    ∃ (S : Stage P M N) (g : S.Hom), S.evaluate g = f

def CanonicalRepresentation : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
    {M N : A} (f : (quotientFunctor P).obj M ⟶ (quotientFunctor P).obj N),
    ∃ (U : Subobject M) (V : Subobject N) (_ : P (cokernel U.arrow)) (_ : P (V : A))
      (g : (U : A) ⟶ cokernel V.arrow),
      (quotientFunctor P).map U.arrow ≫ f ≫ (quotientFunctor P).map (cokernel.π V.arrow) =
        (quotientFunctor P).map g

def KernelAndCokernel : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
    {M N : A} (S : Stage P M N) (g : S.Hom),
    (∃ (h : ((quotientFunctor P).map (kernel.ι g) ≫ (quotientFunctor P).map S.inclusion) ≫
        S.evaluate g = 0), Nonempty (IsLimit (KernelFork.ofι _ h))) ∧
    (∃ (h : S.evaluate g ≫
        ((quotientFunctor P).map S.projection ≫ (quotientFunctor P).map (cokernel.π g)) = 0),
      Nonempty (IsColimit (CokernelCofork.ofπ _ h)))

/-- The image of a subobject under the exact quotient functor. -/
noncomputable def subobjectImage {M : A} (U : Subobject M) :
    Subobject ((quotientFunctor P).obj M) :=
  Subobject.mk ((quotientFunctor P).map U.arrow)

def SubobjectLifting : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
    {M : A} (U : Subobject ((quotientFunctor P).obj M)),
    ∃ U' : Subobject M, subobjectImage P U' = U

def NestedSubobjectLifting : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
    {M : A} (U V : Subobject ((quotientFunctor P).obj M)), U ≤ V →
    ∃ (U' V' : Subobject M), U' ≤ V' ∧ subobjectImage P U' = U ∧ subobjectImage P V' = V

end KTheoryFoundations.Specs.D04Serre
