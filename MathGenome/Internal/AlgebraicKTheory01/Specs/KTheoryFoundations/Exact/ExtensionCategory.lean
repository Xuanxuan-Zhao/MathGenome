import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.GabrielQuillen
import Mathlib.Algebra.Homology.ShortComplex.Preadditive
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped ZeroObject
universe u v

namespace KTheoryFoundations

namespace ExtensionCategoryData

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

/-- Objects are the selected kernel–cokernel pairs. The full-subcategory morphisms
are commuting triples. -/
abbrev Extensions (A : ExactStructureData E) :=
  ObjectProperty.FullSubcategory A.IsConflation

/-- Forget the proof of admissibility. -/
abbrev forget (A : ExactStructureData E) : Extensions A ⥤ ShortComplex E :=
  ObjectProperty.ι A.IsConflation

abbrev source (A : ExactStructureData E) : Extensions A ⥤ E := forget A ⋙ ShortComplex.π₁
abbrev middle (A : ExactStructureData E) : Extensions A ⥤ E := forget A ⋙ ShortComplex.π₂
abbrev quotient (A : ExactStructureData E) : Extensions A ⥤ E := forget A ⋙ ShortComplex.π₃

/-- The product category has componentwise addition. -/
instance productPreadditive : Preadditive (E × E) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  add_comp _ _ _ _ _ _ := Prod.ext (add_comp ..) (add_comp ..)
  comp_add _ _ _ _ _ _ := Prod.ext (comp_add ..) (comp_add ..)

instance : (CategoryTheory.Prod.fst E E).Additive where
instance : (CategoryTheory.Prod.snd E E).Additive where

instance productFiniteBiproducts : HasFiniteBiproducts (E × E) := by
  have : HasFiniteProducts (E × E) := ⟨fun n => ⟨fun F => by
    let L := F ⋙ CategoryTheory.Prod.fst E E
    let R := F ⋙ CategoryTheory.Prod.snd E E
    let c : Cone F :=
      { pt := (limit L, limit R)
        π :=
          { app := fun j => (limit.π L j, limit.π R j)
            naturality := fun i j f => by
              apply Prod.ext
              · change (𝟙 _) ≫ limit.π L j = limit.π L i ≫ L.map f
                rw [Category.id_comp, limit.w]
              · change (𝟙 _) ≫ limit.π R j = limit.π R i ≫ R.map f
                rw [Category.id_comp, limit.w] } }
    refine ⟨⟨c, ?_⟩⟩
    exact
      { lift := fun t =>
          (limit.lift L ((CategoryTheory.Prod.fst E E).mapCone t),
            limit.lift R ((CategoryTheory.Prod.snd E E).mapCone t))
        fac := fun t j => Prod.ext (limit.lift_π _ _) (limit.lift_π _ _)
        uniq := fun t m hm => Prod.ext
          (limit.hom_ext (fun j => (congrArg Prod.fst (hm j)).trans
            (limit.lift_π ((CategoryTheory.Prod.fst E E).mapCone t) j).symm))
          (limit.hom_ext (fun j => (congrArg Prod.snd (hm j)).trans
            (limit.lift_π ((CategoryTheory.Prod.snd E E).mapCone t) j).symm)) }⟩⟩
  exact HasFiniteBiproducts.of_hasFiniteProducts

/-- Endpoint evaluation. -/
def endpoints (A : ExactStructureData E) : Extensions A ⥤ E × E :=
  (source A).prod' (quotient A)

/-- The conflations on extensions are componentwise. -/
def termwise (A : ExactStructureData E) (S : ShortComplex (Extensions A)) : Prop :=
  A.IsConflation (S.map (source A)) ∧
    A.IsConflation (S.map (middle A)) ∧ A.IsConflation (S.map (quotient A))

/-- The conflations on pairs are componentwise. -/
def productConflation (A : ExactStructureData E) (S : ShortComplex (E × E)) : Prop :=
  A.IsConflation (S.map (CategoryTheory.Prod.fst E E)) ∧
    A.IsConflation (S.map (CategoryTheory.Prod.snd E E))

noncomputable def splitRow (X Z : E) : ShortComplex E :=
  ShortComplex.mk (biprod.inl : X ⟶ X ⊞ Z) biprod.snd (by simp)

theorem splitRow_conflation (A : ExactStructureData E) (X Z : E) :
    A.IsConflation (splitRow X Z) := by
  obtain ⟨K, i, w, h⟩ := A.admissibleEpi_id Z
  have hi : i = 0 := by simpa using w
  have hK : IsZero K := by
    apply (IsZero.iff_id_eq_zero K).mpr
    have hm : Mono i := mono_of_isLimit_fork (A.isKernel h).some
    apply (cancel_mono i).mp
    simp [hi]
  have hzero : ExactStructureData.IsFirstLeg A.IsConflation (0 : (0 : E) ⟶ Z) := by
    refine ⟨Z, 𝟙 Z, by simp, A.conflation_of_iso ?_ h⟩
    exact ShortComplex.isoMk (S₁ := ShortComplex.mk i (𝟙 Z) w)
      (hK.iso (isZero_zero E)) (Iso.refl _) (Iso.refl _) (by simp [hi]) (by simp)
  obtain ⟨P, j, k, sq, Y, p, hp, hk⟩ :=
    A.admissibleMono_pushout hzero (0 : (0 : E) ⟶ X)
  let sq' : IsPushout (0 : (0 : E) ⟶ Z) (0 : (0 : E) ⟶ X) biprod.inr biprod.inl :=
    (IsPushout.of_has_biproduct X Z).flip
  let e : P ≅ X ⊞ Z := sq.isoIsPushout _ _ sq'
  have he : k ≫ e.hom = biprod.inl := sq.inr_isoIsPushout_hom _ _ sq'
  let r := e.inv ≫ p
  have hr : (biprod.inl : X ⟶ X ⊞ Z) ≫ r = 0 := by
    rw [← he, Category.assoc, e.hom_inv_id_assoc, hp]
  have hrow := A.conflation_of_iso (T := ShortComplex.mk biprod.inl r hr)
    (ShortComplex.isoMk (S₁ := ShortComplex.mk k p hp) (Iso.refl _) e (Iso.refl _) (by simp [he]) (by simp [r])) hk
  let e' := IsColimit.coconePointUniqueUpToIso (A.isCokernel hrow).some
    (biprod.isCokernelInlCokernelFork X Z)
  exact A.conflation_of_iso (T := splitRow X Z)
    (ShortComplex.isoMk (S₁ := ShortComplex.mk biprod.inl r hr) (Iso.refl _) (Iso.refl _) e' (by simp [splitRow])
      (by
        change (𝟙 (X ⊞ Z)) ≫ (biprod.snd : X ⊞ Z ⟶ Z) = r ≫ e'.hom
        rw [Category.id_comp]
        exact (IsColimit.comp_coconePointUniqueUpToIso_hom
          (A.isCokernel hrow).some (biprod.isCokernelInlCokernelFork X Z)
          WalkingParallelPair.one).symm)) hrow

/-- The split extension, on morphisms given by the two maps and their biproduct. -/
noncomputable def split (A : ExactStructureData E) : E × E ⥤ Extensions A where
  obj X := ⟨splitRow X.1 X.2, splitRow_conflation A X.1 X.2⟩
  map f := ObjectProperty.homMk
    (ShortComplex.homMk f.1 (biprod.map f.1 f.2) f.2 (by simp [splitRow]) (by simp [splitRow]))
  map_id X := by
    apply (forget A).map_injective
    apply ShortComplex.hom_ext
    · rfl
    · change biprod.map (𝟙 X.1) (𝟙 X.2) = 𝟙 (X.1 ⊞ X.2)
      ext <;> simp
    · rfl
  map_comp f g := by
    apply (forget A).map_injective
    apply ShortComplex.hom_ext
    · rfl
    · change biprod.map (f.1 ≫ g.1) (f.2 ≫ g.2) = biprod.map f.1 f.2 ≫ biprod.map g.1 g.2
      ext <;> simp
    · rfl

end ExtensionCategoryData
end KTheoryFoundations

namespace KTheoryFoundations.Specs.C05ExtSeq

open ExtensionCategoryData

set_option linter.checkUnivs false

def ExtSeqType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E],
    ExactStructureData E → Type (max u v)

def extSeqValue : ExtSeqType := fun A => Extensions A

def EvaluationType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E), Extensions A ⥤ E

def sourceValue : EvaluationType := fun A => source A
def middleValue : EvaluationType := fun A => middle A
def quotientValue : EvaluationType := fun A => quotient A

def EndpointType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E), Extensions A ⥤ E × E

def endpointsValue : EndpointType := fun A => endpoints A

def SplitType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E), E × E ⥤ Extensions A

noncomputable def splitValue : SplitType := fun A => split A

def SplitSection : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E), split A ⋙ endpoints A = 𝟭 (E × E)

def RepresentedRowsType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E), Extensions A ⥤ ShortComplex (SC01Sheaves.additiveSheavesValue A)

noncomputable def representedRowsValue : RepresentedRowsType :=
  fun A => forget A ⋙ (SC01.yonedaValue A).mapShortComplex

/-- The essential image in three-term complexes is closed under extensions. -/
def RepresentedRowsExtensionClosed : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E) (S : ShortComplex (ShortComplex (SC01Sheaves.additiveSheavesValue A))),
    S.ShortExact → (representedRowsValue A).essImage S.X₁ →
      (representedRowsValue A).essImage S.X₃ → (representedRowsValue A).essImage S.X₂

/-- All exact-structure axioms and the exactness of the evaluation and section functors
for the specified predicates. The two exact structures are uniquely determined by
their conflation predicates, since every other field of exact-structure data is a proposition. -/
def TermwiseExactStructures : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E),
    ∃ h : HasFiniteBiproducts (Extensions A), letI := h
      ∃ (T : ExactStructureData (Extensions A)) (P : ExactStructureData (E × E)),
        (∀ S, T.IsConflation S ↔ termwise A S) ∧
        (∀ S, P.IsConflation S ↔ productConflation A S) ∧
        C01.isExactFunctorValue T A (source A) ∧
        C01.isExactFunctorValue T A (middle A) ∧
        C01.isExactFunctorValue T A (quotient A) ∧
        C01.isExactFunctorValue T P (endpoints A) ∧
        C01.isExactFunctorValue P T (split A)

end KTheoryFoundations.Specs.C05ExtSeq
