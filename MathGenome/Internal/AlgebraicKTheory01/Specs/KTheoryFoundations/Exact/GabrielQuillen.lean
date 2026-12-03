import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.ExactSiteSheaves
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite

universe u v

namespace KTheoryFoundations.Specs.SC01

open SC01Sheaves (additiveSheafProperty additiveSheavesValue topologyValue leftExactValue)

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

/-- Additive representables with values in the universe of the exact site. -/
noncomputable def representables : E ⥤ Eᵒᵖ ⥤ AddCommGrpCat.{max u v} :=
  preadditiveYoneda ⋙
    (whiskeringRight Eᵒᵖ AddCommGrpCat.{v} AddCommGrpCat.{max u v}).obj
      AddCommGrpCat.uliftFunctor.{u, v}

instance (X : E) : ((representables (E := E)).obj X).Additive := by
  change (preadditiveYoneda.obj X ⋙ AddCommGrpCat.uliftFunctor.{u, v}).Additive
  infer_instance

theorem representable_leftExact (A : ExactStructureData E) (X : E) :
    leftExactValue A (representables.obj X) := by
  intro S hS
  let h := (A.isCokernel hS).some
  have : Epi S.g := epi_of_isColimit_cofork h
  constructor
  · intro a b hab
    apply ULift.ext
    apply (cancel_epi S.g).mp
    exact congrArg ULift.down hab
  · intro a
    change ULift.up (S.f ≫ a.down) = ULift.up (0 : S.X₁ ⟶ X) ↔
      ∃ b : ULift.{u} (S.X₃ ⟶ X), ULift.up (S.g ≫ b.down) = a
    constructor
    · intro ha
      obtain ⟨b, hb⟩ := CokernelCofork.IsColimit.desc' h a.down (congrArg ULift.down ha)
      exact ⟨ULift.up b, ULift.ext hb⟩
    · rintro ⟨b, hb⟩
      apply ULift.ext
      rw [← congrArg ULift.down hb, ← Category.assoc, S.zero, zero_comp]

private theorem representable_isSheaf (A : ExactStructureData E) (X : E) :
    Presheaf.IsSheaf (topologyValue A) (representables.obj X) := by
  have htop : (SC01Sheaves.coverageValue A).toGrothendieck = topologyValue A := by
    apply le_antisymm
    · apply (Coverage.gi E).gc.le_iff_le.mpr
      rintro Y R ⟨Z, p, hp, rfl⟩
      exact ⟨Z, p, hp, Sieve.le_generate _ _ _ (Presieve.singleton_self p)⟩
    · rintro Y R ⟨Z, p, hp, hRp⟩
      apply (SC01Sheaves.coverageValue A).mem_toGrothendieck_sieves_of_superset
        (R := Presieve.singleton p)
      · rintro W g ⟨⟩
        exact hRp
      · exact ⟨Z, p, hp, rfl⟩
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget _),
    isSheaf_iff_isSheaf_of_type, ← htop, Presieve.isSheaf_coverage]
  rintro Y R ⟨Z, p, ⟨K, i, hi, hS⟩, rfl⟩
  let S := ShortComplex.mk i p hi
  obtain ⟨hinj, hex⟩ := representable_leftExact A X (S := S) hS
  apply Presieve.isSheafFor_singleton.mpr
  intro a ha
  have hz := ha i 0 (by simp [hi])
  change ULift.up (i ≫ ULift.down a) = ULift.up ((0 : K ⟶ Z) ≫ ULift.down a) at hz
  rw [zero_comp] at hz
  obtain ⟨b, hb⟩ := (hex a).mp hz
  exact ⟨b, hb, fun b' hb' => hinj (hb'.trans hb.symm)⟩

set_option linter.checkUnivs false

def YonedaType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E), E ⥤ additiveSheavesValue A

/-- Additive Yoneda regarded as a functor into the additive sheaves on the exact site. -/
noncomputable def yonedaValue (A : ExactStructureData E) : E ⥤ additiveSheavesValue A :=
  (additiveSheafProperty A).lift
    (ObjectProperty.lift (Presheaf.IsSheaf (topologyValue A) (A := AddCommGrpCat.{max u v}))
      representables (representable_isSheaf A))
    (fun X => inferInstanceAs ((representables (E := E)).obj X).Additive)

instance yonedaValue_additive (A : ExactStructureData E) : (yonedaValue A).Additive where
  map_add {X Y} f g := by
    apply (ObjectProperty.fullyFaithfulι _).map_injective
    apply (fullyFaithfulSheafToPresheaf _ _).map_injective
    ext T a
    change ULift.up (a.down ≫ (f + g)) = ULift.up (a.down ≫ f + a.down ≫ g)
    exact congrArg ULift.up (Preadditive.comp_add _ _ _ _ _ _)

def AdditiveYoneda : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E), (yonedaValue A).Additive

def FullyFaithfulYoneda : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E), Nonempty (yonedaValue A).FullyFaithful

def MapsConflations : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E) (S : ShortComplex E),
    A.IsConflation S → (S.map (yonedaValue A)).ShortExact

def ReflectsConflations : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E) (S : ShortComplex E),
    (S.map (yonedaValue A)).ShortExact → A.IsConflation S

def ExtensionClosed : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E) (S : ShortComplex (additiveSheavesValue A)),
    S.ShortExact → (yonedaValue A).essImage S.X₁ → (yonedaValue A).essImage S.X₃ →
    (yonedaValue A).essImage S.X₂

end KTheoryFoundations.Specs.SC01
