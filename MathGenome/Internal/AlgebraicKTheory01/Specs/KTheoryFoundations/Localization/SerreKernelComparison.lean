import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Localization.SerreEpicKernelComparison

open CategoryTheory CategoryTheory.ObjectProperty

universe u v

namespace KTheoryFoundations.Specs.D04AllKernel

open D04Serre (quotientFunctor)
open D04EpiKernel (Over epic KernelTarget IsStandard IsKernelAction)
open TopologyModelSpec (classifyingSpace IsWeakEquivalence)
attribute [local instance] Abelian.hasFiniteBiproducts

section

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {P : ObjectProperty A} [P.IsSerreClass] {N N' : A}

/-- Postcomposition of an ordinary marking leaves the two legs of each span unchanged. -/
noncomputable def postcompose (E : ExactStructureData A) (g : N ⟶ N')
    (hg : IsIso ((quotientFunctor P).map g)) : Over P N E ⥤ Over P N' E where
  obj X := ⟨X.obj, X.hom ≫ g, by
    have := X.inverted
    rw [Functor.map_comp]
    infer_instance⟩
  map {X Y} f := ⟨f.val, by
    obtain ⟨S, hs, hw⟩ := f.property
    exact ⟨S, hs, by
      change S.l ≫ (X.hom ≫ g) = S.r ≫ (Y.hom ≫ g)
      rw [← Category.assoc, ← Category.assoc, show S.l ≫ X.hom = S.r ≫ Y.hom from hw]⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end

attribute [local instance] D04EpiKernel.serreFiniteProducts C03.categoryValue

/-- The epic subcategory includes by a weak equivalence on classifying spaces. -/
def EpicInclusion : Prop :=
  ∀ {A : Type u} [SmallCategory A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
    (N : A) (E : ExactStructureData A),
    IsStandard E →
    IsWeakEquivalence (classifyingSpace.map (epic P N E).ι.toCatHom).hom

/-- Taking the kernel on all markings inverted by the quotient gives a weak equivalence. -/
def KernelComparison : Prop :=
  ∀ {A : Type u} [SmallCategory A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
    (N : A) (E : ExactStructureData A) (B : ExactStructureData P.FullSubcategory),
    IsStandard E → IsStandard B →
    ∀ F : Over P N E ⥤ KernelTarget P B, IsKernelAction P N E F →
      IsWeakEquivalence (classifyingSpace.map F.toCatHom).hom

/-- Postcomposing with a map inverted by the quotient gives a weak equivalence. -/
def Postcomposition : Prop :=
  ∀ {A : Type u} [SmallCategory A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
    {N N' : A} (E : ExactStructureData A),
    IsStandard E →
    ∀ (g : N ⟶ N') (hg : IsIso ((quotientFunctor P).map g)),
      IsWeakEquivalence (classifyingSpace.map (postcompose (P := P) E g hg).toCatHom).hom

end KTheoryFoundations.Specs.D04AllKernel
