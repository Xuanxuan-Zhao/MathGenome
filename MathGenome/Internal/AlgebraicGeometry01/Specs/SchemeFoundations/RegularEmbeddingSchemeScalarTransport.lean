import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSheafHom
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.RegularEmbeddingSchemeScalarTransport

open _root_.SchemeFoundations.DerivedSchemeSections (baseScalars sections)
open Specs.SchemeFoundations.DerivedSheafHom (moduleSections)

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

/-- The section complex maps to the right derived sections of the localized model. -/
def sectionHomologyUnit {V W : Type*} [Category* V] [Abelian V] [EnoughInjectives V]
    [Category* W] [Abelian W] (F : V ⥤ W) [F.Additive] (K : CochainComplex.Plus V) (j : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj K.obj).homology j ⟶
      (DerivedCategory.Plus.homologyFunctor W j).obj
        (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K)) :=
  (DerivedCategory.homologyFunctorFactors W j).inv.app
      ((F.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫
    (DerivedCategory.Plus.homologyFunctor W j).map (F.rightDerivedFunctorPlusUnit.app K)

/-- Apply a functor to a map between shifts using its shift comparison at each end. -/
def mapBetweenShifts {V W : Type*} [Category* V] [Category* W]
    [HasShift V ℤ] [HasShift W ℤ] (F : V ⥤ W) [F.CommShift ℤ]
    {K L : V} {n d : ℤ} (f : K⟦n⟧ ⟶ L⟦d⟧) :
    (F.obj K)⟦n⟧ ⟶ (F.obj L)⟦d⟧ :=
  (F.commShiftIso n).inv.app K ≫ F.map f ≫ (F.commShiftIso d).hom.app L

/-- Read a map between shifts in the original source and target cohomological degrees. -/
def reindexedHomologyMap {V W : Type*} [Category* V] [Category* W] [HasShift V ℤ]
    (H : V ⥤ W) [H.ShiftSequence ℤ] {K L : V} {n d r s b : ℤ}
    (hs : n + r = s) (hb : d + r = b) (f : K⟦n⟧ ⟶ L⟦d⟧) :
    (H.shift s).obj K ⟶ (H.shift b).obj L :=
  (H.shiftIso n r s hs).inv.app K ≫ (H.shift r).map f ≫ (H.shiftIso d r b hb).hom.app L

/-- Transport a section cycle through the compatible localized map and its chain model. -/
def transportSectionCycleType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of k))
    {K L : CochainComplex.Plus X.Modules} {A B : DerivedCategory.Plus X.Modules}
    (e : A ≅ DerivedCategory.Plus.Q.obj K) (a : B ⟶ DerivedCategory.Plus.Q.obj L)
    {n d r s b : ℤ} (hs : n + r = s) (hb : d + r = b)
    (σ : A⟦n⟧ ⟶ B⟦d⟧) (ψ : K⟦n⟧ ⟶ L⟦d⟧),
    σ ≫ (shiftFunctor _ d).map a =
      (shiftFunctor _ n).map e.hom ≫ mapBetweenShifts DerivedCategory.Plus.Q ψ →
    by
      let C := (moduleSections (⊤ : X.Opens)).obj K.obj
      let S := baseScalars q ⊤
      letI : S.Additive := by unfold S baseScalars; infer_instance
      letI : Limits.PreservesFiniteLimits S := by unfold S baseScalars; infer_instance
      letI : Limits.PreservesFiniteColimits S := by unfold S baseScalars; infer_instance
      let F := sections (⊤ : X.Opens) ⋙ S
      letI : F.Additive := by unfold F; infer_instance
      let R := F.rightDerivedFunctorPlus
      let Z₁ := R ⋙ DerivedCategory.Plus.ι
      letI : Z₁.CommShift ℤ := by unfold Z₁ R; infer_instance
      let H := DerivedCategory.homologyFunctor (ModuleCat.{u} k)
      let Hplus := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} k)
      let targetComplex := (F.mapHomologicalComplex (.up ℤ)).obj L.obj
      let ψ₀ := mapBetweenShifts (CochainComplex.Plus.ι X.Modules) ψ
      exact ∀ z : C.cycles s, ∃ z' : targetComplex.cycles b,
          targetComplex.iCycles b z' =
            (F.map ((K.obj.shiftFunctorObjXIso n r s (by omega)).inv ≫ ψ₀.f r ≫
              (L.obj.shiftFunctorObjXIso d r b (by omega)).hom)) (C.iCycles s z) ∧
          (((C.sc s).mapHomologyIso S).inv ≫ sectionHomologyUnit F K s ≫
            (H s).map (Z₁.map e.inv) ≫ reindexedHomologyMap (H 0) hs hb
              (mapBetweenShifts Z₁ σ) ≫ (Hplus b).map (R.map a)) (C.homologyπ s z) =
            sectionHomologyUnit F L b (targetComplex.homologyπ b z')

end Specs.SchemeFoundations.RegularEmbeddingSchemeScalarTransport
