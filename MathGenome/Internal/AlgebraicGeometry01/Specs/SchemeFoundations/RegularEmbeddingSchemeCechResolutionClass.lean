import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.OrderedCechRoofComparison
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.CechToCohomology

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.RegularEmbeddingSchemeCechResolutionClass

open _root_.SchemeFoundations.DerivedSchemeSections (sections baseScalars)
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue rightDerivedPostcompose)
open Specs.SchemeFoundations.OrderedCechRoofComparison
  (Cech LocalCoefficients IsCanonicalComparison inDerived)
open Specs.SchemeFoundations.OrderedCechSource (restrictMap)
open _root_.AdvancedHomologicalAlgebra.CechToCohomology
  (natRightDerivedIso natResolutionPlus natResolutionPlusι)

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

/-- The normalized Čech class agrees with the shifted chain map when the same
resolution cycle represents the section class and gives the local component. -/
def betaFromResolutionCycleType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of k))
    {J : Type u} [LinearOrder J] {U : J → X.Opens} {E W M : X.Modules}
    (I : InjectiveResolution W) (B : InjectiveResolution M)
    (L : ∀ n : ℕ, LocalCoefficients E (I.cocomplex.X n) (B.cocomplex.X n))
    (e : ∀ n : ℕ, (baseCohomologyValue q ⊤ n).obj M ≅ (Cech q U M).homology n)
    (β : ∀ n : ℕ, (Cech q U M).homology n ≃+
      (inDerived E ⟶ (inDerived W)⟦(n : ℤ)⟧)),
    IsCanonicalComparison q U I B L e β →
    ∀ b : ℕ,
      let T := baseScalars q (⊤ : X.Opens)
      letI : T.Additive := by unfold T baseScalars; infer_instance
      letI : PreservesFiniteLimits T := by unfold T baseScalars; infer_instance
      letI : PreservesFiniteColimits T := by unfold T baseScalars; infer_instance
      let F := sections (⊤ : X.Opens) ⋙ T
      letI : F.Additive := by unfold F; infer_instance
      let R := F.rightDerivedFunctorPlus
      let K := natResolutionPlus B
      let a := DerivedCategory.Plus.Q.map (natResolutionPlusι B)
      let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} (CommRingCat.of k)) (b : ℤ)
      let A := (F.mapHomologicalComplex (.up ℤ)).obj B.cochainComplex
      let χ := natRightDerivedIso F b ≪≫
        rightDerivedPostcompose (sections (⊤ : X.Opens)) T b
      let η := (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} (CommRingCat.of k))
        (b : ℤ)).inv.app A ≫ H.map (F.rightDerivedFunctorPlusUnit.app K)
      ∀ (z : A.cycles (b : ℤ)) (y : (baseCohomologyValue q ⊤ b).obj M)
        (f : ShiftedHom (Specs.SchemeFoundations.OrderedCechSource.single E)
          I.cochainComplex (b : ℤ)),
        η (A.homologyπ (b : ℤ) z) = H.map (R.map a) (χ.inv.app M y) →
        (L b).toLocal ⊤
          (F.map (B.cochainComplexXIso (b : ℤ) b rfl).hom (A.iCycles (b : ℤ) z)) =
          restrictMap ((singleObjXSelf (.up ℤ) 0 E).inv ≫ f.f 0 ≫
            (I.cochainComplex.shiftFunctorObjXIso (b : ℤ) 0 (b : ℤ) (zero_add _).symm).hom ≫
            (I.cochainComplexXIso (b : ℤ) b rfl).hom) ⊤ →
        β b ((e b).hom y) ≫ (shiftFunctor _ (b : ℤ)).map (DerivedCategory.Q.map I.ι') =
          f.map DerivedCategory.Q

end Specs.SchemeFoundations.RegularEmbeddingSchemeCechResolutionClass
