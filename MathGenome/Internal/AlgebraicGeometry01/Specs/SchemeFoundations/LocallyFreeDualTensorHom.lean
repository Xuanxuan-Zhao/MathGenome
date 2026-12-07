import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSheafHom

noncomputable section
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CochainComplex.HomComplex
open SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.DerivedSheafHom

universe u

namespace Specs.SchemeFoundations.LocallyFreeDualTensorHom

private abbrev sheafify (X : Scheme.{u}) :=
  PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)

local instance {X : Scheme.{u}} : MonoidalCategory X.PresheafOfModules :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)

/-- Left tensoring, using sheafification of the pointwise tensor product. -/
def tensorLeft {X : Scheme.{u}} (A : X.Modules) : X.Modules ⥤ X.Modules where
  obj N := tensor A N
  map f := (sheafify X).map (𝟙 A.val ⊗ₘ f.val)
  map_id N := by
    change (sheafify X).map (𝟙 A.val ⊗ₘ 𝟙 N.val) = _
    simp
    rfl
  map_comp f g := by
    change (sheafify X).map (𝟙 A.val ⊗ₘ (f.val ≫ g.val)) =
      (sheafify X).map (𝟙 A.val ⊗ₘ f.val) ≫ (sheafify X).map (𝟙 A.val ⊗ₘ g.val)
    rw [← Functor.map_comp, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]

/-- A covariant functor realizing internal Hom out of (M). -/
structure HomFunctorComparison {X : Scheme.{u}} (H : InternalMaps.{u})
    (M : X.Modules) (F : X.Modules ⥤ X.Modules) where
  objIso (N : X.Modules) : F.obj N ≅ internalHom M N
  homMap {N N' : X.Modules} (f : N ⟶ N') :
    F.map f ≫ (objIso N').hom = (objIso N).hom ≫ H.map (𝟙 M) f

/-- Exact internal Hom and its comparison with the dual tensor product. -/
structure DualTensor {X : Scheme.{u}} (H : InternalMaps.{u}) (M : X.Modules) where
  homFunctor : X.Modules ⥤ X.Modules
  additive : homFunctor.Additive
  comparison : HomFunctorComparison H M homFunctor
  exactLimits : PreservesFiniteLimits homFunctor
  exactColimits : PreservesFiniteColimits homFunctor
  tensorIso : tensorLeft (dual M) ≅ homFunctor
  evaluates (N : X.Modules) (U : X.Opens) (a : HomOn M (unit X) U) (t : Γ(N, U)) :
    ∃ b : HomOn M N U,
      ((tensorIso.app N ≪≫ comparison.objIso N).hom).app U
        (tensorSection (dual M) N U ((homToSheaf M (unit X)).app (op U) a) t) =
        (homToSheaf M N).app (op U) b ∧
      ∀ (V : Over U) (s : Γ(M, V.left)),
        b.val.apply V s = (show Γ(X, V.left) from a.val.apply V s) •
          N.presheaf.map V.hom.op t

def DualTensorType :=
  ∀ (H : InternalMaps.{u}) {X : Scheme.{u}} (M : X.Modules),
    IsFiniteLocallyFree M → DualTensor H M

abbrev singleComplex {X : Scheme.{u}} (M : X.Modules) : Complex X :=
  (CochainComplex.singleFunctor X.Modules 0).obj M

/-- The single row in the signed Hom complex with first argument (M[0]). -/
structure SingleRow {H : InternalMaps.{u}} (S : SignedModel H) {X : Scheme.{u}}
    {M : X.Modules} {F : X.Modules ⥤ X.Modules} [F.Additive]
    (C : HomFunctorComparison H M F) (K : Complex X) where
  iso : totalObj S (singleComplex M) K ≅ (F.mapHomologicalComplex (.up ℤ)).obj K
  component (r : ℤ) :
    iso.hom.f r ≫ (C.objIso (K.X r)).hom =
      (S.degreeIso (singleComplex M) K r).hom ≫ Pi.π _ ⟨0, r, zero_add r⟩ ≫
        H.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).inv (𝟙 (K.X r))

def SingleHomModelType :=
  ∀ {H : InternalMaps.{u}} (S : SignedModel H) {X : Scheme.{u}}
    (M : X.Modules) (F : X.Modules ⥤ X.Modules) [F.Additive]
    (C : HomFunctorComparison H M F) (K : Complex X), SingleRow S C K

end Specs.SchemeFoundations.LocallyFreeDualTensorHom
