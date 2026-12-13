import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperPerfectCohomologyModel

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open scoped TensorProduct

universe u
namespace Specs.GeoVolumeTwo.EtaCechTransport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def transport : Prop :=
  ∀ {A B D E : CommRingCat.{u}} {X : Scheme.{u}} {J : Type u} [LinearOrder J]
    {p : X ⟶ Spec A} {M : X.Modules} {U : J → X.Opens},
    (⨆ j, U j) = ⊤ →
    ∀ (t : TensorComparisons p M U), TensorComparisonsNatural p M U t →
    ∀ {φ : A ⟶ B} {L : CochainComplex (ModuleCat.{u} B) ℤ}
    (a : L ⟶ (extendComplex φ).obj (groundCech p U M).obj)
    (ψ : B ⟶ D) (ψ' : B ⟶ E) (ρ : D ⟶ E) (h : ψ ≫ ρ = ψ')
    (T : BaseExtension p (φ ≫ ψ)) (S : BaseExtension p (φ ≫ ψ'))
    (g : S.scheme ⟶ T.scheme) (hg : g ≫ T.projection = S.projection),
    g ≫ T.structureMap = S.structureMap ≫ Spec.map ρ →
    letI := ψ.hom.toAlgebra
    letI := ψ'.hom.toAlgebra
    let r : D →ₐ[B] E := { ρ.hom with commutes' := fun b => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) b }
    let z : intEmbedding.f 0 = (0 : ℤ) := by simp [intEmbedding]
    let β : T.coefficient M ⟶ (Scheme.Modules.pushforward g).obj (S.coefficient M) :=
      (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
        ((Scheme.Modules.pullbackComp g T.projection).hom.app M ≫
          (Scheme.Modules.pullbackCongr hg).hom.app M)
    let aug := sectionAugmentation (X := Over.mk S.structureMap) (S.cover U) (S.coefficient M)
    ∀ (x : D ⊗[B] L.X 0) (y : E ⊗[B] L.X 0),
    y = TensorProduct.map r.toLinearMap LinearMap.id x →
    ∀ (s : (sectionsFunctor (Over.mk T.structureMap)).obj (T.coefficient M))
      (s' : (sectionsFunctor (Over.mk S.structureMap)).obj (S.coefficient M)),
    sectionAugmentation (X := Over.mk T.structureMap) (T.cover U) (T.coefficient M) s =
      ((cechNat T.structureMap (T.cover U) (T.coefficient M)).extendXIso intEmbedding z).hom
        (((extendComplex ψ).map a ≫ (extendComplexComp φ ψ).inv.app _ ≫ (t T).hom).f 0 x) →
    aug s' =
      ((cechNat S.structureMap (S.cover U) (S.coefficient M)).extendXIso intEmbedding z).hom
        (((extendComplex ψ').map a ≫ (extendComplexComp φ ψ').inv.app _ ≫ (t S).hom).f 0 y) →
    aug s' = aug (β.app ⊤ s)

end Specs.GeoVolumeTwo.EtaCechTransport
