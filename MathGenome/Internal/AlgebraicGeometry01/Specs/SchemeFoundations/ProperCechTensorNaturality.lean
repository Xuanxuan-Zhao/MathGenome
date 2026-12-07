import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineCoverCohomology

noncomputable section

open AlgebraicGeometry CategoryTheory HomologicalComplex
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.SchemeFoundations.AffineCoverCohomology (cechModel orderedCechValue)

universe u

namespace Specs.SchemeFoundations.ProperCechTensorABI

set_option backward.isDefEq.respectTransparency false

variable {A B D : CommRingCat.{u}} {X Y Z : Scheme.{u}}

abbrev extension (φ : A ⟶ B) := ModuleCat.extendScalars.{u,u,u} φ.hom

abbrev extendComplex (φ : A ⟶ B) := (extension φ).mapHomologicalComplex (.up ℤ)

abbrev pullCover {J : Type u} (a : Y ⟶ X) (U : J → X.Opens) :=
  fun j => a ⁻¹ᵁ U j

/-- Normalization by the adjunction on each increasing-tuple term. -/
def IsCechTensorComparison (φ : A ⟶ B) (p : X ⟶ Spec A) (q : Y ⟶ Spec B)
    (a : Y ⟶ X) (w : a ≫ p = q ≫ Spec.map φ)
    {J : Type u} [LinearOrder J] (U : J → X.Opens)
    {F : X.Modules} {G : Y.Modules} (α : F ⟶ (Scheme.Modules.pushforward a).obj G)
    (c : (extendComplex φ).obj (cechModel p U F) ⟶ cechModel q (pullCover a U) G) : Prop :=
  let K := (orderedCechValue p U).obj F
  let L := (orderedCechValue q (pullCover a U)).obj G
  ∀ n : ℕ,
    let h : intEmbedding.f n = (n : ℤ) := by simp [intEmbedding]
    (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv (K.X n) (L.X n)
      ((extension φ).map (K.extendXIso intEmbedding h).inv ≫
        c.f (n : ℤ) ≫ (L.extendXIso intEmbedding h).hom) =
      (cechPullback (X := Over.mk p) (Y := Over.mk q) φ.hom a w U α).f n

/-- The canonical identification of extension along a composite with successive extensions. -/
def extendComplexComp (φ : A ⟶ B) (ψ : B ⟶ D) :
    extendComplex (φ ≫ ψ) ≅ extendComplex φ ⋙ extendComplex ψ :=
  (NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp φ.hom ψ.hom) (.up ℤ)) ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl _) (.up ℤ)).symm

/-- Normalized scalar-extension comparisons compose along the actual composite projection. -/
def transitivityType : Prop :=
  ∀ {A B D : CommRingCat.{u}} {X Y Z : Scheme.{u}}
    (φ : A ⟶ B) (ψ : B ⟶ D) (p : X ⟶ Spec A) (q : Y ⟶ Spec B) (r : Z ⟶ Spec D)
    (a : Y ⟶ X) (b : Z ⟶ Y)
    (wa : a ≫ p = q ≫ Spec.map φ) (wb : b ≫ q = r ≫ Spec.map ψ)
    (wab : (b ≫ a) ≫ p = r ≫ Spec.map (φ ≫ ψ))
    {J : Type u} [LinearOrder J] (U : J → X.Opens) (F : X.Modules),
    let G := (Scheme.Modules.pullback a).obj F
    let H := (Scheme.Modules.pullback (b ≫ a)).obj F
    ∀ (c₁ : (extendComplex φ).obj (cechModel p U F) ≅ cechModel q (pullCover a U) G)
      (c₃ : (extendComplex (φ ≫ ψ)).obj (cechModel p U F) ≅
        cechModel r (pullCover (b ≫ a) U) H),
      IsCechTensorComparison φ p q a wa U
        ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app F) c₁.hom →
      IsCechTensorComparison (φ ≫ ψ) p r (b ≫ a) wab U
        ((Scheme.Modules.pullbackPushforwardAdjunction (b ≫ a)).unit.app F) c₃.hom →
      let hU : pullCover b (pullCover a U) = pullCover (b ≫ a) U :=
        funext fun j => (Scheme.Hom.comp_preimage b a (U j)).symm
      let v := eqToIso (congrArg (fun V => cechModel r V H) hU.symm)
      let β : G ⟶ (Scheme.Modules.pushforward b).obj H :=
        (Scheme.Modules.pullbackPushforwardAdjunction b).homEquiv G H
          ((Scheme.Modules.pullbackComp b a).hom.app F)
      IsCechTensorComparison ψ q r b wb (pullCover a U) β
        (((extendComplex ψ).mapIso c₁.symm ≪≫
          (extendComplexComp φ ψ).symm.app _ ≪≫ c₃ ≪≫ v).hom)

end Specs.SchemeFoundations.ProperCechTensorABI
