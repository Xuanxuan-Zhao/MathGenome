import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaDescent
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMappingCore

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotInversionDescent
namespace DiagramLift
open Mot Mot.MappingCore SSet MotYonedaFree.Transport
variable {I C T U : SSet.{u}} {F : I ⟶ C}

abbrev Total (F : I ⟶ C) := fiberProduct F (evalAt C 1 0)
abbrev index (F : I ⟶ C) := first F (evalAt C 1 0)
abbrev line (F : I ⟶ C) := second F (evalAt C 1 0)
/-- For each transition of the index, extend a triangle exhibiting its
localized composite as a factor through the localization at the source. -/
def Factors (F : I ⟶ C) (x y : Vertex (Total F)) : Prop :=
  ∀ {T : SSet.{u}} (U : T.Subcomplex) (e : T ⟶ Mapping Δ[1] I),
    e ≫ evalAt I 1 0 = SSet.const ((index F).app _ x) →
    e ≫ evalAt I 1 1 = SSet.const ((index F).app _ y) →
  ∀ z : T ⟶ Mapping Δ[2] C, z ≫ edgeRestriction C 2 = e ≫ (ihom Δ[1]).map F →
    z ≫ edgeRestriction C 0 = SSet.const ((line F).app _ y) →
  ∀ a : U.toSSet ⟶ Mapping Δ[2] C, a ≫ edgeRestriction C 2 = SSet.const ((line F).app _ x) →
    a ≫ edgeRestriction C 1 = U.ι ≫ z ≫ edgeRestriction C 1 →
  ∃ d : T ⟶ Mapping Δ[2] C, U.ι ≫ d = a ∧ d ≫ edgeRestriction C 2 = SSet.const ((line F).app _ x) ∧
    d ≫ edgeRestriction C 1 = z ≫ edgeRestriction C 1


private lemma start {D : SSet.{u}} (a : T ⟶ Mapping Δ[1] D) :
    atEnd 0 T ≫ uncurry a = a ≫ evalAt D 1 0 := by
  have h := uncurry_natural_left a (𝟙 (Mapping Δ[1] D))
  rw [Category.comp_id] at h
  rw [h, ← Category.assoc]
  rfl

def sectionAt (a : T ⟶ Mapping Δ[1] (Mapping I C)) (s : a ≫ evalAt _ 1 0 = SSet.const (Named F)) :
    I ⊗ T ⟶ Total F :=
  MotYonedaFree.DescentSpec.pair (fst I T)
    (curry ((α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom ≫ uncurry (uncurry a))) (by
      rw [← start,uncurry_curry]
      change fst I T ≫ F = (I ◁ atEnd 0 T) ≫ uncurry (uncurry a)
      rw [← uncurry_natural_left,start,s,Named,← SSet.const_comp (X := T) PUnit.unit (name F),
        uncurry_natural_left,name,uncurry_curry]
      rfl)

namespace Expected
def sectionVertex : Prop :=
  ∀ {I C T : SSet.{u}} {F : I ⟶ C}
    (a : T ⟶ Mapping Δ[1] (Mapping I C)) (s : a ≫ evalAt _ 1 0 = SSet.const (Named F))
    (i : Vertex I) (t : Vertex T),
    (index F).app _ ((sectionAt a s).app _ (i,t)) = i ∧
    (line F).app _ ((sectionAt a s).app _ (i,t)) =
      Named (unname (a.app _ t) ≫ evaluate C i)

def triangleExtension : Prop :=
  ∀ {I C T U : SSet.{u}} {F : I ⟶ C} [C.Quasicategory] [I.Quasicategory]
    (a b : T ⟶ Mapping Δ[1] (Mapping I C))
    (s : a ≫ evalAt _ 1 0 = SSet.const (Named F)) (t : b ≫ evalAt _ 1 0 = SSet.const (Named F))
    (_loc : ∀ x y : Vertex (I ⊗ T),
      Factors F ((sectionAt a s).app _ x) ((sectionAt b t).app _ y))
    (j : U ⟶ T) [Mono j] (v : U ⟶ Mapping Δ[2] (Mapping I C))
    (_l : v ≫ edgeRestriction _ 2 = j ≫ a) (_r : v ≫ edgeRestriction _ 1 = j ≫ b),
    ∃ z : T ⟶ Mapping Δ[2] (Mapping I C), j ≫ z = v ∧ z ≫ edgeRestriction _ 2 = a ∧
      z ≫ edgeRestriction _ 1 = b
end Expected
end DiagramLift
end GeoVolumeTwo.MotInversionDescent
