import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiniteTypeMorphisms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace SchemeFoundations

/-- A scheme morphism is of finite type if it is locally of finite type and quasi-compact. -/
def IsOfFiniteType {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  LocallyOfFiniteType f ∧ QuasiCompact f

theorem locallyOfFiniteType_iff_affineNeighborhoods {X Y : Scheme.{u}} (f : X ⟶ Y) :
    LocallyOfFiniteType f ↔
      ∀ x : X, ∃ (V : Y.affineOpens) (U : X.affineOpens) (_ : x ∈ U.1)
        (e : U.1 ≤ f ⁻¹ᵁ V.1), (f.appLE V U e).hom.FiniteType :=
  HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFiniteType) (f := f)
    (RingHom.finiteType_stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.finiteType_holdsForLocalizationAway).1

theorem finiteType_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : LocallyOfFiniteType f)
    (V : Y.Opens) (U : X.Opens) (hV : IsAffineOpen V) (hU : IsAffineOpen U)
    (e : U ≤ f ⁻¹ᵁ V) : (f.appLE V U e).hom.FiniteType :=
  hf.finiteType_appLE hV hU e

theorem locallyOfFiniteType_iff_affineCover {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type v}
    (V : ι → Y.affineOpens) (hV : (⨆ i, (V i).1) = ⊤) :
    LocallyOfFiniteType f ↔ ∀ i, LocallyOfFiniteType (f ∣_ (V i).1) := by
  let _ := HasRingHomProperty.instIsZariskiLocalAtTarget (P := @LocallyOfFiniteType.{u})
  exact IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @LocallyOfFiniteType) (f := f)
    (fun i ↦ (V i).1) hV

theorem locallyOfFiniteType_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : LocallyOfFiniteType f) (hg : LocallyOfFiniteType g) : LocallyOfFiniteType (f ≫ g) :=
  MorphismProperty.comp_mem @LocallyOfFiniteType f g hf hg

theorem locallyOfFiniteType_baseChange {X S T P : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S}
    {p : P ⟶ X} {q : P ⟶ T} (sq : IsPullback p q f g) (hf : LocallyOfFiniteType f) :
    LocallyOfFiniteType q :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyOfFiniteType) sq hf

end SchemeFoundations
