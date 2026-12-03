import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.Category
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.IsomorphismArrows
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! The Waldhausen category of isomorphism arrows, used to compare exact functors. -/

open CategoryTheory CategoryTheory.Limits

universe u

namespace KTheoryFoundations.Waldhausen.IsomorphismArrows

open IsomorphismArrowsSpec

export IsomorphismArrowsSpec (IsoArrows source target identitySection Model StrictExact)

variable {C D : Type u} [Category.{u} C] [Category.{u} D]

@[simp]
theorem section_source : identitySection ⋙ source = 𝟭 D := rfl

@[simp]
theorem section_target : identitySection ⋙ target = 𝟭 D := rfl

private instance (A : IsoArrows D) : IsIso A.obj.hom := A.property

private lemma source_map_injective {A B : IsoArrows D} {f g : A ⟶ B}
    (h : source.map f = source.map g) : f = g := by
  apply ObjectProperty.hom_ext
  apply Arrow.hom_ext _ _ h
  apply (cancel_epi A.obj.hom).mp
  change A.obj.hom ≫ f.hom.right = A.obj.hom ≫ g.hom.right
  rw [← Arrow.w f.hom, ← Arrow.w g.hom]
  exact congrArg (fun t => t ≫ B.obj.hom) h

/-- A square between isomorphisms is determined by its left edge, and its
right edge is obtained by conjugation. -/
noncomputable def sourceFullyFaithful : (source (D := D)).FullyFaithful where
  preimage {A B} f := ObjectProperty.homMk
    (Arrow.homMk f (inv A.obj.hom ≫ f ≫ B.obj.hom) (by
      simp
      rfl))
  map_preimage _ := rfl
  preimage_map _ := source_map_injective rfl

theorem source_fullyFaithful : Nonempty (source (D := D)).FullyFaithful :=
  ⟨sourceFullyFaithful⟩

/-- The identity arrow on the source is isomorphic to the original arrow. -/
noncomputable def sourceSectionIso : source ⋙ identitySection ≅ 𝟭 (IsoArrows D) :=
  NatIso.ofComponents
    (fun A => by
      change identitySection.obj A.obj.left ≅ A
      exact ObjectProperty.isoMk _ (Arrow.isoMk (f := Arrow.mk (𝟙 A.obj.left)) (g := A.obj)
        (Iso.refl A.obj.left) (asIso A.obj.hom) (by simp)))
    (fun f => source_map_injective (by
      change f.hom.left ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.left
      simp))

theorem source_section_iso : Nonempty (source ⋙ identitySection ≅ 𝟭 (IsoArrows D)) :=
  ⟨sourceSectionIso⟩

/-- The source equivalence with inverse given by the identity-arrow section. -/
noncomputable def sourceEquivalence : IsoArrows D ≌ D :=
  CategoryTheory.Equivalence.mk source identitySection sourceSectionIso.symm (eqToIso section_source)

instance : (source (D := D)).IsEquivalence :=
  sourceEquivalence.isEquivalence_functor

instance : (identitySection (D := D)).IsEquivalence :=
  sourceEquivalence.isEquivalence_inverse

/-- The arrow of an object is the component of the isomorphism between projections. -/
noncomputable def sourceTargetIso : (source (D := D)) ≅ target :=
  NatIso.ofComponents (fun A =>
    (show A.obj.left ≅ A.obj.right from asIso A.obj.hom)) (fun {A B} f => by
    change f.hom.left ≫ B.obj.hom = A.obj.hom ≫ f.hom.right
    exact Arrow.w f.hom)

instance : (target (D := D)).IsEquivalence :=
  (Functor.isEquivalence_iff_of_iso sourceTargetIso).mp inferInstance

/-- The two edges of a square of isomorphism arrows belong to the same
isomorphism-invariant morphism properties. -/
private theorem target_mem {P : MorphismProperty D} [P.RespectsIso]
    {A B : IsoArrows D} (f : A ⟶ B) (h : P (source.map f)) : P (target.map f) :=
  (P.arrow_mk_iso_iff (Arrow.isoMk' (source.map f) (target.map f)
    (sourceTargetIso.app A) (sourceTargetIso.app B) (by exact (Arrow.w f.hom).symm))).mp h

private theorem source_hasPushout {A B X : IsoArrows D} (i : A ⟶ B) (f : A ⟶ X)
    (h : HasPushout (source.map i) (source.map f)) : HasPushout i f := by
  let := h
  let := hasColimit_of_iso (spanCompIso source i f)
  exact Adjunction.hasColimit_of_comp_equivalence _ source

private theorem source_gluing (W : WaldhausenCategory D)
    {A B X P A' B' X' P' : IsoArrows D}
    {i : A ⟶ B} {f : A ⟶ X} {j : B ⟶ P} {k : X ⟶ P}
    {i' : A' ⟶ B'} {f' : A' ⟶ X'} {j' : B' ⟶ P'} {k' : X' ⟶ P'}
    (h : IsPushout i f j k) (h' : IsPushout i' f' j' k')
    (a : A ⟶ A') (b : B ⟶ B') (x : X ⟶ X')
    (hb : i ≫ b = a ≫ i') (hx : f ≫ x = a ≫ f')
    (hi : W.cofibrations (source.map i)) (hi' : W.cofibrations (source.map i'))
    (ha : W.weakEquivalences (source.map a)) (hB : W.weakEquivalences (source.map b))
    (hX : W.weakEquivalences (source.map x)) :
    W.weakEquivalences (source.map (h.desc (b ≫ j') (x ≫ k') (by
      simpa only [← Category.assoc, hb, hx] using congrArg (fun t => a ≫ t) h'.w))) := by
  have hD := h.map source
  have hD' := h'.map source
  have hbD := congrArg (fun t => source.map t) hb
  have hxD := congrArg (fun t => source.map t) hx
  simp only [Functor.map_comp] at hbD hxD
  have hg := W.gluing hD hD' _ _ _ hbD hxD hi hi' ha hB hX
  convert hg using 1
  apply hD.hom_ext
  · rw [← source.map_comp, IsPushout.inl_desc, Functor.map_comp, IsPushout.inl_desc]
  · rw [← source.map_comp, IsPushout.inr_desc, Functor.map_comp, IsPushout.inr_desc]

/-- Pull back Waldhausen cofibrations and weak equivalences through the source
equivalence, choosing the identity on the original zero as zero. -/
def structureOnArrows (W : WaldhausenCategory D) : WaldhausenCategory (IsoArrows D) where
  zero := identitySection.obj W.zero
  zeroIsZero := IsZero.of_full_of_faithful_of_isZero source _ W.zeroIsZero
  cofibrations := W.cofibrations.inverseImage source
  weakEquivalences := W.weakEquivalences.inverseImage source
  cofibrations_comp := inferInstance
  weakEquivalences_comp := inferInstance
  isomorphisms_le_cofibrations := fun {_ _} f (_h : IsIso f) =>
    W.isomorphisms_le_cofibrations (source.map f) (Functor.map_isIso source f)
  isomorphisms_le_weakEquivalences := fun {_ _} f (_h : IsIso f) =>
    W.isomorphisms_le_weakEquivalences (source.map f) (Functor.map_isIso source f)
  cofibration_from_zero X f := W.cofibration_from_zero (source.obj X) (source.map f)
  hasPushout i f h := source_hasPushout i f (W.hasPushout (source.map i) (source.map f) h)
  cofibration_of_isPushout h hi := W.cofibration_of_isPushout (h.map source) hi
  gluing := source_gluing W

/-- The isomorphism-arrow model with strict exact source, target and section. -/
def model (W : WaldhausenCategory D) : Model W where
  structureData := structureOnArrows W
  zero_eq := rfl
  cofibrations_eq := rfl
  weakEquivalences_eq := rfl
  source_exact := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩
    · exact W.zeroIsZero
    · intro A B f h
      exact h
    · intro A B f h
      exact h
    · intro A B X P i f j k hi h
      exact h.map source
  target_exact := by
    let := MorphismProperty.respectsIso_of_isStableUnderComposition W.isomorphisms_le_cofibrations
    let := MorphismProperty.respectsIso_of_isStableUnderComposition
      W.isomorphisms_le_weakEquivalences
    refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩
    · exact W.zeroIsZero
    · intro A B f h
      exact target_mem f h
    · intro A B f h
      exact target_mem f h
    · intro A B X P i f j k hi h
      exact h.map target
  section_exact := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩
    · exact (structureOnArrows W).zeroIsZero
    · intro A B f h
      exact h
    · intro A B f h
      exact h
    · intro A B X P i f j k hi h
      exact h.map identitySection

theorem model_exists (W : WaldhausenCategory D) : Nonempty (Model W) :=
  ⟨model W⟩

/-- The strict exact lift is the square whose two edges are the two functor maps. -/
def lift {F G : C ⥤ D} (e : F ≅ G) : C ⥤ IsoArrows D :=
  liftFunctor e

@[simp]
theorem lift_source {F G : C ⥤ D} (e : F ≅ G) : lift e ⋙ source = F := rfl

@[simp]
theorem lift_target {F G : C ⥤ D} (e : F ≅ G) : lift e ⋙ target = G := rfl

theorem lift_exact {V : WaldhausenCategory C} {W : WaldhausenCategory D} (M : Model W)
    {F G : C ⥤ D} (hF : StrictExact V W F) (hG : StrictExact V W G)
    (e : F ≅ G) : StrictExact V M.structureData (lift e) := by
  have hz : (lift e).obj V.zero = M.structureData.zero := by
    rw [M.zero_eq]
    apply ObjectProperty.FullSubcategory.ext
    change Arrow.mk (e.hom.app V.zero) = Arrow.mk (𝟙 W.zero)
    refine (Arrow.mk_eq_mk_iff _ _).2 ⟨hF.2, hG.2, ?_⟩
    exact (hF.1.1).eq_of_src _ _
  refine ⟨⟨hz.symm ▸ M.structureData.zeroIsZero, ?_, ?_, ?_⟩, hz⟩
  · intro A B i hi
    rw [M.cofibrations_eq]
    exact hF.1.2.1 i hi
  · intro A B f hf
    rw [M.weakEquivalences_eq]
    exact hF.1.2.2.1 f hf
  · intro A B X P i f j k hi h
    apply IsPushout.of_map_of_faithful source
    exact hF.1.2.2.2 hi h

end KTheoryFoundations.Waldhausen.IsomorphismArrows
