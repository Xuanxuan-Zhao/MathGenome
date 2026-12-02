import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedNaturalHom

/-! Weighted enriched cones and their hom-object universal property. -/

noncomputable section

namespace TopicsUA.WeightedLimitsSpec

open CategoryTheory CategoryTheory.Category MonoidalCategory BraidedCategory
open scoped MonoidalClosed

universe w v i u u'

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {K : Type u} [EnrichedCategory V K] {L : Type u'} [EnrichedCategory V L]

section Representables

variable [MonoidalClosed V]

theorem uncurry_enriched_comp {A B P Q R : V}
    (f : A ⟶ (ihom P).obj Q) (g : B ⟶ (ihom Q).obj R) :
    MonoidalClosed.uncurry ((f ⊗ₘ g) ≫ eComp V P Q R) =
      (α_ P A B).inv ≫ MonoidalClosed.uncurry f ▷ B ≫ MonoidalClosed.uncurry g := by
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.enrichedCategorySelf_comp,
    MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry, MonoidalClosed.compTranspose_eq,
    ← id_tensorHom, associator_inv_naturality_assoc, id_tensorHom,
    tensorHom_comp_whiskerRight_assoc, ← MonoidalClosed.uncurry_eq, tensorHom_def]
  simp only [Category.assoc, MonoidalClosed.uncurry_eq g, Functor.id_obj]

/-- The enriched covariant representable, with action given by postcomposition. -/
abbrev homFrom (a : K) : EnrichedFunctor V K V where
  obj b := a ⟶[V] b
  map b c := MonoidalClosed.curry (eComp V a b c)
  map_id b := by
    change eId V b ≫ MonoidalClosed.curry (eComp V a b b) =
      MonoidalClosed.id (a ⟶[V] b)
    rw [← MonoidalClosed.curry'_id (a ⟶[V] b)]
    apply MonoidalClosed.uncurry_injective
    simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.curry']
    rw [← cancel_epi (ρ_ (a ⟶[V] b)).inv, e_comp_id, Iso.inv_hom_id_assoc]
  map_comp b c d := by
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_enriched_comp, MonoidalClosed.uncurry_natural_left]
    simp only [MonoidalClosed.uncurry_curry]
    exact (e_assoc V a b c d).symm

variable [BraidedCategory V]

/-- The enriched contravariant representable. -/
abbrev homTo (a : K) : EnrichedFunctor V Kᵒᵖ V := homFrom (Opposite.op a)

/-- Reverse an enriched functor using the braided opposite enrichments. -/
def opposite (H : EnrichedFunctor V K L) : EnrichedFunctor V Kᵒᵖ Lᵒᵖ where
  obj x := Opposite.op (H.obj x.unop)
  map x y := H.map y.unop x.unop
  map_id x := H.map_id x.unop
  map_comp x y z := by
    rw [eComp_op_eq, tensorHom_eComp_op_eq, Category.assoc, H.map_comp]
    rfl

end Representables

section DoubleOpposite

variable [SymmetricCategory V]

/-- Regard a diagram as taking values in the double enriched opposite. -/
def doubleOpposite {A : Type*} [EnrichedCategory V A] (H : EnrichedFunctor V A K) :
    EnrichedFunctor V A Kᵒᵖᵒᵖ where
  obj x := Opposite.op (Opposite.op (H.obj x))
  map := H.map
  map_id := H.map_id
  map_comp x y z := by
    have h : eComp V (Opposite.op (Opposite.op (H.obj x))) (Opposite.op (Opposite.op (H.obj y)))
        (Opposite.op (Opposite.op (H.obj z))) = eComp V (H.obj x) (H.obj y) (H.obj z) := by
      simp only [eComp_op_eq]
      change (β_ (H.obj x ⟶[V] H.obj y) (H.obj y ⟶[V] H.obj z)).hom ≫
        (β_ (H.obj y ⟶[V] H.obj z) (H.obj x ⟶[V] H.obj y)).hom ≫ eComp V _ _ _ = _
      rw [SymmetricCategory.symmetry_assoc]
    rw [h]
    exact H.map_comp x y z

end DoubleOpposite

section Cones

variable {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]

/-- The diagram of hom-objects with variable source and fixed target. -/
abbrev sections (J : EnrichedFunctor V D Kᵒᵖ) (x : K) : EnrichedFunctor V D V where
  obj d := (J.obj d).unop ⟶[V] x
  map d e := J.map d e ≫ (homTo x).map (J.obj d) (J.obj e)
  map_id := (J.comp V (homTo x)).map_id
  map_comp := (J.comp V (homTo x)).map_comp

/-- A natural family of weighted legs into a contravariant diagram of hom-objects. -/
abbrev SectionCone (W : EnrichedFunctor V D V) (J : EnrichedFunctor V D Kᵒᵖ) (x : K) :=
  StrictNatTrans W (sections J x)

/-- Weighted cocones with vertex x. -/
abbrev Cocone (W : EnrichedFunctor V Dᵒᵖ V) (H : EnrichedFunctor V D K) (x : K) :=
  SectionCone W (opposite H) x

/-- Weighted cones with vertex x. -/
abbrev Cone (W : EnrichedFunctor V D V) (H : EnrichedFunctor V D K) (x : K) :=
  SectionCone (K := Kᵒᵖ) W (doubleOpposite H) (Opposite.op x)

/-- A leg of a weighted family, as a morphism in the base. -/
def leg {W : EnrichedFunctor V D V} {J : EnrichedFunctor V D Kᵒᵖ} {x : K}
    (c : SectionCone W J x) (d : D) : W.obj d ⟶ (J.obj d).unop ⟶[V] x :=
  MonoidalClosed.uncurry' (c.app d)

/-- A comparison component is the closed transpose of a weighted leg followed by composition. -/
def component {W : EnrichedFunctor V D V} {J : EnrichedFunctor V D Kᵒᵖ} {x : K}
    (c : SectionCone W J x) (y : K) (d : D) :
    (x ⟶[V] y) ⟶ (ihom (W.obj d)).obj ((J.obj d).unop ⟶[V] y) :=
  MonoidalClosed.curry (leg c d ▷ _ ≫ eComp V (J.obj d).unop x y)

/-- Characterization of the comparison into the natural hom-object by all its projections. -/
def IsComparison {W : EnrichedFunctor V D V} {J : EnrichedFunctor V D Kᵒᵖ} {x : K}
    (c : SectionCone W J x) (y : K)
    (f : (x ⟶[V] y) ⟶ EnrichedNaturalHomSpec.homObj W (sections J y)) : Prop :=
  ∀ d, f ≫ EnrichedNaturalHomSpec.proj W (sections J y) d = component c y d

/-- Universality in the base category of each hom-object comparison. -/
def IsUniversal {W : EnrichedFunctor V D V} {J : EnrichedFunctor V D Kᵒᵖ} {x : K}
    (c : SectionCone W J x) : Prop :=
  ∀ y, ∃ f, IsComparison c y f ∧ IsIso f

/-- The weighted cocone gives the enriched colimit. -/
abbrev IsColimit {W : EnrichedFunctor V Dᵒᵖ V} {H : EnrichedFunctor V D K} {x : K}
    (c : Cocone W H x) := IsUniversal c

/-- The weighted cone gives the enriched limit. -/
abbrev IsLimit {W : EnrichedFunctor V D V} {H : EnrichedFunctor V D K} {x : K}
    (c : Cone W H x) := IsUniversal c

/-- A universal weighted cocone exists. -/
def HasColimit (W : EnrichedFunctor V Dᵒᵖ V) (H : EnrichedFunctor V D K) : Prop :=
  ∃ (x : K) (c : Cocone W H x), IsColimit c

/-- A universal weighted cone exists. -/
def HasLimit (W : EnrichedFunctor V D V) (H : EnrichedFunctor V D K) : Prop :=
  ∃ (x : K) (c : Cone W H x), IsLimit c

/-- Preservation of a weighted colimit means that the mapped legs give a universal cocone. -/
def PreservesColimit (F : EnrichedFunctor V K L)
    (W : EnrichedFunctor V Dᵒᵖ V) (H : EnrichedFunctor V D K) : Prop :=
  ∀ (x : K) (c : Cocone W H x), IsColimit c →
    ∃ c' : Cocone W (H.comp V F) (F.obj x), IsColimit c' ∧
      ∀ d : Dᵒᵖ, leg c' d = leg c d ≫ F.map (H.obj d.unop) x

/-- Preservation of a weighted limit means that the mapped legs give a universal cone. -/
def PreservesLimit (F : EnrichedFunctor V K L)
    (W : EnrichedFunctor V D V) (H : EnrichedFunctor V D K) : Prop :=
  ∀ (x : K) (c : Cone W H x), IsLimit c →
    ∃ c' : Cone W (H.comp V F) (F.obj x), IsLimit c' ∧
      ∀ d : D, leg c' d = leg c d ≫ F.map x (H.obj d)

/-- Universality quantifies over all diagrams with the given weight. -/
def HasColimitsOfWeight (K : Type u) [EnrichedCategory V K] (W : EnrichedFunctor V Dᵒᵖ V) :
    Prop := ∀ H : EnrichedFunctor V D K, HasColimit W H

def HasLimitsOfWeight (K : Type u) [EnrichedCategory V K] (W : EnrichedFunctor V D V) :
    Prop := ∀ H : EnrichedFunctor V D K, HasLimit W H

def PreservesColimitsOfWeight (F : EnrichedFunctor V K L) (W : EnrichedFunctor V Dᵒᵖ V) :
    Prop := ∀ H, PreservesColimit F W H

def PreservesLimitsOfWeight (F : EnrichedFunctor V K L) (W : EnrichedFunctor V D V) :
    Prop := ∀ H, PreservesLimit F W H

/-- The enriched action on natural hom-objects is postcomposition of the families,
and the canonical comparison is enriched natural. -/
def RepresentationLaw : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]
    {K : Type u} [EnrichedCategory V K]
    (W : EnrichedFunctor V D V) (J : EnrichedFunctor V D Kᵒᵖ),
    ∃ (R : EnrichedFunctor V K V)
      (hR : ∀ y, R.obj y = EnrichedNaturalHomSpec.homObj W (sections J y)),
      (∀ y z d,
        eqToHom ((hR y).symm) ▷ (y ⟶[V] z) ≫
          MonoidalClosed.uncurry (R.map y z) ≫ eqToHom (hR z) ≫
          EnrichedNaturalHomSpec.proj W (sections J z) d =
        (EnrichedNaturalHomSpec.proj W (sections J y) d ⊗ₘ
          MonoidalClosed.curry (eComp V (J.obj d).unop y z)) ≫
            eComp V (W.obj d) ((J.obj d).unop ⟶[V] y) ((J.obj d).unop ⟶[V] z)) ∧
      ∀ (x : K) (c : SectionCone W J x),
        ∃ a : StrictNatTrans (homFrom x) R, ∀ y,
          IsComparison c y (MonoidalClosed.uncurry' (a.app y) ≫ eqToHom (hR y))

/-- Universal cones represent weighted families by an enriched natural isomorphism
whose forward components are the canonical comparisons. -/
def UniversalRepresentation : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]
    {K : Type u} [EnrichedCategory V K]
    (W : EnrichedFunctor V D V) (J : EnrichedFunctor V D Kᵒᵖ),
    ∃ (R : EnrichedFunctor V K V)
      (hR : ∀ y, R.obj y = EnrichedNaturalHomSpec.homObj W (sections J y)),
      ∀ (x : K) (c : SectionCone W J x), IsUniversal c →
        ∃ a : StrictNatIso (homFrom x) R, ∀ y,
          IsComparison c y (MonoidalClosed.uncurry' (a.hom.app y) ≫ eqToHom (hR y))

end Cones

section Types

set_option linter.checkUnivs false

abbrev CoconeType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {K : Type u} [EnrichedCategory V K]
    {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]
    (_W : EnrichedFunctor V Dᵒᵖ V) (_H : EnrichedFunctor V D K) (_x : K), Type (max i w)

abbrev IsColimitType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {K : Type u} [EnrichedCategory V K]
    {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]
    {W : EnrichedFunctor V Dᵒᵖ V} {H : EnrichedFunctor V D K} {x : K},
    Cocone W H x → Prop

abbrev HasColimitType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {K : Type u} [EnrichedCategory V K]
    {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V],
    EnrichedFunctor V Dᵒᵖ V → EnrichedFunctor V D K → Prop

abbrev PreservesColimitType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {K : Type u} [EnrichedCategory V K]
    {L : Type u'} [EnrichedCategory V L]
    {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V],
    EnrichedFunctor V K L → EnrichedFunctor V Dᵒᵖ V → EnrichedFunctor V D K → Prop

abbrev HasColimitsOfWeightType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]
    (K : Type u) [EnrichedCategory V K], EnrichedFunctor V Dᵒᵖ V → Prop

abbrev PreservesColimitsOfWeightType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {K : Type u} [EnrichedCategory V K]
    {L : Type u'} [EnrichedCategory V L]
    {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V],
    EnrichedFunctor V K L → EnrichedFunctor V Dᵒᵖ V → Prop

abbrev ConeType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {K : Type u} [EnrichedCategory V K]
    {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]
    (_W : EnrichedFunctor V D V) (_H : EnrichedFunctor V D K) (_x : K), Type (max i w)

abbrev IsLimitType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {K : Type u} [EnrichedCategory V K]
    {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]
    {W : EnrichedFunctor V D V} {H : EnrichedFunctor V D K} {x : K},
    Cone W H x → Prop

abbrev HasLimitType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {K : Type u} [EnrichedCategory V K]
    {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V],
    EnrichedFunctor V D V → EnrichedFunctor V D K → Prop

abbrev PreservesLimitType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {K : Type u} [EnrichedCategory V K]
    {L : Type u'} [EnrichedCategory V L]
    {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V],
    EnrichedFunctor V K L → EnrichedFunctor V D V → EnrichedFunctor V D K → Prop

abbrev HasLimitsOfWeightType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]
    (K : Type u) [EnrichedCategory V K], EnrichedFunctor V D V → Prop

abbrev PreservesLimitsOfWeightType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {K : Type u} [EnrichedCategory V K]
    {L : Type u'} [EnrichedCategory V L]
    {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V],
    EnrichedFunctor V K L → EnrichedFunctor V D V → Prop

end Types

section Values

def expectedCocone : CoconeType := @Cocone
def expectedIsColimit : IsColimitType := @IsColimit
def expectedHasColimit : HasColimitType := @HasColimit
def expectedPreservesColimit : PreservesColimitType := @PreservesColimit
def expectedHasColimitsOfWeight : HasColimitsOfWeightType := @HasColimitsOfWeight
def expectedPreservesColimitsOfWeight : PreservesColimitsOfWeightType := @PreservesColimitsOfWeight
def expectedCone : ConeType := @Cone
def expectedIsLimit : IsLimitType := @IsLimit
def expectedHasLimit : HasLimitType := @HasLimit
def expectedPreservesLimit : PreservesLimitType := @PreservesLimit
def expectedHasLimitsOfWeight : HasLimitsOfWeightType := @HasLimitsOfWeight
def expectedPreservesLimitsOfWeight : PreservesLimitsOfWeightType := @PreservesLimitsOfWeight

end Values

section Laws

/-- The complete compatibility condition on an ordinary family of maps in the base. -/
def IsLegFamily {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]
    (W : EnrichedFunctor V D V) (J : EnrichedFunctor V D Kᵒᵖ) (x : K)
    (a : ∀ d, W.obj d ⟶ (J.obj d).unop ⟶[V] x) : Prop :=
  ∀ d e, MonoidalClosed.uncurry (W.map d e) ≫ a e =
    a d ▷ (d ⟶[V] e) ≫ MonoidalClosed.uncurry ((sections J x).map d e)

/-- Weighted cones are precisely the families satisfying the enriched action equation. -/
def ConeLegs : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]
    {K : Type u} [EnrichedCategory V K]
    (W : EnrichedFunctor V D V) (J : EnrichedFunctor V D Kᵒᵖ) (x : K)
    (a : ∀ d, W.obj d ⟶ (J.obj d).unop ⟶[V] x),
    IsLegFamily W J x a ↔ ∃! c : SectionCone W J x, ∀ d, leg c d = a d

/-- The canonical transported cocone exists and is determined by its mapped legs. -/
def ImageCocone : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]
    {K : Type u} [EnrichedCategory V K] {L : Type u'} [EnrichedCategory V L]
    (F : EnrichedFunctor V K L) {W : EnrichedFunctor V Dᵒᵖ V}
    {H : EnrichedFunctor V D K} {x : K} (c : Cocone W H x),
    ∃! c' : Cocone W (H.comp V F) (F.obj x),
      ∀ d : Dᵒᵖ, leg c' d = leg c d ≫ F.map (H.obj d.unop) x

/-- The canonical transported cone exists and is determined by its mapped legs. -/
def ImageCone : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]
    {K : Type u} [EnrichedCategory V K] {L : Type u'} [EnrichedCategory V L]
    (F : EnrichedFunctor V K L) {W : EnrichedFunctor V D V}
    {H : EnrichedFunctor V D K} {x : K} (c : Cone W H x),
    ∃! c' : Cone W (H.comp V F) (F.obj x),
      ∀ d : D, leg c' d = leg c d ≫ F.map x (H.obj d)

/-- Replacing the vertex by an isomorphic object preserves universality. -/
def VertexTransport : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]
    {K : Type u} [EnrichedCategory V K] {W : EnrichedFunctor V D V}
    {J : EnrichedFunctor V D Kᵒᵖ} {x x' : K} (c : SectionCone W J x)
    (f : ForgetEnrichment.of V x ≅ ForgetEnrichment.of V x'), IsUniversal c →
    ∃ c' : SectionCone W J x', IsUniversal c' ∧
      ∀ d, leg c' d = leg c d ≫ eHomWhiskerLeft V (ForgetEnrichment.of V (J.obj d).unop) f.hom

/-- Precomposing with a strict enriched isomorphism of weights preserves universality. -/
def WeightTransport : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]
    {K : Type u} [EnrichedCategory V K] {W W' : EnrichedFunctor V D V}
    {J : EnrichedFunctor V D Kᵒᵖ} {x : K} (c : SectionCone W J x)
    (a : StrictEnrichedFunctor.of W' ≅ StrictEnrichedFunctor.of W), IsUniversal c →
    IsUniversal (EnrichedBasicsSpec.comp a.hom c)

/-- A strict isomorphism of diagrams transports universal families by precomposition
on the diagram variable of the hom-objects. -/
def DiagramTransport : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]
    {K : Type u} [EnrichedCategory V K] {W : EnrichedFunctor V D V}
    {J J' : EnrichedFunctor V D Kᵒᵖ} {x : K} (c : SectionCone W J x)
    (a : StrictNatIso J J'), IsUniversal c →
    ∃ c' : SectionCone W J' x, IsUniversal c' ∧
      ∀ d, leg c' d = leg c d ≫ enrichedPrecomp (X := (J'.obj d).unop) (Y := (J.obj d).unop) (a.hom.app d) x

end Laws

end TopicsUA.WeightedLimitsSpec
