import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedPointwise

/-! Classes of small enriched weights, their saturation, and the two presentation hypotheses. -/

noncomputable section

namespace TopicsUA.WeightClassSpec

open CategoryTheory Category MonoidalCategory
open scoped MonoidalClosed
open EnrichedNaturalHomSpec WeightedLimitsSpec

universe w v i u u'

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
variable [EnrichedBase.{w, v, i} V]
variable {D J : Type i} [EnrichedCategory V D] [EnrichedCategory V J]
variable {K : Type u} [EnrichedCategory V K] {L : Type u'} [EnrichedCategory V L]

/-- The recorded domain is the actual domain of the weight. For a colimit this is
the opposite of the diagram domain, and for a limit it is the diagram domain. -/
def Class (V : Type v) [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V] : Type (max (i + 1) v w) :=
  ∀ (A : Type i) [EnrichedCategory V A], EnrichedFunctor V A V → Prop

/-- Colimit orientation using a diagram with reversed arrows on the weight domain. -/
def HasSections (Φ : Class.{w, v, i} V) (K : Type u) [EnrichedCategory V K] : Prop :=
  ∀ {A : Type i} [EnrichedCategory V A] (W : EnrichedFunctor V A V), Φ A W →
    ∀ T : EnrichedFunctor V A Kᵒᵖ, ∃ (x : K) (c : SectionCone W T x), IsUniversal c

def PreservesSections (Φ : Class.{w, v, i} V) (F : EnrichedFunctor V K L) : Prop :=
  ∀ {A : Type i} [EnrichedCategory V A] (W : EnrichedFunctor V A V), Φ A W →
    ∀ (T : EnrichedFunctor V A Kᵒᵖ) (x : K) (c : SectionCone W T x), IsUniversal c →
      ∃ c' : SectionCone W (T.comp V (opposite F)) (F.obj x), IsUniversal c' ∧
        ∀ a, leg c' a = leg c a ≫ F.map (T.obj a).unop x

def Complete (Φ : Class.{w, v, i} V) (K : Type u) [EnrichedCategory V K] : Prop :=
  ∀ {A : Type i} [EnrichedCategory V A] (U : EnrichedFunctor V A V), Φ A U →
    HasLimitsOfWeight K U

def Continuous (Φ : Class.{w, v, i} V) (F : EnrichedFunctor V K L) : Prop :=
  ∀ {A : Type i} [EnrichedCategory V A] (U : EnrichedFunctor V A V), Φ A U →
    PreservesLimitsOfWeight F U

def Cocomplete (Φ : Class.{w, v, i} V) (K : Type u) [EnrichedCategory V K] : Prop :=
  HasSections Φ K

def Cocontinuous (Φ : Class.{w, v, i} V) (F : EnrichedFunctor V K L) : Prop :=
  PreservesSections Φ F

abbrev Operations (V : Type v) [Category.{w} V] [MonoidalCategory V]
    [EnrichedBase.{w,v,i} V] (A : Type i) [EnrichedCategory V A] :=
  PointwiseOperations (V := V) (D := A) (C := V)

abbrev ContraDiagram (ops : Operations V D) (A : Type i) [EnrichedCategory V A] :=
  letI := EnrichedPointwiseSpec.enrichment ops
  EnrichedFunctor V A (FunctorCategory V D V)ᵒᵖ

/-- The smallest replete full subcategory containing the covariant representables
and closed under the generating colimits. For D = Aᵒᵖ these are the presheaves on A. -/
inductive Closure (Ψ : Class.{w, v, i} V) (D : Type i) [EnrichedCategory V D]
    (ops : Operations V D) : FunctorCategory V D V → Prop
  | representable (d : D) : Closure Ψ D ops (.of (homFrom d))
  | iso {P Q : FunctorCategory V D V} :
      Closure Ψ D ops P → (P ≅ Q) → Closure Ψ D ops Q
  | colimit {A : Type i} [EnrichedCategory V A]
      (U : EnrichedFunctor V A V) (hU : Ψ A U) (T : ContraDiagram ops A)
      (hT : letI := EnrichedPointwiseSpec.enrichment ops; ∀ a, Closure Ψ D ops (T.obj a).unop)
      {Q : FunctorCategory V D V}
      (c : letI := EnrichedPointwiseSpec.enrichment ops; SectionCone U T Q)
      (hc : letI := EnrichedPointwiseSpec.enrichment ops; IsUniversal c) :
      Closure Ψ D ops Q

def Saturation (Ψ : Class.{w, v, i} V) : Class.{w, v, i} V :=
  fun D _ W ↦ ∃ ops : Operations V D, Closure Ψ D ops (.of W)

def Saturated (Φ : Class.{w, v, i} V) : Prop :=
  ∀ (A : Type i) [EnrichedCategory V A] (W : EnrichedFunctor V A V),
    Φ A W ↔ Saturation Φ A W

def LocallySmall (Φ : Class.{w, v, i} V) : Prop :=
  ∀ (A : Type i) [EnrichedCategory V A], ∃ (S : Type i)
    (rep : S → FunctorCategory V A V),
    (∀ s, Saturation Φ A (rep s).toEnrichedFunctor) ∧
    ∀ (W : FunctorCategory V A V), Saturation Φ A W.toEnrichedFunctor →
      ∃ s, Nonempty (rep s ≅ W)

/-- Double opposite on the domain with unchanged hom-objects, using symmetry. -/
def liftWeight (W : EnrichedFunctor V D V) : EnrichedFunctor V Dᵒᵖᵒᵖ V where
  obj a := W.obj a.unop.unop
  map a b := W.map a.unop.unop b.unop.unop
  map_id a := W.map_id a.unop.unop
  map_comp a b c := by
    have h : eComp V a b c = eComp V a.unop.unop b.unop.unop c.unop.unop := by
      simp only [CategoryTheory.eComp_op_eq]
      change (β_ (a.unop.unop ⟶[V] b.unop.unop) (b.unop.unop ⟶[V] c.unop.unop)).hom ≫
        (β_ (b.unop.unop ⟶[V] c.unop.unop) (a.unop.unop ⟶[V] b.unop.unop)).hom ≫ _ = _
      rw [SymmetricCategory.symmetry_assoc]
    rw [h]
    exact W.map_comp a.unop.unop b.unop.unop c.unop.unop

/-- The canonical action of W * - is specified on every tensor coend injection. -/
def IsWeightedColimitOperation (ops : Operations V D) (W : EnrichedFunctor V Dᵒᵖ V)
    (F : letI := EnrichedPointwiseSpec.enrichment ops; EnrichedFunctor V (FunctorCategory V D V) V) :
    Prop :=
  letI := EnrichedPointwiseSpec.enrichment ops
  ∃ h : ∀ P : FunctorCategory V D V, F.obj P = EnrichedTensorCoendSpec.coend W P.toEnrichedFunctor,
    ∀ P Q : FunctorCategory V D V, ∀ d : D,
      EnrichedTensorCoendSpec.ι W P.toEnrichedFunctor d ▷
          homObj P.toEnrichedFunctor Q.toEnrichedFunctor ≫
        eqToHom (h P).symm ▷ homObj P.toEnrichedFunctor Q.toEnrichedFunctor ≫
        MonoidalClosed.uncurry (F.map P Q) ≫ eqToHom (h Q) =
      (α_ _ _ _).hom ≫ W.obj (Opposite.op d) ◁
        MonoidalClosed.uncurry (proj P.toEnrichedFunctor Q.toEnrichedFunctor d) ≫
        EnrichedTensorCoendSpec.ι W Q.toEnrichedFunctor d

/-- Flatness in the usual presheaf orientation. Existence of the operation is
provided by the tensor coend construction. -/
def PresheafFlat (Φ : Class.{w, v, i} V) (W : EnrichedFunctor V Dᵒᵖ V) : Prop :=
  ∀ ops : Operations V D, letI := EnrichedPointwiseSpec.enrichment ops
  ∀ F : EnrichedFunctor V (FunctorCategory V D V) V,
    IsWeightedColimitOperation ops W F → Continuous Φ F

abbrev Flat (Φ : Class.{w, v, i} V) (W : EnrichedFunctor V Dᵒᵖ V) : Prop :=
  PresheafFlat Φ W

/-- A functor preserves every existing colimit with a flat presheaf weight. -/
def Accessible (Φ : Class.{w, v, i} V) (F : EnrichedFunctor V K L) : Prop :=
  ∀ {A : Type i} [EnrichedCategory V A] (W : EnrichedFunctor V Aᵒᵖ V), Flat Φ W →
    PreservesColimitsOfWeight F W

def Presentable (Φ : Class.{w, v, i} V) (x : K) : Prop :=
  Accessible Φ (homFrom x)

def AxiomA (Φ : Class.{w, v, i} V) : Prop :=
  ∀ {A : Type i} [EnrichedCategory V A], Complete Φ A →
    ∀ F : EnrichedFunctor V A V, Continuous Φ F → Flat Φ (liftWeight F)

/-- The enrichment on a full subcategory is inherited on all hom-objects. -/
@[instance_reducible]
def fullEnrichment {C : Type*} [Category C] [EnrichedCategory V C] (P : ObjectProperty C) :
    EnrichedCategory V P.FullSubcategory where
  Hom x y := x.obj ⟶[V] y.obj
  id x := eId V x.obj
  comp x y z := eComp V x.obj y.obj z.obj
  id_comp x y := e_id_comp V x.obj y.obj
  comp_id x y := e_comp_id V x.obj y.obj
  assoc x y z t := e_assoc V x.obj y.obj z.obj t.obj

def B1 (Φ : Class.{w, v, i} V) (K : Type u) [EnrichedCategory V K] : Prop :=
  ∃ (A : Type i) (_ : EnrichedCategory V A), Complete Φ A ∧
    ∃ ops : Operations V A,
      letI := EnrichedPointwiseSpec.enrichment ops
      let P : ObjectProperty (FunctorCategory V A V) := fun F ↦ Continuous Φ F.toEnrichedFunctor
      letI := fullEnrichment (V := V) P
      Nonempty (EnrichedEquivalence V K P.FullSubcategory)

/-- A cone on a diagram of functors is pointwise limiting when each column
has the indicated limit with the legs obtained by evaluating the cone. -/
def PointwiseLimiting (ops : Operations V D) (U : EnrichedFunctor V J V)
    (H : letI := EnrichedPointwiseSpec.enrichment ops; EnrichedFunctor V J (FunctorCategory V D V))
    (x : FunctorCategory V D V)
    (c : letI := EnrichedPointwiseSpec.enrichment ops; Cone U H x) : Prop :=
  letI := EnrichedPointwiseSpec.enrichment ops
  ∀ d, ∃ cd : Cone U (H.comp V (EnrichedPointwiseSpec.evaluation ops d)) (x.toEnrichedFunctor.obj d),
    IsLimit cd ∧ ∀ j, leg cd j =
      leg c j ≫ proj x.toEnrichedFunctor (H.obj j).toEnrichedFunctor d

/-- The canonical interchange arrow is oriented in the opposite of the underlying
category of V. Its defining equations are the legs of the two limit cones. -/
def InterchangeIso (ops : Operations V D)
    (F : letI := EnrichedPointwiseSpec.enrichment ops; EnrichedFunctor V (FunctorCategory V D V) V)
    (U : EnrichedFunctor V J V)
    (H : letI := EnrichedPointwiseSpec.enrichment ops; EnrichedFunctor V J (FunctorCategory V D V))
    (x : FunctorCategory V D V)
    (c : letI := EnrichedPointwiseSpec.enrichment ops; Cone U H x) : Prop :=
  letI := EnrichedPointwiseSpec.enrichment ops
  let l := EnrichedTensorCoendSpec.limitObj U (H.comp V F)
  ∃ f : ForgetEnrichment.of V (Opposite.op l) ⟶ ForgetEnrichment.of V (Opposite.op (F.obj x)),
    IsIso f ∧ ∀ j, leg c j ≫ F.map x (H.obj j) =
      MonoidalClosed.curry ((β_ l (U.obj j)).hom ≫
        MonoidalClosed.uncurry (proj U (H.comp V F) j)) ≫
          eHomWhiskerLeft V (ForgetEnrichment.of V (Opposite.op (F.obj (H.obj j)))) f

/-- The coend operation exists with its specified hom-object action, and its
continuity tests flatness. -/
def FlatRealization : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {D : Type i} [EnrichedCategory V D]
    (Φ : Class.{w,v,i} V) (W : EnrichedFunctor V Dᵒᵖ V) (ops : Operations V D),
    letI := EnrichedPointwiseSpec.enrichment ops
    ∃ F : EnrichedFunctor V (FunctorCategory V D V) V,
      IsWeightedColimitOperation ops W F ∧ (Flat Φ W ↔ Continuous Φ F)

def FlatInterchange : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {D : Type i} [EnrichedCategory V D]
    (Φ : Class.{w,v,i} V) (W : EnrichedFunctor V Dᵒᵖ V) (ops : Operations V D),
    letI := EnrichedPointwiseSpec.enrichment ops
    ∀ (F : EnrichedFunctor V (FunctorCategory V D V) V), IsWeightedColimitOperation ops W F →
      (Flat Φ W ↔
        ∀ {J : Type i} [EnrichedCategory V J] (U : EnrichedFunctor V J V), Φ J U →
          ∀ (H : EnrichedFunctor V J (FunctorCategory V D V))
            (x : FunctorCategory V D V) (c : Cone U H x),
            PointwiseLimiting ops U H x c → InterchangeIso ops F U H x c)

def GeneratorInSaturation : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    (Ψ : Class.{w,v,i} V) (A : Type i) [EnrichedCategory V A] (W : EnrichedFunctor V A V),
    Ψ A W → Saturation Ψ A W

def LimitGeneration : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {K : Type u} [EnrichedCategory V K] {L : Type u'} [EnrichedCategory V L]
    (Ψ : Class.{w,v,i} V) (F : EnrichedFunctor V K L), Complete Ψ K →
    Complete (Saturation Ψ) K ∧ (Continuous Ψ F ↔ Continuous (Saturation Ψ) F)

def ColimitGeneration : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {K : Type u} [EnrichedCategory V K] {L : Type u'} [EnrichedCategory V L]
    (Ψ : Class.{w,v,i} V) (F : EnrichedFunctor V K L), Cocomplete Ψ K →
    Cocomplete (Saturation Ψ) K ∧ (Cocontinuous Ψ F ↔ Cocontinuous (Saturation Ψ) F)

/-- Pointwise traversal of one substitution of a colimit of weights.
The inner and outer universal cocones are supplied for this individual construction. -/
def Substitution : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {D J : Type i} [EnrichedCategory V D] [EnrichedCategory V J]
    {K : Type u} [EnrichedCategory V K] {L : Type u'} [EnrichedCategory V L]
    (ops : Operations V D) (U : EnrichedFunctor V J V) (T : ContraDiagram ops J),
    letI := EnrichedPointwiseSpec.enrichment ops
    ∀ {Q : FunctorCategory V D V} (q : SectionCone U T Q), IsUniversal q →
    ∀ (H : EnrichedFunctor V D Kᵒᵖ) (F : EnrichedFunctor V K L)
      (x : J → K)
      (c : ∀ j, SectionCone (T.obj j).unop.toEnrichedFunctor H (x j)),
      (∀ j, IsUniversal (c j)) →
      ∃ G : EnrichedFunctor V J Kᵒᵖ,
        ∃ _e : ∀ j, (G.obj j).unop = x j,
          ∀ (y : K) (p : SectionCone U G y), IsUniversal p →
            ∃ r : SectionCone Q.toEnrichedFunctor H y, IsUniversal r ∧
              (((∀ j, ∃ c' : SectionCone (T.obj j).unop.toEnrichedFunctor
                  (H.comp V (opposite F)) (F.obj (x j)), IsUniversal c' ∧
                  ∀ d, leg c' d = leg (c j) d ≫ F.map (H.obj d).unop (x j)) ∧
                (∃ p' : SectionCone U (G.comp V (opposite F)) (F.obj y), IsUniversal p' ∧
                  ∀ j, leg p' j = leg p j ≫ F.map (G.obj j).unop y)) →
                ∃ r' : SectionCone Q.toEnrichedFunctor (H.comp V (opposite F)) (F.obj y),
                  IsUniversal r' ∧ ∀ d, leg r' d = leg r d ≫ F.map (H.obj d).unop y)

set_option linter.checkUnivs false

def ClassType : Type _ := type_of% (@Class.{w,v,i})
def SaturationType : Type _ := type_of% (@Saturation.{w,v,i})
def expectedSaturation : SaturationType.{w,v,i} := @Saturation.{w,v,i}
def SaturatedType : Type _ := type_of% (@Saturated.{w,v,i})
def expectedSaturated : SaturatedType.{w,v,i} := @Saturated.{w,v,i}
def LocallySmallType : Type _ := type_of% (@LocallySmall.{w,v,i})
def expectedLocallySmall : LocallySmallType.{w,v,i} := @LocallySmall.{w,v,i}
def CompleteType : Type _ := type_of% (@Complete.{w,v,i,u})
def expectedComplete : CompleteType.{w,v,i,u} := @Complete.{w,v,i,u}
def CocompleteType : Type _ := type_of% (@Cocomplete.{w,v,i,u})
def expectedCocomplete : CocompleteType.{w,v,i,u} := @Cocomplete.{w,v,i,u}
def ContinuousType : Type _ := type_of% (@Continuous.{w,v,i,u,u'})
def expectedContinuous : ContinuousType.{w,v,i,u,u'} := @Continuous.{w,v,i,u,u'}
def CocontinuousType : Type _ := type_of% (@Cocontinuous.{w,v,i,u,u'})
def expectedCocontinuous : CocontinuousType.{w,v,i,u,u'} := @Cocontinuous.{w,v,i,u,u'}
def PresheafFlatType : Type _ := type_of% (@PresheafFlat.{w,v,i})
def expectedPresheafFlat : PresheafFlatType.{w,v,i} := @PresheafFlat.{w,v,i}
def FlatType : Type _ := type_of% (@Flat.{w,v,i})
def expectedFlat : FlatType.{w,v,i} := @Flat.{w,v,i}
def AccessibleType : Type _ := type_of% (@Accessible.{w,v,i,u,u'})
def expectedAccessible : AccessibleType.{w,v,i,u,u'} := @Accessible.{w,v,i,u,u'}
def PresentableType : Type _ := type_of% (@Presentable.{w,v,i,u})
def expectedPresentable : PresentableType.{w,v,i,u} := @Presentable.{w,v,i,u}
def AxiomAType : Type _ := type_of% (@AxiomA.{w,v,i})
def expectedAxiomA : AxiomAType.{w,v,i} := @AxiomA.{w,v,i}
def B1Type : Type _ := type_of% (@B1.{w,v,i,u})
def expectedB1 : B1Type.{w,v,i,u} := @B1.{w,v,i,u}

end TopicsUA.WeightClassSpec
