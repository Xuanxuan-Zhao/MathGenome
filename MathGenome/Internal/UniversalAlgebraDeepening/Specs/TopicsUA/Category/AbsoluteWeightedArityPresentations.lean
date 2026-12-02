import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightedArityNerve

/-! Absolute presentations by any fixed small choice of presentable arities. -/

noncomputable section

namespace TopicsUA.AbsoluteWeightedArityPresentationsSpec

open CategoryTheory CategoryTheory.Category MonoidalCategory
open scoped MonoidalClosed
open EnrichedNaturalHomSpec WeightedLimitsSpec WeightClassSpec WeightedArityNerveSpec

universe w v i u z

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
  {A : Type i} [EnrichedCategory V A] {K : Type u} [EnrichedCategory V K]

/-- A full subcategory of an enriched category, with the inherited hom-objects. -/
instance fullSubcategoryEnrichment (P : K → Prop) : EnrichedCategory V {x : K // P x} where
  Hom x y := x.val ⟶[V] y.val
  id x := eId V x.val
  comp x y z := eComp V x.val y.val z.val
  id_comp x y := e_id_comp V x.val y.val
  comp_id x y := e_comp_id V x.val y.val
  assoc x y z t := e_assoc V x.val y.val z.val t.val

/-- The inclusion of a full enriched subcategory. -/
def fullInclusion (P : K → Prop) : EnrichedFunctor V {x : K // P x} K where
  obj := Subtype.val
  map x y := 𝟙 (x.val ⟶[V] y.val)
  map_id x := Category.comp_id _
  map_comp x y z := by
    change eComp V x.val y.val z.val ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V x.val y.val z.val
    simp

/-- A diagram restricted to a full subcategory containing its objects. -/
def restrictTo {P : K → Prop} (I : EnrichedFunctor V A K) (h : ∀ d, P (I.obj d)) :
    EnrichedFunctor V A {x : K // P x} where
  obj d := ⟨I.obj d, h d⟩
  map := I.map
  map_id := I.map_id
  map_comp := I.map_comp

/-- The covariant weight, with action by postcomposition in the arity variable. -/
abbrev limitWeight (I : EnrichedFunctor V A K) (a : K) :
    EnrichedFunctor V A V :=
  sections (doubleOpposite I) (Opposite.op a)

/-- Functoriality in the vertex, with the indicated action on every hom-object. -/
def HasLimitWeightAction (ops : Operations V A) (I : EnrichedFunctor V A K)
    (N : letI := EnrichedPointwiseSpec.enrichment ops
         EnrichedFunctor V Kᵒᵖ (FunctorCategory V A V)) : Prop :=
  letI := EnrichedPointwiseSpec.enrichment ops
  (∀ a : Kᵒᵖ, (N.obj a).toEnrichedFunctor = limitWeight I a.unop) ∧
  ∀ (a b : Kᵒᵖ) (d : A),
    HEq (N.map a b ≫ proj (N.obj a).toEnrichedFunctor (N.obj b).toEnrichedFunctor d)
      ((homFrom (V := V) (Opposite.op (I.obj d))).map a b)

/-- The canonical cone, whose legs are the identities of the restricted hom-objects. -/
def evaluationCone (I : EnrichedFunctor V A K) (a : K) : Cone (limitWeight I a) I a :=
  EnrichedBasicsSpec.id (limitWeight I a)

/-- Both canonical presentations of a presentable object are preserved by every
enriched functor on a full subcategory containing the vertex and the arities. -/
def AbsolutePresentations : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {A : Type i} [EnrichedCategory V A] {K : Type u} [EnrichedCategory V K]
    (Φ : Class.{w,v,i} V) (I : EnrichedFunctor V A K),
    LocallySmall Φ → Saturated Φ → AxiomA Φ → B1 Φ K → ArityHypotheses Φ I →
    (∀ ops : Operations V Aᵒᵖ,
      letI := EnrichedPointwiseSpec.enrichment ops
      ∃ N : EnrichedFunctor V K (Presheaf V A), HasNerveAction ops I N) ∧
    (∀ ops : Operations V A,
      letI := EnrichedPointwiseSpec.enrichment ops
      ∃ N : EnrichedFunctor V Kᵒᵖ (FunctorCategory V A V), HasLimitWeightAction ops I N) ∧
    ∀ a : K, Presentable Φ a →
      Flat Φ (nervePresheaf I a) ∧ IsColimit (evaluationCocone I a) ∧
      IsLimit (evaluationCone I a) ∧
      ∀ (P : K → Prop) (ha : P a) (hI : ∀ d, P (I.obj d))
        {L : Type z} [EnrichedCategory V L] (F : EnrichedFunctor V {x : K // P x} L),
        (∃ c : Cocone (nervePresheaf I a) ((restrictTo I hI).comp V F) (F.obj ⟨a, ha⟩),
          IsColimit c ∧ ∀ d : Aᵒᵖ, leg c d = F.map ⟨I.obj d.unop, hI d.unop⟩ ⟨a, ha⟩) ∧
        (∃ c : Cone (limitWeight I a) ((restrictTo I hI).comp V F) (F.obj ⟨a, ha⟩),
          IsLimit c ∧ ∀ d : A, leg c d = F.map ⟨a, ha⟩ ⟨I.obj d, hI d⟩)

/-- The full subcategory of all presentables admits the colimits of the weight
class, and its inclusion preserves them. -/
def PresentableColimits : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {K : Type u} [EnrichedCategory V K] (Φ : Class.{w,v,i} V),
    LocallySmall Φ → Saturated Φ → AxiomA Φ → B1 Φ K →
    Cocomplete Φ {a : K // Presentable Φ a} ∧ Cocontinuous Φ (fullInclusion (K := K) (Presentable Φ))

end TopicsUA.AbsoluteWeightedArityPresentationsSpec
