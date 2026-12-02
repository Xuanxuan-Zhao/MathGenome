import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightClass
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedAdjunction

/-! The nerve associated to a small choice of presentable arities. -/

noncomputable section

namespace TopicsUA.WeightedArityNerveSpec

open CategoryTheory CategoryTheory.Category MonoidalCategory
open scoped MonoidalClosed
open EnrichedNaturalHomSpec WeightedLimitsSpec

universe w v i u

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
  {A : Type i} [EnrichedCategory V A] {K : Type u} [EnrichedCategory V K]

/-- Existence of all small weighted colimits in the ambient enriched category. -/
def SmallWeightedCocomplete (K : Type u) [EnrichedCategory V K] : Prop :=
  ∀ {J : Type i} [EnrichedCategory V J] (W : EnrichedFunctor V Jᵒᵖ V),
    HasColimitsOfWeight K W

/-- Each object has some flat presentation by a diagram of arities. -/
def FlatGenerated (Φ : WeightClassSpec.Class.{w, v, i} V)
    (incl : EnrichedFunctor V A K) : Prop :=
  ∀ x : K, ∃ (J : Type i) (_ : EnrichedCategory V J) (W : EnrichedFunctor V Jᵒᵖ V)
    (H : EnrichedFunctor V J A) (_ : WeightClassSpec.Flat Φ W)
    (c : Cocone W (H.comp V incl) x), IsColimit c

/-- The presheaf with value K(i(a), x) and its action by precomposition. -/
abbrev nervePresheaf (incl : EnrichedFunctor V A K) (x : K) : EnrichedFunctor V Aᵒᵖ V :=
  sections (opposite incl) x

/-- The canonical cocone has identity legs on the restricted hom-objects. -/
def evaluationCocone (incl : EnrichedFunctor V A K) (x : K) :
    Cocone (nervePresheaf incl x) incl x :=
  EnrichedBasicsSpec.id (nervePresheaf incl x)

/-- The enriched action of the nerve is postcomposition at each arity. -/
def HasNerveAction (ops : WeightClassSpec.Operations V Aᵒᵖ) (incl : EnrichedFunctor V A K)
    (N : letI := EnrichedPointwiseSpec.enrichment ops
         EnrichedFunctor V K (Presheaf V A)) : Prop :=
  letI := EnrichedPointwiseSpec.enrichment ops
  (∀ x, (N.obj x).toEnrichedFunctor = nervePresheaf incl x) ∧
  ∀ x y (a : Aᵒᵖ),
    HEq (N.map x y ≫ proj (N.obj x).toEnrichedFunctor (N.obj y).toEnrichedFunctor a)
      ((homFrom (V := V) (incl.obj a.unop)).map x y)

def NerveConstruction : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
    {A : Type i} [EnrichedCategory V A] {K : Type u} [EnrichedCategory V K]
    (ops : WeightClassSpec.Operations V Aᵒᵖ) (incl : EnrichedFunctor V A K),
    letI := EnrichedPointwiseSpec.enrichment ops
    ∃ N : EnrichedFunctor V K (Presheaf V A), HasNerveAction ops incl N

/-- The realization functor is left adjoint to the nerve. Its adjunction
comparisons are the hom-object comparisons of the chosen weighted colimits. -/
def IsRealization (ops : WeightClassSpec.Operations V Aᵒᵖ) (incl : EnrichedFunctor V A K)
    (N : letI := EnrichedPointwiseSpec.enrichment ops
         EnrichedFunctor V K (Presheaf V A)) : Prop :=
  letI := EnrichedPointwiseSpec.enrichment ops
  ∃ (L : EnrichedFunctor V (Presheaf V A) K)
    (adj : EnrichedAdjunctionSpec.HomIsoData L N),
    (∀ F : Presheaf V A, ∃ c : Cocone F.toEnrichedFunctor incl (L.obj F),
      IsColimit c ∧ ∀ x : K,
        ∃ f : (L.obj F ⟶[V] x) ⟶ homObj F.toEnrichedFunctor (nervePresheaf incl x),
          IsComparison c x f ∧ HEq (adj.homIso F x).hom f) ∧
    ∀ x : K, IsColimit (evaluationCocone incl x) →
      IsIso (ForgetEnrichment.homOf V (eId V (N.obj x) ≫ (adj.homIso (N.obj x) x).inv))

/-- The representable test for continuity of each nerve presheaf. -/
def NerveContinuity : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
    {A : Type i} [EnrichedCategory V A] {K : Type u} [EnrichedCategory V K]
    (Φ : WeightClassSpec.Class.{w, v, i} V) (incl : EnrichedFunctor V A K),
    WeightClassSpec.Cocontinuous Φ incl →
    ∀ x : K, WeightClassSpec.Continuous Φ (nervePresheaf incl x)

/-- The local arity hypotheses of the weighted nerve statement. -/
structure ArityHypotheses (Φ : WeightClassSpec.Class.{w, v, i} V) (incl : EnrichedFunctor V A K) :
    Prop where
  fullyFaithful : EnrichedBasicsSpec.fullyFaithful incl
  cocomplete : WeightClassSpec.Cocomplete Φ A
  preservesColimits : WeightClassSpec.Cocontinuous Φ incl
  presentable : ∀ a : A, WeightClassSpec.Presentable Φ (incl.obj a)
  generates : FlatGenerated Φ incl

/-- The canonical flat density formula, and the fully faithful accessible nerve
with precisely the continuous presheaves as its replete image. -/
def WeightedNerve : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
    {A : Type i} [EnrichedCategory V A] {K : Type u} [EnrichedCategory V K]
    (Φ : WeightClassSpec.Class.{w, v, i} V) (ops : WeightClassSpec.Operations V Aᵒᵖ)
    (incl : EnrichedFunctor V A K),
    WeightClassSpec.LocallySmall Φ → WeightClassSpec.Saturated Φ → WeightClassSpec.AxiomA Φ →
    SmallWeightedCocomplete (V := V) K → ArityHypotheses Φ incl →
    letI := EnrichedPointwiseSpec.enrichment ops
    ∃ N : EnrichedFunctor V K (Presheaf V A),
      HasNerveAction ops incl N ∧
      IsRealization ops incl N ∧
      EnrichedBasicsSpec.fullyFaithful N ∧
      WeightClassSpec.Accessible Φ N ∧
      (∀ F : Presheaf V A, (∃ x : K, Nonempty (F ≅ N.obj x)) ↔
        WeightClassSpec.Continuous Φ F.toEnrichedFunctor) ∧
      ∀ x : K, WeightClassSpec.Flat Φ (nervePresheaf incl x) ∧ IsColimit (evaluationCocone incl x)

end TopicsUA.WeightedArityNerveSpec
