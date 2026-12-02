import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.FreeWeightedCompletion
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedChangeOfIndex

/-! Reflection into the full enriched subcategory of weighted-limit-preserving functors. -/

noncomputable section

namespace TopicsUA.ContinuousFunctorReflectionSpec

open CategoryTheory MonoidalCategory
open EnrichedNaturalHomSpec WeightedLimitsSpec FreeWeightedCompletionSpec
open EnrichedChangeOfIndexSpec
open scoped MonoidalClosed

universe w v i

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
  {D : Type i} [EnrichedCategory V D] {Φ : WeightClassSpec.Class.{w,v,i} V}

/-- The full enriched inclusion of the continuous functors. -/
def inclusion (ops : WeightClassSpec.Operations V D) :
    letI := EnrichedPointwiseSpec.enrichment ops
    letI := continuousEnrichment (Φ := Φ) ops
    EnrichedFunctor V (ContinuousFunctors Φ D V) (FunctorCategory V D V) := by
  letI := EnrichedPointwiseSpec.enrichment ops
  letI := continuousEnrichment (Φ := Φ) ops
  exact {
    obj F := F.obj
    map _ _ := 𝟙 _
    map_id F := Category.comp_id _
    map_comp F G H := by
      rw [Category.comp_id, id_tensorHom_id, Category.id_comp]
      rfl }

/-- The reflection computed via restriction to the free completion and the
covariant Kan extension along the right adjoint of its Yoneda inclusion. -/
def KanComputation (ops : WeightClassSpec.Operations V D)
    (L : letI := EnrichedPointwiseSpec.enrichment ops
         letI := continuousEnrichment (Φ := Φ) ops
         EnrichedFunctor V (FunctorCategory V D V) (ContinuousFunctors Φ D V)) : Prop :=
  letI := EnrichedPointwiseSpec.enrichment ops
  letI := continuousEnrichment (Φ := Φ) ops
  ∃ X : Completion Φ D ops,
    letI := X.limitEnrichment
    ∃ (r : EnrichedFunctor V X.LimitCategory D) (opsX : WeightClassSpec.Operations V X.LimitCategory),
      Nonempty (EnrichedAdjunctionSpec.HomIsoData X.k r) ∧
      letI := continuousEnrichment (Φ := Φ) opsX
      ∃ (e : EnrichedEquivalence V (ContinuousFunctors Φ X.LimitCategory V)
              (FunctorCategory V D V))
        (R : EnrichedFunctor V (ContinuousFunctors Φ D V) (ContinuousFunctors Φ X.LimitCategory V))
        (Lan : EnrichedFunctor V (ContinuousFunctors Φ X.LimitCategory V) (ContinuousFunctors Φ D V)),
        (∀ G, (e.functor.obj G).toEnrichedFunctor = X.k.comp V G.obj.toEnrichedFunctor) ∧
        (∀ F G d, HEq
          (e.functor.map F G ≫ proj (e.functor.obj F).toEnrichedFunctor
            (e.functor.obj G).toEnrichedFunctor d)
          (proj F.obj.toEnrichedFunctor G.obj.toEnrichedFunctor (X.k.obj d))) ∧
        (∀ F, (R.obj F).obj.toEnrichedFunctor = r.comp V F.obj.toEnrichedFunctor) ∧
        (∀ F G p, HEq
          (R.map F G ≫ proj (R.obj F).obj.toEnrichedFunctor (R.obj G).obj.toEnrichedFunctor p)
          (proj F.obj.toEnrichedFunctor G.obj.toEnrichedFunctor (r.obj p))) ∧
        Nonempty (StrictNatIso (R.comp V e.functor) (inclusion (Φ := Φ) ops)) ∧
        Nonempty (EnrichedAdjunctionSpec.HomIsoData Lan R) ∧
        ∀ G, (∃ p : PointwiseFormula (opposite r) (asOppositePresheaf G.obj.toEnrichedFunctor)
            (asOppositePresheaf (Lan.obj G).obj.toEnrichedFunctor), PointwiseUniversal p) ∧
          Nonempty (StrictNatIso (L.obj (e.functor.obj G)).obj.toEnrichedFunctor
            (Lan.obj G).obj.toEnrichedFunctor)

/-- Under the weight-class hypotheses, the full inclusion has an enriched left
adjoint computed by the continuous covariant Kan extension, and the continuous
functors admit all small weighted colimits. -/
def Reflection : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {D : Type i} [EnrichedCategory V D] (Φ : WeightClassSpec.Class.{w,v,i} V)
    (ops : WeightClassSpec.Operations V D),
    WeightClassSpec.LocallySmall Φ → WeightClassSpec.Saturated Φ →
    WeightClassSpec.AxiomA Φ → WeightClassSpec.Complete Φ D →
    letI := EnrichedPointwiseSpec.enrichment ops
    letI := continuousEnrichment (Φ := Φ) ops
    (∃ L : EnrichedFunctor V (FunctorCategory V D V) (ContinuousFunctors Φ D V),
      Nonempty (EnrichedAdjunctionSpec.HomIsoData L (inclusion (Φ := Φ) ops)) ∧
      KanComputation ops L) ∧
    ∀ {J : Type i} [EnrichedCategory V J] (W : EnrichedFunctor V Jᵒᵖ V),
      HasColimitsOfWeight (ContinuousFunctors Φ D V) W

end TopicsUA.ContinuousFunctorReflectionSpec
