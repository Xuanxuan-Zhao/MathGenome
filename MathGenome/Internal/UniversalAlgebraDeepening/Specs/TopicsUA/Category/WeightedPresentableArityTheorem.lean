import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightedArityNerve

/-! The existence and nerve of small weighted presentable arities (CA07). -/

noncomputable section

namespace TopicsUA.WeightedPresentableArityTheoremSpec

open CategoryTheory
open scoped MonoidalClosed
open EnrichedNaturalHomSpec WeightedLimitsSpec WeightedArityNerveSpec

universe w v i u

/-- Under Axiom A and B1, the ambient category admits small weighted colimits
and a small generating choice of presentable arities. Every such choice gives
the enriched nerve and its canonical flat presentations. -/
def WeightedPresentableArityTheorem : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
    {K : Type u} [EnrichedCategory V K] (Φ : WeightClassSpec.Class.{w, v, i} V),
    WeightClassSpec.LocallySmall Φ → WeightClassSpec.Saturated Φ →
    WeightClassSpec.AxiomA Φ → WeightClassSpec.B1 Φ K →
    SmallWeightedCocomplete (V := V) K ∧
    (∃ (A : Type i) (_ : EnrichedCategory V A) (incl : EnrichedFunctor V A K),
      ArityHypotheses Φ incl) ∧
    ∀ {A : Type i} [EnrichedCategory V A] (incl : EnrichedFunctor V A K),
      ArityHypotheses Φ incl →
      ∃ ops : WeightClassSpec.Operations V Aᵒᵖ,
        letI := EnrichedPointwiseSpec.enrichment ops
        ∃ N : EnrichedFunctor V K (Presheaf V A),
          HasNerveAction ops incl N ∧
          IsRealization ops incl N ∧
          EnrichedBasicsSpec.fullyFaithful N ∧
          WeightClassSpec.Accessible Φ N ∧
          (∀ F : Presheaf V A, (∃ x : K, Nonempty (F ≅ N.obj x)) ↔
            WeightClassSpec.Continuous Φ F.toEnrichedFunctor) ∧
          ∀ x : K, WeightClassSpec.Flat Φ (nervePresheaf incl x) ∧
            IsColimit (evaluationCocone incl x)

end TopicsUA.WeightedPresentableArityTheoremSpec
