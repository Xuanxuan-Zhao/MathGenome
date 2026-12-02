import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightClass

/-! Small presentable arities in a category with a B1 presentation. -/

namespace TopicsUA.WeightedArityExistenceSpec

open CategoryTheory
open scoped MonoidalClosed
open EnrichedNaturalHomSpec WeightedLimitsSpec WeightClassSpec

universe w v i u

/-- The B1 presentation yields weighted cocompleteness and a small full
subcategory of presentable objects that generates under flat colimits.
The arities are given by a fully faithful functor from a small category of labels. -/
def ArityExistence : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {K : Type u} [EnrichedCategory V K] (Φ : Class.{w,v,i} V),
    LocallySmall Φ → Saturated Φ → AxiomA Φ → B1 Φ K →
    (∀ {J : Type i} [EnrichedCategory V J] (W : EnrichedFunctor V Jᵒᵖ V),
      HasColimitsOfWeight K W) ∧
    ∃ (A : Type i) (_ : EnrichedCategory V A) (I : EnrichedFunctor V A K),
      (∀ a b, IsIso (I.map a b)) ∧
      Cocomplete Φ A ∧ Cocontinuous Φ I ∧
      (∀ a, Presentable Φ (I.obj a)) ∧
      ∀ x : K, ∃ (J : Type i) (_ : EnrichedCategory V J)
        (W : EnrichedFunctor V Jᵒᵖ V) (H : EnrichedFunctor V J A),
        Flat Φ W ∧ ∃ c : Cocone W (H.comp V I) x, IsColimit c

end TopicsUA.WeightedArityExistenceSpec
