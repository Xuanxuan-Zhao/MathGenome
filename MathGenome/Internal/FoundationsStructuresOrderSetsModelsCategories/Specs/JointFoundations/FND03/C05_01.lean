import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Skeleton

open FirstOrder FirstOrder.Language JointFoundations.FND03
universe u v w j

namespace Specs.JointFoundations.FND03

/-- The ordinal clause applies to every elementary hull from stretchSkeleton,
including when the skeleton repeats. -/
def ordinalHullTypes_type : Prop :=
  ∀ {L : Language.{u,v}} [Countable (L.sum L.skolem₁).Symbols]
    {N : Type w} [(L.sum L.skolem₁).Structure N] [Nonempty N]
    {J : Type j} [LinearOrder J] [WellFoundedLT J] [Infinite J] (r : J → N),
    IsIndiscernibleOver_value (L.sum L.skolem₁) ∅ (fun j (_ : Unit) => r j) →
    let ι : L →ᴸ L.sum L.skolem₁ := LHom.sumInl
    letI := ι.reduct N
    let H := Substructure.closure (L.sum L.skolem₁) (Set.range r)
    ∀ he : (ι.substructureReduct H).IsElementary,
      let E : L.ElementarySubstructure N := ⟨_, he⟩
      ∀ [Nonempty E] (B : Set E), B.Countable → ∀ n : ℕ,
        (Set.range (fun x : Fin n → E => (namedTheory L B).typeOf x)).Countable

end Specs.JointFoundations.FND03
