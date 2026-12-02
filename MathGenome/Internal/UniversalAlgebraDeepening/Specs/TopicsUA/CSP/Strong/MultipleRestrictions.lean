import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.ChainCongruenceSaturation
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.SurjectivePreimages

/-! Independent specifications for the multiple restriction, projection and saturation assertions of SA14. -/

namespace TopicsUA.CSP.Strong.MultipleRestrictionsSpec

open UniversalAlgebra StepsSpec
open OperationIdentitiesSpec (signature)
open SurjectivePreimagesSpec (relationProjection relationRestriction)


/-- A weak multiple step can be realized by a chain of individual dividing
steps, all of the given type. The chain records each ambient congruence
with its standard dividing label. -/
def multipleStepChain.{u} : Prop :=
  ∀ {n : ℕ} {A : Type u} [Finite A] {M : Algebra (signature n) A}
    {B C : Set A} {t : DividingType},
    isStrong M () B → isWeakStep (M := M) () (.multiple t) C B →
    ∃ c : Chain M () C B, ∀ j : Fin c.length, ∃ σ : Congruence M,
      c.label j = .D σ ∧ dividingStep () t σ (c.domain j.succ) (c.domain j.castSucc)

/-- A coordinatewise strong restriction gives a relative strong chain in
the subdirect relation and in each coordinate projection. -/
def relationStrongChains.{u, i} : Prop :=
  ∀ {I : Type i} {X : I → Type u} {n : ℕ}
    {P : ∀ j, Algebra (signature n) (X j)} {R : Set (∀ j, X j)}
    [Finite I] [∀ j, Finite (X j)]
    (hR : IsSubuniverse (Algebra.pi P) R) (B C : ∀ j, Set (X j)),
    2 ≤ n → (∀ j, Function.Surjective (relationProjection hR j)) →
    (∀ j, isStrong (P j) () (B j)) → (∀ j, isStrongIn (P j) () (C j) (B j)) →
    (relationRestriction (R := R) B).Nonempty → (relationRestriction (R := R) C).Nonempty →
    isStrongIn hR.algebra () (relationRestriction C) (relationRestriction B) ∧
      ∀ j, isStrongIn (P j) () (relationProjection hR j '' relationRestriction C)
        (relationProjection hR j '' relationRestriction B)

/-- A coordinatewise weak multiple step of a common type gives that weak
multiple type in the subdirect relation and in each S-free parent projection. -/
def relationMultipleSteps.{u, i} : Prop :=
  ∀ {I : Type i} {X : I → Type u} {n : ℕ}
    {P : ∀ j, Algebra (signature n) (X j)} {R : Set (∀ j, X j)}
    [Finite I] [∀ j, Finite (X j)]
    (hR : IsSubuniverse (Algebra.pi P) R) (B C : ∀ j, Set (X j)) {t : DividingType},
    2 ≤ n → (∀ j, Function.Surjective (relationProjection hR j)) →
    (∀ j, isStrong (P j) () (B j)) →
    (∀ j, isWeakStep (M := P j) () (.multiple t) (C j) (B j)) →
    (relationRestriction (R := R) B).Nonempty → (relationRestriction (R := R) C).Nonempty →
    isWeakStep (M := hR.algebra) () (.multiple t) (relationRestriction C) (relationRestriction B) ∧
      ∀ j, (∀ hB' : IsSubuniverse (P j) (relationProjection hR j '' relationRestriction B),
        sFree () hB') →
        isWeakStep (M := P j) () (.multiple t) (relationProjection hR j '' relationRestriction C)
          (relationProjection hR j '' relationRestriction B)

/-- The strong chain of saturated stages, with consecutive equalities skipped. -/
def strongChainSaturation.{u} : Prop :=
  ChainCongruenceSaturationSpec.strongChainSaturation.{u}

/-- The same individual dividing step after saturation by a smaller congruence. -/
def dividingStepSaturation.{u} : Prop :=
  ChainCongruenceSaturationSpec.dividingStepSaturation.{u}

end TopicsUA.CSP.Strong.MultipleRestrictionsSpec
