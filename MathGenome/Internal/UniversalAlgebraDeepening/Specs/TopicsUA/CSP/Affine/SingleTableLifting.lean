import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Affine.Basic

namespace TopicsUA.CSP.Affine.SingleTableLiftingSpec

open UniversalAlgebra

universe u v

/-- For one occurrence, lifting is exactly membership in its scoped quotient image. -/
def liftingSetIffQuotientImage : Prop :=
  ∀ {m : ℕ} {V : Type v} {D : V → Type u}
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily A) (I : TableInstance D) (k : I.Index),
    (∀ j : I.Index, j = k) →
    ∀ b : F.space.Point, b ∈ BasicSpec.liftingSet F I ↔
      (fun i : (I.table k).scope => F.parametrization b i.val) ∈
        (fun r : ScopeTuple D (I.table k).scope =>
          fun i : (I.table k).scope => BasicSpec.quotientMap (F.quotients i.val) (r i)) ''
            (I.table k).rows

/-- A minimally deficient one-table instance has no lifts or one affine equation
whose solution set has total codimension one. -/
def singleTableLifting : Prop :=
  ∀ {m : ℕ} {V : Type v} {D : V → Type u}
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    [∀ x, Finite (D x)] (F : ParameterFamily A) (I : TableInstance D) (k : I.Index),
    (∀ j : I.Index, j = k) → I.CompatibleSpec A → BasicSpec.minimallyDeficient F I →
    BasicSpec.liftingSet F I = ∅ ∨
      ∃ e : Equation F.space.toPrimeSpace,
        BasicSpec.equationPoints e = BasicSpec.liftingSet F I ∧
          BasicSpec.isAffineOfCodimension (BasicSpec.liftingSet F I) 1

end TopicsUA.CSP.Affine.SingleTableLiftingSpec
