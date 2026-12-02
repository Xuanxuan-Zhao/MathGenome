import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.PinAndCrucialTableWitness

/-! V212, transport of a dividing pin to the row congruences of a crucial table,
and exclusion of binary absorbing or central pins for linear tables. -/

namespace TopicsUA.CSP.TransportFromPinSpec

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open Strong.StepsSpec
open FailingStrongCapsSpec (Meets binaryProjection)
open PinAndCrucialTableWitnessSpec (lower)
open CrucialInstanceSpec (crucialTable isRowCongruence tableLinearType)

universe u v

/-- The classification of a single PC or linear pin and its ambient congruence. -/
def transportDividingPin : Prop :=
  ∀ {V : Type v} [Finite V] {D : V → Type u} [∀ j, Finite (D j)] [∀ j, Nonempty (D j)]
    {n : ℕ} (I : TableInstance D) (A : ∀ j, Algebra (signature n) (D j))
    (k : I.Index) (U : ∀ j, Set (D j)) (z : V) (B : Set (D z))
    (t : DividingType) (ξ : Congruence (A z)),
    I.CompatibleSpec A → I.SubdirectSolutionsSpec →
    (∀ j, isStrong (A j) () (U j)) → Meets I.solutionsSpec U →
    (t = .PC ∨ t = .L) → dividingStep () t ξ B (U z) →
    crucialTable I A (lower U z B) k →
    (I.table k).rows ≠ Set.univ →
    (∀ j : (I.table k).scope, (I.table k).RectangularAtSpec j) →
    (∀ j : (I.table k).scope, ∃ σ, isRowCongruence (I.table k) A j σ ∧
      Bridges.Spec.IsIrreducible σ) →
    ∀ x : (I.table k).scope, ∃ ω, isRowCongruence (I.table k) A x ω ∧
      dividingType t ω ∧
      ∃ R, Bridges.Spec.IsBridge ξ ω R ∧
        binaryProjection I.solutionsSpec z x.val ⊆ Bridges.Spec.diagonal R

/-- No proper binary absorbing or central pin can have a crucial linear table
under the subdirectness and strong-cap hypotheses of V212. -/
def excludeAbsorbingPin : Prop :=
  ∀ {V : Type v} [Finite V] {D : V → Type u} [∀ j, Finite (D j)] [∀ j, Nonempty (D j)]
    {n : ℕ} (I : TableInstance D) (A : ∀ j, Algebra (signature n) (D j))
    (k : I.Index) (U : ∀ j, Set (D j)) (z : V) (B : Set (D z)),
    I.CompatibleSpec A → I.SubdirectSolutionsSpec →
    (∀ j, isStrong (A j) () (U j)) → Meets I.solutionsSpec U →
    (baStep (A z) () B (U z) ∨ centerStep (A z) () B (U z)) →
    crucialTable I A (lower U z B) k →
    (I.table k).rows ≠ Set.univ → tableLinearType (I.table k) A → False

end TopicsUA.CSP.TransportFromPinSpec
