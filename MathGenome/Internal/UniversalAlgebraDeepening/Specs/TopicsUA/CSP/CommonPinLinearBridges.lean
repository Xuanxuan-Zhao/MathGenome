import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CrucialInstanceDefinitions

namespace TopicsUA.CSP.CommonPinLinearBridgesSpec

open UniversalAlgebra CrucialInstanceSpec

universe s u v

variable {V : Type v} {D : V → Type u}

/-- The variables that occur in at least one original table. -/
noncomputable def usedVariables (I : TableInstance D) : Finset V := by
  classical
  exact Finset.univ.biUnion fun k : I.Index => (I.table k).scope

/-- Keep every occurrence and its entire scope, with variable labels in the used support. -/
noncomputable def supportedOccurrence (I : TableInstance D) (k : I.Index) :
    I.ProjectedOccurrence (usedVariables I) := by
  classical
  refine ⟨k, (I.table k).scope.subtype (· ∈ usedVariables I), ?_⟩
  intro i
  exact Finset.mem_subtype.mp i.property

noncomputable def supportedProjection (I : TableInstance D) : I.ProjectionInstance :=
  ⟨usedVariables I, List.ofFn (supportedOccurrence I)⟩

/-- V214's structural alternative in the common linear pin case. In the second
branch the cover is the identity and the subinstance retains all occurrences on
their used support. -/
def assembly : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
    [Finite V] [∀ x, Finite (D x)] [∀ x, Nonempty (D x)]
    (I : TableInstance D) (A : ∀ x, Algebra S (D x)) (w : S.Symbol)
    (U : ∀ x, Set (D x)),
    I.CompatibleSpec A →
    crucial I A U → supportedIncidenceIrreducible I → I.CycleConsistentSpec →
    (∀ k : I.Index, (I.table k).scope.Nonempty) →
    strongCaps A w U → I.ArcConsistentCapSpec U →
    (∀ k, rectangular (I.table k)) →
    ∀ (z : V) (σ : Congruence (A z)),
    Strong.StepsSpec.divides w σ (U z) → Strong.StepsSpec.linear σ →
    (∀ (k : I.Index) (i : (I.table k).scope),
      ∃ θ : Congruence (A i.val),
        isRowCongruence (I.table k) A i θ ∧ Strong.StepsSpec.linear θ ∧
        ∃ (R : Set ((D z × D z) × (D i.val × D i.val))) (p : I.Walk z i.val),
          Bridges.Spec.IsBridge σ θ R ∧
          ∀ a b, p.relSpec a b → (a, b) ∈ Bridges.Spec.diagonal R) →
    (bridgeConnected I A ∧ linearType I A ∧ I.SubdirectSolutionsSpec) ∨
      (labelledExpandedCover I id I some A A ∧ crucial I A U ∧
        let P := supportedProjection I
        P.AllUsedSpec ∧ P.toInstanceSpec.LinkedSpec ∧
          bridgeConnected P.toInstanceSpec (fun x => A x.val) ∧
          ¬ P.toInstanceSpec.SubdirectSolutionsSpec)

end TopicsUA.CSP.CommonPinLinearBridgesSpec
