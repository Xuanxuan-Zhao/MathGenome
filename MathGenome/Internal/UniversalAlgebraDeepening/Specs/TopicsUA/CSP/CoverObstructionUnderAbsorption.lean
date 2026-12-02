import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.BridgePaths
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CrucialWeakening

/-! The cover obstruction in the proof of V214. -/

namespace TopicsUA.CSP.CoverObstructionUnderAbsorptionSpec

universe u v w

open Strong.StepsSpec

/-- In a cycle-consistent crucial instance, a linked bridge-connected subinstance
with nonsubdirect ambient solutions obstructs solvability before a uniform binary
absorption or center reduction. The embeddings select retained variables and
constraint occurrences, with the selected tables kept intact. -/
def coverObstruction : Prop :=
  ∀ {X : Type v} {D : X → Type u} [Finite X] [∀ x, Finite (D x)] [∀ x, Nonempty (D x)]
    {n : ℕ} (f : DomainOperations D n) (J : TableInstance D)
    (U V : ∀ x, Set (D x)),
    let A := WalksSpec.domainAlgebras f
    WalksSpec.specialWNUFamily f →
    J.CompatibleSpec A →
    J.CycleConsistentSpec →
    CrucialInstanceSpec.crucial J A V →
    ((∀ x, isWeakStep (M := A x) () .BA (V x) (U x)) ∨
      (∀ x, isWeakStep (M := A x) () .C (V x) (U x))) →
    (∃ (Y : Type w) (includeVar : Y ↪ X)
      (K : TableInstance (fun y => D (includeVar y)))
      (includeTable : K.Index ↪ J.Index),
      (∀ k, CrucialWeakeningSpec.exactCopy includeVar
        (J.table (includeTable k)) (K.table k)) ∧
      K.LinkedSpec ∧
      CrucialInstanceSpec.bridgeConnected K (fun y => A (includeVar y)) ∧
      ¬ K.SubdirectSolutionsSpec) →
    ¬ (J.capSpec U).SolvableSpec

end TopicsUA.CSP.CoverObstructionUnderAbsorptionSpec
