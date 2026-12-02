import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Instances.ExpandedCover
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Steps

/-! Incidence tests, cap restrictions and bridge connectivity for V208. -/

namespace TopicsUA.CSP

open UniversalAlgebra

universe s u v w

namespace CrucialInstanceSpec

variable {V : Type v} {W : Type w} {D : V → Type u}
variable {S : UniversalAlgebra.Signature.{s}}

/-- Unused variable vertices are omitted. All table occurrences, including nullary
occurrences, have their own vertices. -/
def scopeIncidence (I : TableInstance D) :
    SimpleGraph ({x // I.UsedSpec x} ⊕ I.Index) where
  Adj
    | .inl x, .inr k => x.val ∈ (I.table k).scope
    | .inr k, .inl x => x.val ∈ (I.table k).scope
    | _, _ => False
  symm := ⟨by rintro (x | k) (y | l) h <;> exact h⟩
  loopless := ⟨by rintro (x | k) h <;> exact h⟩

def incidenceConnected (I : TableInstance D) : Prop :=
  (scopeIncidence I).Connected

/-- Incidence connectivity uses the support, while linkedness and subdirectness
test every retained variable with its original ambient domain. -/
def incidenceIrreducible (I : TableInstance D) : Prop :=
  ∀ P : I.ProjectionInstance, incidenceConnected P.toInstanceSpec →
    ¬ P.toInstanceSpec.LinkedSpec → P.toInstanceSpec.SubdirectSolutionsSpec

/-- In the supported test the retained variables are exactly the union of the projected scopes. -/
def supportedIncidenceIrreducible (I : TableInstance D) : Prop :=
  ∀ P : I.ProjectionInstance, P.AllUsedSpec → incidenceConnected P.toInstanceSpec →
    ¬ P.toInstanceSpec.LinkedOnUsedSpec → P.toInstanceSpec.SubdirectSolutionsSpec

def strongCaps [∀ x, Finite (D x)] (A : ∀ x, Algebra S (D x)) (w : S.Symbol)
    (U : ∀ x, Set (D x)) : Prop :=
  ∀ x, Strong.StepsSpec.isStrong (A x) w (U x)

/-- Old labels are designated by a partial map from cover variables to original names.
Fresh copies have no old label. Disjoint pieces can be renamed using the two injections
into a sum before identifying the labels intended to be shared. -/
def fixesOldLabels (parent : W → V) (oldLabel : W → Option V) : Prop :=
  (∀ x y, oldLabel x = some y → parent x = y) ∧
    (∀ ⦃x x' y⦄, oldLabel x = some y → oldLabel x' = some y → x = x')

/-- A distinct-parent occurrence is a compatible consequence of a parent table.
A same-parent occurrence contains every diagonal tuple. -/
def labelledExpandedCover (I : TableInstance D) (parent : W → V)
    (J : TableInstance (fun x => D (parent x))) (oldLabel : W → Option V)
    (A : ∀ x, Algebra S (D x)) (B : ∀ x, Algebra S (D (parent x))) : Prop :=
  (∀ x, B x = A (parent x)) ∧ fixesOldLabels parent oldLabel ∧
    ∀ k : J.Index,
      ((J.table k).CompatibleSpec B ∧
        Function.Injective (fun i : (J.table k).scope => parent i.val) ∧
        ∃ l : I.Index, ∃ h : ∀ i : (J.table k).scope, parent i.val ∈ (I.table l).scope,
          ∀ r ∈ (I.table l).rows, ExpandedCoverSpec.copyRow parent h r ∈ (J.table k).rows) ∨
      ((∀ i j : (J.table k).scope, parent i.val = parent j.val) ∧
        ∀ a : ∀ x, D x, (J.table k).holdsSpec (fun x => a (parent x)))

def crucialTable [∀ x, Finite (D x)] (I : TableInstance D)
    (A : ∀ x, Algebra S (D x)) (U : ∀ x, Set (D x)) (k : I.Index) : Prop :=
  ¬ (I.capSpec U).SolvableSpec ∧
    ((I.replaceByWeakeningsSpec A k).capSpec U).SolvableSpec ∧
      ∀ i : (I.table k).scope, ¬ (I.table k).DummySpec i

def crucial [∀ x, Finite (D x)] (I : TableInstance D)
    (A : ∀ x, Algebra S (D x)) (U : ∀ x, Set (D x)) : Prop :=
  Nonempty I.Index ∧ ∀ k, crucialTable I A U k

/-- Across a cut, the other three corners of a rectangle force the fourth.
The two parts are the variables in the cut and its complement in the table scope. -/
def rectangularAcross (T : Table D) (p : Finset V) : Prop :=
  ∀ a b c d : ScopeTuple D T.scope, a ∈ T.rows → b ∈ T.rows → c ∈ T.rows →
    (∀ i : T.scope, i.val ∈ p → a i = b i ∧ c i = d i) →
    (∀ i : T.scope, i.val ∉ p → a i = c i ∧ b i = d i) → d ∈ T.rows

def rectangular (T : Table D) : Prop :=
  ∀ p ⊆ T.scope, rectangularAcross T p

/-- The characterization of DB04's row congruence, expressed independently of its
construction from proofs of compatibility, subdirectness and row rectangularity. -/
def isRowCongruence (T : Table D) (A : ∀ x, Algebra S (D x)) (i : T.scope)
    (σ : Congruence (A i.val)) : Prop :=
  ∀ a b, σ a b ↔ T.sameColumnSpec i a b

def reflexiveBridgeAt (I : TableInstance D) (A : ∀ x, Algebra S (D x))
    (k l : I.Index) (x : V) (hk : x ∈ (I.table k).scope) (hl : x ∈ (I.table l).scope) : Prop :=
  ∃ σ τ : Congruence (A x),
    isRowCongruence (I.table k) A ⟨x, hk⟩ σ ∧
    isRowCongruence (I.table l) A ⟨x, hl⟩ τ ∧
    ∃ R, Bridges.Spec.IsBridge σ τ R ∧ Bridges.Spec.IsReflexive R

private theorem reflexiveBridgeAt_symm {I : TableInstance D} {A : ∀ x, Algebra S (D x)}
    {k l : I.Index} {x : V} {hk : x ∈ (I.table k).scope} {hl : x ∈ (I.table l).scope}
    (h : reflexiveBridgeAt I A k l x hk hl) : reflexiveBridgeAt I A l k x hl hk := by
  rcases h with ⟨σ, τ, hs, ht, R, ⟨hσ, hτ, hc, hsat, hleft, hright, htest⟩, href⟩
  let Q : Set ((D x × D x) × (D x × D x)) := Prod.swap ⁻¹' R
  have hL : Bridges.Spec.leftProjection Q = Bridges.Spec.rightProjection R := by
    ext p
    exact ⟨fun ⟨q, hq, he⟩ => ⟨q.swap, hq, he⟩,
      fun ⟨q, hq, he⟩ => ⟨q.swap, by simpa [Q] using hq, he⟩⟩
  have hR : Bridges.Spec.rightProjection Q = Bridges.Spec.leftProjection R := by
    ext p
    exact ⟨fun ⟨q, hq, he⟩ => ⟨q.swap, hq, he⟩,
      fun ⟨q, hq, he⟩ => ⟨q.swap, by simpa [Q] using hq, he⟩⟩
  refine ⟨τ, σ, ht, hs, Q, ⟨hτ, hσ, ?_, ?_, hL ▸ hright, hR ▸ hleft, ?_⟩, ?_⟩
  · intro f a ha
    exact hc f (fun i => (a i).swap) ha
  · intro a a' b b' c c' d d' ha hb hd he hmem
    exact hsat hd he ha hb hmem
  · exact fun p q hpq => (htest q p hpq).symm
  · rintro ⟨a, b⟩ (hab : a = b)
    subst b
    exact href (a := (a, a)) rfl

def bridgeGraph (I : TableInstance D) (A : ∀ x, Algebra S (D x)) : SimpleGraph I.Index where
  Adj k l := k ≠ l ∧ ∃ x hk hl, reflexiveBridgeAt I A k l x hk hl
  symm := ⟨by
    rintro k l ⟨hne, x, hk, hl, h⟩
    exact ⟨hne.symm, x, hl, hk, reflexiveBridgeAt_symm h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def bridgeConnected (I : TableInstance D) (A : ∀ x, Algebra S (D x)) : Prop :=
  (∀ k, rectangular (I.table k) ∧
    ∀ i : (I.table k).scope, ∃ σ, isRowCongruence (I.table k) A i σ ∧
      Bridges.Spec.IsIrreducible σ) ∧ (bridgeGraph I A).Connected

/-- Each coordinate is rectangular and its row congruence is linear. -/
def tableLinearType (T : Table D) (A : ∀ x, Algebra S (D x)) : Prop :=
  ∀ i : T.scope, T.RectangularAtSpec i ∧
    ∃ σ, isRowCongruence T A i σ ∧ Strong.StepsSpec.linear σ

def linearType (I : TableInstance D) (A : ∀ x, Algebra S (D x)) : Prop :=
  ∀ k, tableLinearType (I.table k) A

/-- Filter out nullary occurrences for comparison on the same ambient variables.
Solution preservation requires the removed occurrences to be full. -/
def omitNullary (I : TableInstance D) : TableInstance D :=
  ⟨I.constraints.filter (fun T => decide T.scope.Nonempty)⟩

def scopeConnectivityComparison : Prop :=
  ∀ {V : Type v} {D : V → Type u} (I : TableInstance D),
    (∀ k : I.Index, (I.table k).scope.Nonempty) →
    (incidenceConnected I ↔ I.usedScopeGraphSpec.Connected)

def incidenceConnected_noNullary : Prop :=
  ∀ {V : Type v} {D : V → Type u} (I : TableInstance D),
    incidenceConnected I → (∃ x, I.UsedSpec x) → ∀ k : I.Index, (I.table k).scope.Nonempty

def omitNullaryPreservesSolutions : Prop :=
  ∀ {V : Type v} {D : V → Type u} (I : TableInstance D),
    (∀ k : I.Index, (I.table k).scope = ∅ → (I.table k).rows.Nonempty) →
    (omitNullary I).solutionsSpec = I.solutionsSpec

def omitNullaryPreservesGraphs : Prop :=
  ∀ {V : Type v} {D : V → Type u} (I : TableInstance D),
    (omitNullary I).scopeGraphSpec = I.scopeGraphSpec ∧
      (omitNullary I).valueGraphSpec = I.valueGraphSpec

def supportedSubdirectIff : Prop :=
  ∀ {V : Type v} {D : V → Type u} (I : TableInstance D),
    (∃ x, I.UsedSpec x) → (∀ x, Nonempty (D x)) →
    (I.SubdirectSolutionsSpec ↔
      ∀ x, I.UsedSpec x → ∀ b : D x, ∃ a ∈ I.solutionsSpec, a x = b)

def retainedSupportIff : Prop :=
  ∀ {V : Type v} {D : V → Type u} {I : TableInstance D} (P : I.ProjectionInstance),
    P.AllUsedSpec ↔ ∀ x, x ∈ P.retained ↔
      ∃ c ∈ P.occurrences, ∃ i : c.scope, i.val.val = x

def subdirectSolutionsNoUsed : Prop :=
  ∀ {V : Type v} {D : V → Type u} (I : TableInstance D),
    (∀ x, Nonempty (D x)) → (∀ x, ¬ I.UsedSpec x) →
    (∀ k : I.Index, (I.table k).rows.Nonempty) → I.SubdirectSolutionsSpec

def nonemptyRowsOfArcConsistent : Prop :=
  ∀ {V : Type v} {D : V → Type u} (I : TableInstance D),
    (∀ x, Nonempty (D x)) → I.ArcConsistentSpec →
    (∀ k : I.Index, (I.table k).scope = ∅ → (I.table k).rows.Nonempty) →
    ∀ k : I.Index, (I.table k).rows.Nonempty

def incidenceIrreducibleImpliesSupported : Prop :=
  ∀ {V : Type v} {D : V → Type u} {I : TableInstance D},
    incidenceIrreducible I → supportedIncidenceIrreducible I

def normalizedIrreducibilityComparison : Prop :=
  ∀ {V : Type v} {D : V → Type u} (I : TableInstance D),
    (∀ x, Nonempty (D x)) → (∀ k : I.Index, (I.table k).rows.Nonempty) →
    (supportedIncidenceIrreducible I ↔ I.IrreducibleSpec)

def expandedCoverPreserves : Prop :=
  ∀ {V : Type v} {D : V → Type u} {W : Type w}
    (I : AmbientTableInstance D) (parent : W → V)
    (J : AmbientTableInstance (fun x => D (parent x))),
    ExpandedCoverSpec.expandedCover I.toTableInstance parent J.toTableInstance →
    I.toTableInstance.CycleConsistentSpec → supportedIncidenceIrreducible I.toTableInstance →
    (∀ k : I.toTableInstance.Index, (I.toTableInstance.table k).rows.Nonempty) →
    J.toTableInstance.CycleConsistentSpec ∧ supportedIncidenceIrreducible J.toTableInstance

def labelledExpandedCoverIsAlgebraExpandedCover : Prop :=
  ∀ {V : Type v} {D : V → Type u} {W : Type w} {S : UniversalAlgebra.Signature.{s}}
    {I : TableInstance D} {parent : W → V} {J : TableInstance (fun x => D (parent x))}
    {oldLabel : W → Option V} {A : ∀ x, Algebra S (D x)}
    {B : ∀ x, Algebra S (D (parent x))},
    labelledExpandedCover I parent J oldLabel A B →
    ExpandedCoverSpec.algebraExpandedCover I parent J A B

def labelledExpandedCoverPreserves : Prop :=
  ∀ {V : Type v} {D : V → Type u} {W : Type w} {S : UniversalAlgebra.Signature.{s}}
    (I : AmbientTableInstance D) (parent : W → V)
    (J : AmbientTableInstance (fun x => D (parent x))) (oldLabel : W → Option V)
    (A : ∀ x, Algebra S (D x)) (B : ∀ x, Algebra S (D (parent x))),
    labelledExpandedCover I.toTableInstance parent J.toTableInstance oldLabel A B →
    I.toTableInstance.CycleConsistentSpec → supportedIncidenceIrreducible I.toTableInstance →
    (∀ k : I.toTableInstance.Index, (I.toTableInstance.table k).rows.Nonempty) →
    J.toTableInstance.CycleConsistentSpec ∧ supportedIncidenceIrreducible J.toTableInstance

def treeCoverPreserves : Prop :=
  ∀ {V : Type v} {D : V → Type u} {W : Type w}
    (I : AmbientTableInstance D) (parent : W → V)
    (J : AmbientTableInstance (fun x => D (parent x))),
    ExpandedCoverSpec.treeCover I.toTableInstance parent J.toTableInstance →
    I.toTableInstance.CycleConsistentSpec → supportedIncidenceIrreducible I.toTableInstance →
    (∀ k : I.toTableInstance.Index, (I.table k).rows.Nonempty) →
    J.toTableInstance.CycleConsistentSpec ∧ supportedIncidenceIrreducible J.toTableInstance

def weakeningPreserves : Prop :=
  ∀ {V : Type v} {D : V → Type u} (I J : AmbientTableInstance D),
    (∀ k : J.toTableInstance.Index, ∃ l : I.toTableInstance.Index,
      ∃ h : (J.toTableInstance.table k).scope ⊆ (I.toTableInstance.table l).scope,
        ∀ r ∈ (I.toTableInstance.table l).rows,
          Table.restrictTupleSpec h r ∈ (J.toTableInstance.table k).rows) →
    I.toTableInstance.CycleConsistentSpec → supportedIncidenceIrreducible I.toTableInstance →
    (∀ k : I.toTableInstance.Index, (I.toTableInstance.table k).rows.Nonempty) →
    J.toTableInstance.CycleConsistentSpec ∧ supportedIncidenceIrreducible J.toTableInstance

def rectangularAtOfRectangular : Prop :=
  ∀ {V : Type v} {D : V → Type u} {T : Table D},
    rectangular T → ∀ i : T.scope, T.RectangularAtSpec i

def rowCongruenceIff : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
    (T : Table D) (A : ∀ x, Algebra S (D x)) (i : T.scope),
    T.CompatibleSpec A → T.SubdirectSpec → T.RectangularAtSpec i →
    ∃ θ, ∀ σ : Congruence (A i.val), isRowCongruence T A i σ ↔ σ = θ

set_option linter.checkUnivs false

private def typeOf {α : Sort*} (_ : α) := α

def scopeIncidenceType := typeOf (@scopeIncidence.{u, v})
def incidenceConnectedType := typeOf (@incidenceConnected.{u, v})
def incidenceIrreducibleType := typeOf (@incidenceIrreducible.{u, v})
def supportedIncidenceIrreducibleType := typeOf (@supportedIncidenceIrreducible.{u, v})
def strongCapsType := typeOf (@strongCaps.{s, u, v})
def fixesOldLabelsType := typeOf (@fixesOldLabels.{v, w})
def labelledExpandedCoverType := typeOf (@labelledExpandedCover.{s, u, v, w})
def crucialTableType := typeOf (@crucialTable.{s, u, v})
def crucialType := typeOf (@crucial.{s, u, v})
def rectangularAcrossType := typeOf (@rectangularAcross.{u, v})
def rectangularType := typeOf (@rectangular.{u, v})
def isRowCongruenceType := typeOf (@isRowCongruence.{s, u, v})
def reflexiveBridgeAtType := typeOf (@reflexiveBridgeAt.{s, u, v})
def bridgeGraphType := typeOf (@bridgeGraph.{s, u, v})
def bridgeConnectedType := typeOf (@bridgeConnected.{s, u, v})
def tableLinearTypeType := typeOf (@tableLinearType.{s, u, v})
def linearTypeType := typeOf (@linearType.{s, u, v})
def omitNullaryType := typeOf (@omitNullary.{u, v})

def scopeIncidenceValue : scopeIncidenceType.{u, v} := @scopeIncidence.{u, v}
def incidenceConnectedValue : incidenceConnectedType.{u, v} := @incidenceConnected.{u, v}
def incidenceIrreducibleValue : incidenceIrreducibleType.{u, v} := @incidenceIrreducible.{u, v}
def supportedIncidenceIrreducibleValue : supportedIncidenceIrreducibleType.{u, v} :=
  @supportedIncidenceIrreducible.{u, v}
def strongCapsValue : strongCapsType.{s, u, v} := @strongCaps.{s, u, v}
def fixesOldLabelsValue : fixesOldLabelsType.{v, w} := @fixesOldLabels.{v, w}
def labelledExpandedCoverValue : labelledExpandedCoverType.{s, u, v, w} := @labelledExpandedCover.{s, u, v, w}
def crucialTableValue : crucialTableType.{s, u, v} := @crucialTable.{s, u, v}
def crucialValue : crucialType.{s, u, v} := @crucial.{s, u, v}
def rectangularAcrossValue : rectangularAcrossType.{u, v} := @rectangularAcross.{u, v}
def rectangularValue : rectangularType.{u, v} := @rectangular.{u, v}
def isRowCongruenceValue : isRowCongruenceType.{s, u, v} := @isRowCongruence.{s, u, v}
def reflexiveBridgeAtValue : reflexiveBridgeAtType.{s, u, v} := @reflexiveBridgeAt.{s, u, v}
def bridgeGraphValue : bridgeGraphType.{s, u, v} := @bridgeGraph.{s, u, v}
def bridgeConnectedValue : bridgeConnectedType.{s, u, v} := @bridgeConnected.{s, u, v}
def tableLinearTypeValue : tableLinearTypeType.{s, u, v} := @tableLinearType.{s, u, v}
def linearTypeValue : linearTypeType.{s, u, v} := @linearType.{s, u, v}
def omitNullaryValue : omitNullaryType.{u, v} := @omitNullary.{u, v}

end CrucialInstanceSpec
end TopicsUA.CSP
