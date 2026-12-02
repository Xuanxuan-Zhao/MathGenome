import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CrucialInstanceDefinitions
import Mathlib.Data.List.Dedup

namespace TopicsUA.CSP.CrucialWeakeningSpec

open UniversalAlgebra

universe s u v w z

variable {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}

/-- The second table is a consequence of the first on a subscope. -/
def weakens (T Q : Table D) : Prop :=
  ∃ h : Q.scope ⊆ T.scope, ∀ r ∈ T.rows, Table.restrictTupleSpec h r ∈ Q.rows

/-- Strictness is tested on the original scope, using the cylinder of the new table. -/
def strictlyWeakens (T Q : Table D) : Prop :=
  ∃ h : Q.scope ⊆ T.scope, T.rows ⊂ (Q.cylinderSpec T.scope h).rows

/-- Copies impose the very same relation after a bijective renaming of the scope. -/
def exactCopy {W : Type w} (parent : W → V) (T : Table D)
    (Q : Table (fun x => D (parent x))) : Prop :=
  ∃ h : ∀ i : Q.scope, parent i.val ∈ T.scope,
    Function.Bijective (fun i : Q.scope => (⟨parent i.val, h i⟩ : T.scope)) ∧
    ∀ r, r ∈ T.rows ↔ ExpandedCoverSpec.copyRow parent h r ∈ Q.rows

def descendant (I J : TableInstance D) : Prop :=
  ∀ Q ∈ J.constraints, ∃ T ∈ I.constraints, weakens T Q

def normalized (I : TableInstance D) : Prop :=
  I.constraints.Nodup ∧ ∀ T ∈ I.constraints, ∀ i : T.scope, ¬ T.DummySpec i

noncomputable def deduplicate (I : TableInstance D) : TableInstance D :=
  ⟨@List.dedup _ (Classical.decEq _) I.constraints⟩

noncomputable def normalizeInstance (I : TableInstance D) : TableInstance D :=
  deduplicate ⟨I.constraints.map Table.normalizeSpec⟩

/-- The validity condition on assignments can express a single cap vector or a family of
cap vectors, with a separate compatibility requirement on the tables. -/
def solvableWith (I : TableInstance D) (P : Set (∀ x, D x)) : Prop :=
  ∃ a ∈ P, a ∈ I.solutionsSpec

/-- Replace an eligible occurrence by all strict compatible weakenings, deleting dummy
coordinates from the new tables and discarding duplicates. Retain only failing steps. -/
def weakeningStep [∀ x, Finite (D x)] (A : ∀ x, Algebra S (D x))
    (eligible : Table D → Prop) (P : Set (∀ x, D x)) (I J : TableInstance D) : Prop :=
  ∃ k : I.Index, eligible (I.table k) ∧
    J = deduplicate (I.replaceByWeakeningsSpec A k) ∧ ¬ solvableWith J P

def weakensTrans : Prop :=
  ∀ {V : Type v} {D : V → Type u} {T Q R : Table D},
    weakens T Q → weakens Q R → weakens T R

def weakeningTablesStrict : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
    [∀ x, Finite (D x)] (A : ∀ x, Algebra S (D x)) {T Q : Table D},
    Q ∈ T.weakeningTablesSpec A → strictlyWeakens T Q

def capSubdirectOfWeakens : Prop :=
  ∀ {V : Type v} {D : V → Type u} {T Q : Table D} (U : ∀ x, Set (D x)),
    weakens T Q → (T.capSpec U).SubdirectSpec → (Q.capSpec U).SubdirectSpec

def capArcConsistentOfDescendant : Prop :=
  ∀ {V : Type v} {D : V → Type u} {I J : TableInstance D} (U : ∀ x, Set (D x)),
    descendant I J → I.ArcConsistentCapSpec U → J.ArcConsistentCapSpec U

def normalizeProperties : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
    (I : TableInstance D) (A : ∀ x, Algebra S (D x)),
    normalized (normalizeInstance I) ∧ (normalizeInstance I).solutionsSpec = I.solutionsSpec ∧
      descendant I (normalizeInstance I) ∧
      (I.CompatibleSpec A → (normalizeInstance I).CompatibleSpec A)

def wellFoundedWeakening : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
    [Finite V] [∀ x, Finite (D x)] (_hne : ∀ x, Nonempty (D x))
    (A : ∀ x, Algebra S (D x)) (eligible : Table D → Prop) (P : Set (∀ x, D x)),
    WellFounded (fun J I => weakeningStep A eligible P I J)

def maximalWeakening : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
    [Finite V] [∀ x, Finite (D x)] (_hne : ∀ x, Nonempty (D x))
    (I : TableInstance D) (A : ∀ x, Algebra S (D x))
    (eligible : Table D → Prop) (P : Set (∀ x, D x)),
    I.CompatibleSpec A → ¬ solvableWith I P →
    ∃ J, Relation.ReflTransGen (weakeningStep A eligible P) (normalizeInstance I) J ∧
      normalized J ∧ J.CompatibleSpec A ∧ descendant I J ∧ ¬ solvableWith J P ∧
      ∀ k : J.Index, eligible (J.table k) → solvableWith (J.replaceByWeakeningsSpec A k) P

def crucialize : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
    [Finite V] [∀ x, Finite (D x)] (I : TableInstance D)
    (A : ∀ x, Algebra S (D x)) (U : ∀ x, Set (D x)),
    (∀ x, (U x).Nonempty) → I.CompatibleSpec A → ¬ (I.capSpec U).SolvableSpec →
    ∃ J, Relation.ReflTransGen (weakeningStep A (fun _ => True) {a | ∀ x, a x ∈ U x})
        (normalizeInstance I) J ∧
      normalized J ∧ J.CompatibleSpec A ∧ descendant I J ∧ CrucialInstanceSpec.crucial J A U

def restoredTableRetained : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
    [∀ x, Finite (D x)]
    {I J : TableInstance D} (A : ∀ x, Algebra S (D x))
    (P : Set (∀ x, D x)) (k : I.Index),
    (∀ i : (I.table k).scope, ¬ (I.table k).DummySpec i) →
    J.CompatibleSpec A → descendant I J →
    solvableWith (I.replaceByWeakeningsSpec A k) P → ¬ solvableWith J P →
    I.table k ∈ J.constraints

def ineligibleTableRetained : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
    [∀ x, Finite (D x)] {I J : TableInstance D} (A : ∀ x, Algebra S (D x))
    (eligible : Table D → Prop) (P : Set (∀ x, D x)) {T : Table D},
    Relation.ReflTransGen (weakeningStep A eligible P) I J →
    T ∈ I.constraints → ¬ eligible T → T ∈ J.constraints

def crucialTableCritical : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
    [∀ x, Finite (D x)] (I : TableInstance D)
    (A : ∀ x, Algebra S (D x)) (U : ∀ x, Set (D x)) (k : I.Index),
    (I.table k).CompatibleSpec A → CrucialInstanceSpec.crucialTable I A U k →
    (I.table k).CriticalSpec A

def descendantIsExpandedCover : Prop :=
  ∀ {V : Type v} {D : V → Type u} {I J : TableInstance D},
    descendant I J → ExpandedCoverSpec.expandedCover I id J

def expandedCoverTrans : Prop :=
  ∀ {V : Type v} {W : Type w} {X : Type z} {D : V → Type u}
    {I : TableInstance D} {p : W → V} {J : TableInstance (fun w => D (p w))}
    {q : X → W} {K : TableInstance (fun x => D (p (q x)))},
    ExpandedCoverSpec.expandedCover I p J → ExpandedCoverSpec.expandedCover J q K →
    ExpandedCoverSpec.expandedCover I (p ∘ q) K

def expandedCoverCapLifting : Prop :=
  ∀ {V : Type v} {W : Type w} {D : V → Type u}
    {I : TableInstance D} {parent : W → V} {J : TableInstance (fun x => D (parent x))}
    (U : ∀ x, Set (D x)),
    ExpandedCoverSpec.expandedCover I parent J →
    (I.capSpec U).SolvableSpec → (J.capSpec (fun x => U (parent x))).SolvableSpec

def restoredTableHasExactCopy : Prop :=
  ∀ {V : Type v} {W : Type w} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
    [∀ x, Finite (D x)] (I : TableInstance D) (A : ∀ x, Algebra S (D x))
    (U : ∀ x, Set (D x)) (k : I.Index) {parent : W → V}
    {J : TableInstance (fun x => D (parent x))},
    (∀ i : (I.table k).scope, ¬ (I.table k).DummySpec i) →
    J.CompatibleSpec (fun x => A (parent x)) → ExpandedCoverSpec.expandedCover I parent J →
    ((I.replaceByWeakeningsSpec A k).capSpec U).SolvableSpec →
    ¬ (J.capSpec (fun x => U (parent x))).SolvableSpec →
    ∃ l : J.Index, exactCopy parent (I.table k) (J.table l)

def restoredNormalizationRetained : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
    [∀ x, Finite (D x)] (_hne : ∀ x, Nonempty (D x))
    {I J : TableInstance D} (A : ∀ x, Algebra S (D x))
    (P : Set (∀ x, D x)) (k : I.Index),
    normalized J → J.CompatibleSpec A → descendant I J →
    solvableWith (I.replaceByWeakeningsSpec A k) P → ¬ solvableWith J P →
    (I.table k).normalizeSpec ∈ J.constraints

def weakeningPathDescendant : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
    [∀ x, Finite (D x)] {I J : TableInstance D} {A : ∀ x, Algebra S (D x)}
    {eligible : Table D → Prop} {P : Set (∀ x, D x)},
    Relation.ReflTransGen (weakeningStep A eligible P) I J → descendant I J

/-- This also applies to failure on every member of a family of caps on the cover,
provided a lift of any admissible parent assignment belongs to that family. -/
def restoredAdmissibleTableHasExactCopy : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
    [∀ x, Finite (D x)] {W : Type w} (I : TableInstance D)
    (A : ∀ x, Algebra S (D x)) (k : I.Index)
    {parent : W → V} {J : TableInstance (fun x => D (parent x))}
    (P : Set (∀ x, D x)) (P' : Set (∀ x, D (parent x))),
    (∀ a ∈ P, (fun x => a (parent x)) ∈ P') →
    (∀ i : (I.table k).scope, ¬ (I.table k).DummySpec i) →
    J.CompatibleSpec (fun x => A (parent x)) → ExpandedCoverSpec.expandedCover I parent J →
    solvableWith (I.replaceByWeakeningsSpec A k) P → ¬ solvableWith J P' →
    ∃ l : J.Index, exactCopy parent (I.table k) (J.table l)

def labelledExpandedCoverOfDescendant : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}} {W : Type w}
    {I : TableInstance D} {parent : W → V} {J K : TableInstance (fun x => D (parent x))}
    {old : W → Option V} {A : ∀ x, Algebra S (D x)} {B : ∀ x, Algebra S (D (parent x))},
    CrucialInstanceSpec.labelledExpandedCover I parent J old A B → descendant J K →
    K.CompatibleSpec B → CrucialInstanceSpec.labelledExpandedCover I parent K old A B

def expandedCoverCap : Prop :=
  ∀ {V : Type v} {D : V → Type u} {W : Type w}
    {I : TableInstance D} {parent : W → V} {J : TableInstance (fun x => D (parent x))}
    (U : ∀ x, Set (D x)),
    ExpandedCoverSpec.expandedCover I parent J →
    ExpandedCoverSpec.expandedCover (I.capSpec U) parent (J.capSpec (fun x => U (parent x)))

def restoredNormalizationRetainedOnPath : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
    [∀ x, Finite (D x)] (_hne : ∀ x, Nonempty (D x))
    {I J : TableInstance D} (A : ∀ x, Algebra S (D x))
    (eligible : Table D → Prop) (U : ∀ x, Set (D x)) (k : I.Index),
    I.CompatibleSpec A → ¬ (I.capSpec U).SolvableSpec →
    ((I.replaceByWeakeningsSpec A k).capSpec U).SolvableSpec →
    Relation.ReflTransGen (weakeningStep A eligible {a | ∀ x, a x ∈ U x})
      (normalizeInstance I) J → (I.table k).normalizeSpec ∈ J.constraints

def descendantOccurrence : Prop :=
  ∀ {V : Type v} {D : V → Type u} {I J : TableInstance D},
    descendant I J → ∀ k : J.Index, ∃ l : I.Index,
      ∃ h : (J.table k).scope ⊆ (I.table l).scope,
        ((I.table l).projectSpec (J.table k).scope h).rows ⊆ (J.table k).rows

def omitNullaryDescendant : Prop :=
  ∀ {V : Type v} {D : V → Type u} (I : TableInstance D),
    (∀ k : I.Index, (I.table k).scope = ∅ → (I.table k).rows.Nonempty) →
    descendant I (CrucialInstanceSpec.omitNullary I) ∧
      (CrucialInstanceSpec.omitNullary I).solutionsSpec = I.solutionsSpec

def expandedCoverDescendantPreserves : Prop :=
  ∀ {V : Type v} {D : V → Type u} {W : Type w}
    (I : AmbientTableInstance D) (parent : W → V)
    {J : TableInstance (fun x => D (parent x))}
    (K : AmbientTableInstance (fun x => D (parent x))),
    ExpandedCoverSpec.expandedCover I.toTableInstance parent J →
    descendant J K.toTableInstance →
    I.toTableInstance.CycleConsistentSpec →
    CrucialInstanceSpec.supportedIncidenceIrreducible I.toTableInstance →
    (∀ k : I.toTableInstance.Index, (I.toTableInstance.table k).rows.Nonempty) →
    K.toTableInstance.CycleConsistentSpec ∧
      CrucialInstanceSpec.supportedIncidenceIrreducible K.toTableInstance ∧
      ∀ k : K.toTableInstance.Index, (K.toTableInstance.table k).rows.Nonempty

set_option linter.checkUnivs false

private def typeOf {α : Sort*} (_ : α) := α

def weakensType := typeOf (@weakens.{u, v})
def strictlyWeakensType := typeOf (@strictlyWeakens.{u, v})
def exactCopyType := typeOf (@exactCopy.{u, v, w})
def descendantType := typeOf (@descendant.{u, v})
def normalizedType := typeOf (@normalized.{u, v})
def deduplicateType := typeOf (@deduplicate.{u, v})
def normalizeInstanceType := typeOf (@normalizeInstance.{u, v})
def solvableWithType := typeOf (@solvableWith.{u, v})
def weakeningStepType := typeOf (@weakeningStep.{s, u, v})

def weakensValue : weakensType.{u, v} := @weakens.{u, v}
def strictlyWeakensValue : strictlyWeakensType.{u, v} := @strictlyWeakens.{u, v}
def exactCopyValue : exactCopyType.{u, v, w} := @exactCopy.{u, v, w}
def descendantValue : descendantType.{u, v} := @descendant.{u, v}
def normalizedValue : normalizedType.{u, v} := @normalized.{u, v}
noncomputable def deduplicateValue : deduplicateType.{u, v} := @deduplicate.{u, v}
noncomputable def normalizeInstanceValue : normalizeInstanceType.{u, v} := @normalizeInstance.{u, v}
def solvableWithValue : solvableWithType.{u, v} := @solvableWith.{u, v}
def weakeningStepValue : weakeningStepType.{s, u, v} := @weakeningStep.{s, u, v}

end TopicsUA.CSP.CrucialWeakeningSpec
