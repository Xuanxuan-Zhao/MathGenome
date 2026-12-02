import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.MinimalObstructions

/-! The finite obstruction procedure for chains of strong caps, and its bridge output. -/

namespace TopicsUA.CSP.FailingStrongCapsSpec

open UniversalAlgebra
open Strong.StepsSpec
open OperationIdentitiesSpec (signature)

universe u v w s

variable {ι : Type v} {A : ι → Type u}

/-- Every coordinate projection of the relation is onto its ambient carrier. -/
def Subdirect (R : Set (∀ i, A i)) : Prop :=
  ∀ i a, ∃ r ∈ R, r i = a

/-- Projection to a family of coordinates. Repetition of a coordinate imposes equality. -/
def reindexRelation {κ : Type w} (R : Set (∀ i, A i)) (parent : κ → ι) :
    Set (∀ k, A (parent k)) :=
  (fun r k => r (parent k)) '' R

def binaryProjection (R : Set (∀ i, A i)) (i j : ι) : Set (A i × A j) :=
  (fun r => (r i, r j)) '' R

def Meets (R : Set (∀ i, A i)) (C : ∀ i, Set (A i)) : Prop :=
  ∃ r ∈ R, ∀ i, r i ∈ C i

def Restores (R : Set (∀ i, A i)) (C : ∀ i, Set (A i))
    (i : ι) (B : Set (A i)) : Prop :=
  ∃ r ∈ R, r i ∈ B ∧ ∀ j, j ≠ i → r j ∈ C j

def duplicateParent (i : ι) (j : Option ι) : ι := j.getD i

def reindexRelationProperties : Prop :=
  ∀ {ι : Type v} {κ : Type w} {A : ι → Type u} {S : Signature.{s}}
    {M : ∀ i, Algebra S (A i)} {R : Set (∀ i, A i)} (parent : κ → ι),
    IsSubuniverse (Algebra.pi M) R → Subdirect R →
      IsSubuniverse (Algebra.pi (fun k => M (parent k))) (reindexRelation R parent) ∧
        Subdirect (reindexRelation R parent)

def duplicateCoordinateCaps : Prop :=
  ∀ {ι : Type v} {A : ι → Type u} (R : Set (∀ i, A i)) (i : ι)
    (C : ∀ j, Set (A j)) (D : Set (A i)),
    Meets (reindexRelation R (duplicateParent i))
      (fun j => match j with | none => D | some j => C j) ↔
      ∃ r ∈ R, (∀ j, r j ∈ C j) ∧ r i ∈ D

section Stages

variable {n : ℕ} [∀ i, Finite (A i)]
  {M : ∀ i, Algebra (signature n) (A i)} {U : ∀ i, Set (A i)}
  (chain : ∀ i, Chain (M i) () (U i) Set.univ)

/-- Indices grow as caps get smaller. -/
abbrev Stages := ∀ i, Fin ((chain i).length + 1)

def caps (k : Stages chain) (i : ι) : Set (A i) := (chain i).domain (k i)

def Active (k : Stages chain) := {i : ι // k i ≠ 0}

/-- The previous stage, returning stage zero itself at the ambient cap. -/
def upperStage (k : Stages chain) (i : ι) : Fin ((chain i).length + 1) :=
  ⟨(k i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le ..) (k i).isLt⟩

def upperCap (k : Stages chain) (i : ι) : Set (A i) :=
  (chain i).domain (upperStage chain k i)

def activeStepIndex (k : Stages chain) (i : Active chain k) : Fin (chain i.val).length :=
  ⟨(k i.val).val - 1, by
    have hp : (k i.val).val ≠ 0 := fun h => i.property (Fin.ext h)
    have hk := (k i.val).isLt
    omega⟩

def activeLabel (k : Stages chain) (i : Active chain k) : StepType (M i.val) :=
  (chain i.val).label (activeStepIndex chain k i)

/-- The starting vector for constrained maximization. -/
noncomputable def initialStages (fixed : Set ι) (p : Stages chain) : Stages chain := by
  classical
  exact fun i => if i ∈ fixed then p i else Fin.last (chain i).length

end Stages

/-- A dividing label records the same congruence after resolving its type. -/
def Resolves {n : ℕ} {A : Type u} {M : Algebra (signature n) A} :
    StepType M → StepType M → Prop
  | .D σ, t => t = .L σ ∨ t = .PC σ
  | s, t => t = s

/-- On the chain-stage product, a coordinatewise maximal failing cap vector
is a minimal stage vector among those agreeing with the prescribed coordinates. -/
def maximalFailingStages : Prop :=
  ∀ {ι : Type v} [Finite ι] {n : ℕ} {A : ι → Type u} [∀ i, Finite (A i)]
    {M : ∀ i, Algebra (signature n) (A i)} {U : ∀ i, Set (A i)}
    (R : Set (∀ i, A i)) (chain : ∀ i, Chain (M i) () (U i) Set.univ)
    (fixed : Set ι) (p : Stages chain),
    (∀ i ∈ fixed, p i ≠ 0) →
    ¬ Meets R (caps chain (initialStages chain fixed p)) →
    (∀ i ∈ fixed, Restores R (caps chain (initialStages chain fixed p)) i
      (upperCap chain p i)) →
    ∃ k : Stages chain, (∀ i ∈ fixed, k i = p i) ∧
      ¬ Meets R (caps chain k) ∧
      (∀ l : Stages chain, (∀ i ∈ fixed, l i = p i) → l ≤ k →
        ¬ Meets R (caps chain l) → l = k) ∧
      ∀ i : Active chain k, Restores R (caps chain k) i.val (upperCap chain k i.val)

/-- Lift the graph of a quotient isomorphism to the two original carriers. -/
def liftedGraph {S : Signature.{s}} {A : Type u} {B : Type w}
    {M : Algebra S A} {N : Algebra S B}
    (σ : Congruence M) (τ : Congruence N)
    (e : AlgIso σ.quotientAlgebra τ.quotientAlgebra) : Set (A × B) :=
  {p | e (σ.quotientMap p.1) = τ.quotientMap p.2}

def liftedGraphBridge {S : Signature.{s}} {A : Type u} {B : Type w}
    {M : Algebra S A} {N : Algebra S B}
    (σ : Congruence M) (τ : Congruence N)
    (e : AlgIso σ.quotientAlgebra τ.quotientAlgebra) : Set ((A × A) × (B × B)) :=
  {p | (p.1.1, p.2.1) ∈ liftedGraph σ τ e ∧ (p.1.2, p.2.2) ∈ liftedGraph σ τ e}

def liftedGraphIsBridge : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type w}
    {M : Algebra S A} {N : Algebra S B} (σ : Congruence M) (τ : Congruence N)
    (e : AlgIso σ.quotientAlgebra τ.quotientAlgebra),
    Bridges.Spec.ProperCongruence σ → Bridges.Spec.ProperCongruence τ →
    Bridges.Spec.IsBridge σ τ (liftedGraphBridge σ τ e) ∧
      Bridges.Spec.diagonal (liftedGraphBridge σ τ e) = liftedGraph σ τ e

/-- SA07 on the active coordinates. The unrestricted binary projections
in the conclusion are those of the original relation. -/
def activeStrongObstruction : Prop :=
  ∀ {ι : Type v} [Finite ι] {n : ℕ} {A : ι → Type u} [∀ i, Finite (A i)]
    {M : ∀ i, Algebra (signature n) (A i)} {U : ∀ i, Set (A i)}
    (R : Set (∀ i, A i)) (chain : ∀ i, Chain (M i) () (U i) Set.univ) (k : Stages chain),
    IsSubuniverse (Algebra.pi M) R → Subdirect R →
    ¬ Meets R (caps chain k) →
    (∀ i : Active chain k, Restores R (caps chain k) i.val (upperCap chain k i.val)) →
    let J := Active chain k
    let R' := reindexRelation R (Subtype.val : J → ι)
    let C := fun i : J => caps chain k i.val
    IsSubuniverse (Algebra.pi (fun i : J => M i.val)) R' ∧ Subdirect R' ∧
    (¬ Meets R' C) ∧ (∀ i : J, Restores R' C i (upperCap chain k i.val)) ∧
    (∃ T : ∀ i : J, StepType (M i.val),
      (∀ i, Resolves (activeLabel chain k i) (T i)) ∧
      (∀ i, isStrong (M i.val) () (upperCap chain k i.val) ∧
        isStep () (T i) (caps chain k i.val) (upperCap chain k i.val)) ∧
      ((∀ i, T i = .BA) ∨
        (∃ σ : ∀ i : J, Congruence (M i.val), (∀ i, T i = .L (σ i)) ∧
          ∀ i j, ∃ Q : Set ((A i.val × A i.val) × (A j.val × A j.val)),
            Bridges.Spec.IsBridge (σ i) (σ j) Q ∧
              binaryProjection R i.val j.val ⊆ Bridges.Spec.diagonal Q) ∨
        (Nat.card J = 2 ∧ ∀ i, T i = .C) ∨
        (Nat.card J = 2 ∧ ∃ σ : ∀ i : J, Congruence (M i.val),
          (∀ i, T i = .PC (σ i)) ∧
          ∀ i j, ∃ e : AlgIso (σ i).quotientAlgebra (σ j).quotientAlgebra,
            (∀ a b, e a = b ↔ ∃ r ∈ R,
              (σ i).quotientMap (r i.val) = a ∧ (σ j).quotientMap (r j.val) = b) ∧
            Bridges.Spec.IsBridge (σ i) (σ j) (liftedGraphBridge (σ i) (σ j) e) ∧
            binaryProjection R i.val j.val ⊆
              Bridges.Spec.diagonal (liftedGraphBridge (σ i) (σ j) e))))

end TopicsUA.CSP.FailingStrongCapsSpec
