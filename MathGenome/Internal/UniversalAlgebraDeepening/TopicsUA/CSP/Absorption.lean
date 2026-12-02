import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Logic.Equiv.Fin.Basic
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Preservation
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.QuotientAlgebra
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.BinaryProducts
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subuniverses
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.TaylorIdentity

/-! Absorption and compatible relations in a common signature. Identities on powers
are inherited by `Algebra.satisfiesIdentity_pi`. -/

namespace TopicsUA.CSP

open UniversalAlgebra TopicsUA.Tame

universe s u v x

variable {S : Signature.{s}} {A : Type u} {B : Type v} {X : Type x} {m n : Nat}

/-- Every basic operation has positive arity and is idempotent. -/
def IsIdempotentAlgebra (M : Algebra S A) : Prop :=
  ∀ σ : S.Symbol, IsIdempotentOperation (M.op σ)

theorem IsIdempotentAlgebra.eval_diagonal {M : Algebra S A} (hM : IsIdempotentAlgebra M)
    (t : Term S X) (a : A) : t.eval M (fun _ => a) = a := by
  induction t with
  | var i => rfl
  | app σ children ih =>
    rw [Term.eval_app, show (fun i => (children i).eval M (fun _ => a)) = fun _ => a
      from funext ih]
    exact (hM σ).2 a

theorem IsIdempotentAlgebra.isIdempotentTerm {M : Algebra S A} (hM : IsIdempotentAlgebra M)
    (t : Term S (Fin n)) (hn : 0 < n) : IsIdempotentTerm M t :=
  (isIdempotentTerm_iff_eval M t).2 ⟨hn, hM.eval_diagonal t⟩

theorem satisfiesIdentity_subuniverse {M : Algebra S A} {U : Set A} (hU : IsSubuniverse M U)
    {p q : Term S X} (h : M.SatisfiesIdentity p q) : hU.algebra.SatisfiesIdentity p q :=
  Algebra.satisfiesIdentity_of_embedding ⟨hU.inclusion, Subtype.val_injective⟩ h

theorem satisfiesIdentity_quotient {M : Algebra S A} (θ : Congruence M)
    {p q : Term S X} (h : M.SatisfiesIdentity p q) : θ.quotientAlgebra.SatisfiesIdentity p q :=
  Algebra.satisfiesIdentity_of_surjective θ.quotientMap θ.quotientMap_surjective h

/-- A single term and a single Taylor system valid in both algebras. -/
def HasCommonTaylorTerm (M : Algebra S A) (N : Algebra S B) : Prop :=
  ∃ (n : Nat) (t : Term S (Fin n)),
    IsIdempotentTerm M t ∧ IsIdempotentTerm N t ∧
      ∀ i : Fin n, ∃ left right : Fin n → Bool, left i ≠ right i ∧
        M.SatisfiesIdentity (t.rename left) (t.rename right) ∧
          N.SatisfiesIdentity (t.rename left) (t.rename right)

/-- The term sends a tuple into `U` if only the designated coordinate can lie outside `U`. -/
def AbsorbsWith (M : Algebra S A) (U : Set A) (t : Term S (Fin n)) : Prop :=
  0 < n ∧ ∀ (i : Fin n) (a : Fin n → A), (∀ j ≠ i, a j ∈ U) → t.eval M a ∈ U

/-- A nonempty subalgebra absorbs its ambient algebra if it admits an absorbing term. -/
def Absorbs (M : Algebra S A) (U : Set A) : Prop :=
  IsSubuniverse M U ∧ U.Nonempty ∧ ∃ (n : Nat) (t : Term S (Fin n)), AbsorbsWith M U t

/-- Inclusion minimality among absorbers of the same ambient algebra. -/
def IsMinimalAbsorber (M : Algebra S A) (U : Set A) : Prop :=
  Absorbs M U ∧ ∀ V ⊆ U, Absorbs M V → U ⊆ V

theorem absorbs_univ [Nonempty A] (M : Algebra S A) : Absorbs M Set.univ :=
  ⟨fun _ _ _ => Set.mem_univ _, Set.univ_nonempty, 1, .var 0,
    Nat.zero_lt_one, fun _ _ _ => Set.mem_univ _⟩

/-- Apply the inner operation to each consecutive block and the outer operation to the results. -/
def blockCompose (f : (Fin m → A) → A) (g : (Fin n → A) → A)
    (a : Fin (m * n) → A) : A :=
  f (fun i => g (fun j => a (finProdFinEquiv (i, j))))

/-- The same block composition as a term, by substituting fresh blocks of variables. -/
def blockComposeTerm (p : Term S (Fin m)) (q : Term S (Fin n)) : Term S (Fin (m * n)) :=
  p.subst (fun i => q.rename (fun j => finProdFinEquiv (i, j)))

theorem eval_blockComposeTerm (M : Algebra S A) (p : Term S (Fin m)) (q : Term S (Fin n))
    (a : Fin (m * n) → A) :
    (blockComposeTerm p q).eval M a =
      blockCompose (fun x => p.eval M x) (fun y => q.eval M y) a := by
  rw [blockComposeTerm, blockCompose, Term.eval_subst]
  apply congrArg (fun inputs => p.eval M inputs)
  funext i
  exact Term.eval_rename M (fun j => finProdFinEquiv (i, j)) a q

/-- An operation is a minor of another if it is obtained by reindexing the other's inputs. -/
def IsMinor (f : (Fin m → A) → A) (g : (Fin n → A) → A) : Prop :=
  ∃ σ : Fin n → Fin m, ∀ a, f a = g (a ∘ σ)

theorem isMinor_blockCompose_left (f : (Fin m → A) → A) {g : (Fin n → A) → A}
    (hg : IsIdempotentOperation g) : IsMinor f (blockCompose f g) := by
  refine ⟨fun k => (finProdFinEquiv.symm k).1, fun a => ?_⟩
  simp only [blockCompose, Function.comp_apply, Equiv.symm_apply_apply, hg.2]

theorem isMinor_blockCompose_right {f : (Fin m → A) → A} (g : (Fin n → A) → A)
    (hf : IsIdempotentOperation f) : IsMinor g (blockCompose f g) := by
  refine ⟨fun k => (finProdFinEquiv.symm k).2, fun a => ?_⟩
  simp only [blockCompose, Function.comp_apply, Equiv.symm_apply_apply, hf.2]

/-- Compatibility is closure in the algebra with coordinatewise operations. -/
def IsCompatibleRelation (M : Algebra S A) (N : Algebra S B) (R : Set (A × B)) : Prop :=
  IsSubuniverse (M.prod N) R

/-- Relational image from the left carrier to the right carrier. -/
def rightNeighbors (R : Set (A × B)) (U : Set A) : Set B :=
  {b | ∃ a ∈ U, (a, b) ∈ R}

/-- Relational image along the converse relation. -/
def leftNeighbors (R : Set (A × B)) (V : Set B) : Set A :=
  {a | ∃ b ∈ V, (a, b) ∈ R}

/-- Both projections from the relation onto the factors are surjective. -/
def IsSubdirect (R : Set (A × B)) : Prop :=
  Function.Surjective (fun z : R => z.val.1) ∧ Function.Surjective (fun z : R => z.val.2)

theorem isSubdirect_iff (R : Set (A × B)) : IsSubdirect R ↔
    (∀ a : A, ∃ b : B, (a, b) ∈ R) ∧ (∀ b : B, ∃ a : A, (a, b) ∈ R) := by
  constructor
  · rintro ⟨hleft, hright⟩
    constructor
    · intro a
      obtain ⟨⟨⟨_, b⟩, hab⟩, rfl⟩ := hleft a
      exact ⟨b, hab⟩
    · intro b
      obtain ⟨⟨⟨a, _⟩, hab⟩, rfl⟩ := hright b
      exact ⟨a, hab⟩
  · rintro ⟨hleft, hright⟩
    exact ⟨fun a => (hleft a).elim fun b hab => ⟨⟨(a, b), hab⟩, rfl⟩,
      fun b => (hright b).elim fun a hab => ⟨⟨(a, b), hab⟩, rfl⟩⟩

/-- Keep the two sides disjoint even when the factor carriers are equal. -/
def bipartiteGraph (R : Set (A × B)) : SimpleGraph (A ⊕ B) where
  Adj
    | .inl a, .inr b => (a, b) ∈ R
    | .inr b, .inl a => (a, b) ∈ R
    | _, _ => False
  symm := ⟨by
    intro a b
    cases a <;> cases b <;> exact id⟩
  loopless := ⟨by
    intro a
    cases a <;> exact id⟩

/-- Linkedness is connectedness of the relation's bipartite graph. -/
def IsLinked (R : Set (A × B)) : Prop :=
  (bipartiteGraph R).Connected

end TopicsUA.CSP
