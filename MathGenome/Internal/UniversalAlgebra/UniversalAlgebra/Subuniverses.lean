import Mathlib.Data.Set.Lattice.Bounded
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subuniverses
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.TermSyntax

universe s u x j

namespace UniversalAlgebra

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A} {U : Set A}

/-- Closure under every basic operation on tuples from the subset. -/
def IsSubuniverse (M : Algebra S A) (U : Set A) : Prop :=
  ∀ (σ : S.Symbol) (a : Fin (S.arity σ) → A), (∀ i, a i ∈ U) → M.op σ a ∈ U

/-- Bundle a subset together with its closure proof. -/
def Subuniverse.ofSet (U : Set A) (h : IsSubuniverse M U) : Subuniverse M :=
  ⟨U, h⟩

/-- A nonempty subuniverse determines a subalgebra. -/
def Subalgebra.ofSubuniverse (U : Subuniverse M) (h : U.val.Nonempty) : Subalgebra M :=
  ⟨U, h⟩

namespace IsSubuniverse

/-- Restrict the operations of the ambient algebra to the given subset. -/
def algebra (h : IsSubuniverse M U) : Algebra S U where
  op σ a := ⟨M.op σ (fun i => (a i).val), h σ _ (fun i => (a i).property)⟩

/-- The inclusion of the restricted algebra into its ambient algebra. -/
def inclusion (h : IsSubuniverse M U) : Hom h.algebra M where
  toFun := Subtype.val
  map_op' _ _ := rfl

theorem sInter (F : Set (Set A)) (h : ∀ U ∈ F, IsSubuniverse M U) :
    IsSubuniverse M (⋂₀ F) := by
  intro σ a ha
  exact Set.mem_sInter.mpr fun U hU => h U hU σ a fun i =>
    Set.mem_sInter.mp (ha i) U hU

theorem iInter {ι : Sort j} (U : ι → Set A) (h : ∀ i, IsSubuniverse M (U i)) :
    IsSubuniverse M (⋂ i, U i) := by
  intro σ a ha
  exact Set.mem_iInter.mpr fun i => h i σ a fun k => Set.mem_iInter.mp (ha k) i

theorem sInter_empty : ⋂₀ (∅ : Set (Set A)) = Set.univ :=
  Set.sInter_empty

/-- Evaluation stays in the subset when the occurring variables take values there. -/
theorem eval_mem_of_support {X : Type x} (h : IsSubuniverse M U) (t : Term S X)
    (v : X → A) (hv : ∀ i ∈ t.support, v i ∈ U) : Term.eval M v t ∈ U := by
  induction t with
  | var i => exact hv i (by simp)
  | app σ children ih =>
    rw [Term.eval_app]
    exact h σ _ fun i => ih i fun k hk => hv k (by
      rw [Term.support_app]
      exact Set.mem_iUnion.mpr ⟨i, hk⟩)

/-- Term evaluation stays in the subset whenever the assignment takes its values there. -/
theorem eval_mem {X : Type x} (h : IsSubuniverse M U) (t : Term S X)
    (v : X → A) (hv : ∀ i, v i ∈ U) : Term.eval M v t ∈ U :=
  h.eval_mem_of_support t v (fun i _ => hv i)

theorem eval_closed_mem {X : Type x} (h : IsSubuniverse M U) (t : Term S X)
    (ht : t.IsClosed) (v : X → A) : Term.eval M v t ∈ U := by
  apply h.eval_mem_of_support
  intro i hi
  exact (Set.notMem_empty i (ht ▸ hi)).elim

/-- The finite-context criterion includes the empty context for closed terms. -/
theorem iff_finite_term_closed :
    IsSubuniverse M U ↔
      ∀ (n : Nat) (t : Term S (Fin n)) (v : Fin n → A),
        (∀ i, v i ∈ U) → Term.eval M v t ∈ U := by
  constructor
  · intro h _ t v hv
    exact h.eval_mem t v hv
  · intro h σ a ha
    simpa only [Term.eval_app, Term.eval_var] using
      h (S.arity σ) (.app σ (fun i => .var i)) a ha

theorem nullary_mem (h : IsSubuniverse M U) (σ : S.Symbol) (hσ : S.arity σ = 0) :
    M.op σ (fun i => Fin.elim0 (Fin.cast hσ i)) ∈ U :=
  h σ _ (fun i => Fin.elim0 (Fin.cast hσ i))

theorem nonempty_of_nullary (h : IsSubuniverse M U) (hσ : ∃ σ, S.arity σ = 0) :
    U.Nonempty := by
  obtain ⟨σ, hσ⟩ := hσ
  exact ⟨_, h.nullary_mem σ hσ⟩

theorem empty_iff_no_nullaries (M : Algebra S A) :
    IsSubuniverse M ∅ ↔ ∀ σ : S.Symbol, S.arity σ ≠ 0 := by
  constructor
  · intro h σ hσ
    exact Set.notMem_empty _ (h.nullary_mem σ hσ)
  · intro h σ a ha
    cases hσ : S.arity σ with
    | zero => exact (h σ hσ).elim
    | succ n => exact (Set.notMem_empty _ (ha (Fin.cast hσ.symm 0))).elim

end IsSubuniverse

/-- The algebra on the subtype of a subalgebra, with its nonempty carrier. -/
def Subalgebra.toNonemptyAlg (U : Subalgebra M) : NonemptyAlg.{s, u} S :=
  ⟨⟨U.val.val, IsSubuniverse.algebra U.val.property⟩, by
    obtain ⟨a, ha⟩ := U.property
    exact ⟨⟨a, ha⟩⟩⟩

end UniversalAlgebra
