import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.CompleteLattice
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.CongruenceCorrespondence
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.EvaluationNaturality
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.Operators
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

universe s u v w

namespace UniversalAlgebra

variable {S : Signature.{s}} {A : Type u}

/-- Two congruences permute when their composites in the two orders are equal. -/
def Congruence.Permutes {M : Algebra S A} (α β : Congruence M) : Prop :=
  Relation.Comp α β = Relation.Comp β α

/-- Every pair of congruences of the algebra permutes. -/
def Algebra.CongruencePermutable (M : Algebra S A) : Prop :=
  ∀ α β : Congruence M, α.Permutes β

/-- Meet distributes over join in the congruence lattice of the algebra. -/
def Algebra.CongruenceDistributive (M : Algebra S A) : Prop :=
  ∀ α β γ : Congruence M, α ⊓ (β ⊔ γ) = (α ⊓ β) ⊔ (α ⊓ γ)

/-- The modular law holds in the congruence lattice of the algebra. -/
def Algebra.CongruenceModular (M : Algebra S A) : Prop :=
  ∀ α β γ : Congruence M, γ ≤ α → α ⊓ (β ⊔ γ) = (α ⊓ β) ⊔ γ

/-- The ternary term satisfies the two Mal'cev identities in the algebra. -/
def Term.IsMalcev (p : Term S (Fin 3)) (M : Algebra S A) : Prop :=
  (∀ x y, p.eval M ![x, x, y] = y) ∧
  (∀ x y, p.eval M ![x, y, y] = x)

/-- The ternary term returns the repeated input whenever two inputs agree. -/
def Term.IsMajority (t : Term S (Fin 3)) (M : Algebra S A) : Prop :=
  (∀ x y, t.eval M ![x, x, y] = x) ∧
  (∀ x y, t.eval M ![x, y, x] = x) ∧
  (∀ x y, t.eval M ![y, x, x] = x)

/-- The ternary term satisfies the three Pixley identities in the algebra. -/
def Term.IsPixley (q : Term S (Fin 3)) (M : Algebra S A) : Prop :=
  (∀ x y, q.eval M ![x, y, x] = x) ∧
  (∀ x y, q.eval M ![x, y, y] = x) ∧
  (∀ x y, q.eval M ![y, y, x] = x)

/-- The sequence starts with the first projection, ends with the third projection,
and satisfies the Jónsson identities in the algebra. -/
def IsJonssonSequence (M : Algebra S A) {n : ℕ}
    (t : Fin (n + 1) → Term S (Fin 3)) : Prop :=
  (∀ x y z, (t 0).eval M ![x, y, z] = x) ∧
  (∀ x y z, (t (Fin.last n)).eval M ![x, y, z] = z) ∧
  (∀ i x y, (t i).eval M ![x, y, x] = x) ∧
  (∀ (i : Fin n), Even i.val → ∀ x y,
    (t i.castSucc).eval M ![x, x, y] = (t i.succ).eval M ![x, x, y]) ∧
  (∀ (i : Fin n), Odd i.val → ∀ x y,
    (t i.castSucc).eval M ![x, y, y] = (t i.succ).eval M ![x, y, y])

/-- The sequence starts with the first projection, ends with the fourth projection,
and satisfies the Day identities in the algebra. -/
def IsDaySequence (M : Algebra S A) {n : ℕ}
    (m : Fin (n + 1) → Term S (Fin 4)) : Prop :=
  (∀ x y z w, (m 0).eval M ![x, y, z, w] = x) ∧
  (∀ x y z w, (m (Fin.last n)).eval M ![x, y, z, w] = w) ∧
  (∀ i x y, (m i).eval M ![x, y, y, x] = x) ∧
  (∀ (i : Fin n), Even i.val → ∀ x y,
    (m i.castSucc).eval M ![x, x, y, y] = (m i.succ).eval M ![x, x, y, y]) ∧
  (∀ (i : Fin n), Odd i.val → ∀ x y z,
    (m i.castSucc).eval M ![x, y, y, z] = (m i.succ).eval M ![x, y, y, z])

namespace AlgClass

variable (K : AlgClass.{s, u} S)

def CongruencePermutable : Prop :=
  ∀ B ∈ K, B.val.algebra.CongruencePermutable

def CongruenceDistributive : Prop :=
  ∀ B ∈ K, B.val.algebra.CongruenceDistributive

def CongruenceModular : Prop :=
  ∀ B ∈ K, B.val.algebra.CongruenceModular

/-- A variety is arithmetical when it is both congruence permutable and congruence
distributive. -/
def IsArithmetical : Prop :=
  K.CongruencePermutable ∧ K.CongruenceDistributive

def HasMalcevTerm : Prop :=
  ∃ p : Term S (Fin 3), ∀ B ∈ K, p.IsMalcev B.val.algebra

def HasMajorityTerm : Prop :=
  ∃ t : Term S (Fin 3), ∀ B ∈ K, t.IsMajority B.val.algebra

def HasPixleyTerm : Prop :=
  ∃ q : Term S (Fin 3), ∀ B ∈ K, q.IsPixley B.val.algebra

def HasJonssonTerms : Prop :=
  ∃ (n : ℕ) (t : Fin (n + 1) → Term S (Fin 3)), ∀ B ∈ K, IsJonssonSequence B.val.algebra t

def HasDayTerms : Prop :=
  ∃ (n : ℕ) (m : Fin (n + 1) → Term S (Fin 4)), ∀ B ∈ K, IsDaySequence B.val.algebra m

end AlgClass

namespace SetAlgClass

variable (K : SetAlgClass.{s, w} S)

def CongruencePermutable : Prop :=
  ∀ B, K B → B.algebra.CongruencePermutable

def CongruenceDistributive : Prop :=
  ∀ B, K B → B.algebra.CongruenceDistributive

def CongruenceModular : Prop :=
  ∀ B, K B → B.algebra.CongruenceModular

def IsArithmetical : Prop :=
  K.CongruencePermutable ∧ K.CongruenceDistributive

def HasMalcevTerm : Prop :=
  ∃ p : Term S (Fin 3), ∀ B, K B → p.IsMalcev B.algebra

def HasMajorityTerm : Prop :=
  ∃ t : Term S (Fin 3), ∀ B, K B → t.IsMajority B.algebra

def HasPixleyTerm : Prop :=
  ∃ q : Term S (Fin 3), ∀ B, K B → q.IsPixley B.algebra

def HasJonssonTerms : Prop :=
  ∃ (n : ℕ) (t : Fin (n + 1) → Term S (Fin 3)), ∀ B, K B → IsJonssonSequence B.algebra t

def HasDayTerms : Prop :=
  ∃ (n : ℕ) (m : Fin (n + 1) → Term S (Fin 4)), ∀ B, K B → IsDaySequence B.algebra m

end SetAlgClass

namespace AlgIso

variable {B : Type v} {M : Algebra S A} {N : Algebra S B}

/-- Pullback along an algebra isomorphism identifies the two inclusion orders. -/
def congruenceOrderIso (e : AlgIso M N) : Congruence N ≃o Congruence M where
  toFun := Congruence.comap e.toHom
  invFun := Congruence.comap e.symm.toHom
  left_inv θ := by
    apply Congruence.ext
    intro a b
    change θ (e.toEquiv (e.toEquiv.symm a)) (e.toEquiv (e.toEquiv.symm b)) ↔ θ a b
    simp only [Equiv.apply_symm_apply]
  right_inv θ := by
    apply Congruence.ext
    intro a b
    change θ (e.toEquiv.symm (e.toEquiv a)) (e.toEquiv.symm (e.toEquiv b)) ↔ θ a b
    simp only [Equiv.symm_apply_apply]
  map_rel_iff' := by
    intro α β
    rw [Congruence.le_iff, Congruence.le_iff]
    change (∀ ⦃a b : A⦄, α (e a) (e b) → β (e a) (e b)) ↔
      (∀ ⦃a b : B⦄, α a b → β a b)
    constructor
    · intro h a b hab
      obtain ⟨a, rfl⟩ := e.toEquiv.surjective a
      obtain ⟨b, rfl⟩ := e.toEquiv.surjective b
      exact h hab
    · exact fun h _ _ hab => h hab

@[simp]
theorem congruenceOrderIso_apply (e : AlgIso M N) (θ : Congruence N) (a b : A) :
    e.congruenceOrderIso θ a b ↔ θ (e a) (e b) :=
  Iff.rfl

/-- Surjectivity lifts the intermediate witness of a composite to the source carrier. -/
theorem comp_congruenceOrderIso_iff (e : AlgIso M N) (α β : Congruence N) (a b : A) :
    Relation.Comp (e.congruenceOrderIso α) (e.congruenceOrderIso β) a b ↔
      Relation.Comp α β (e a) (e b) :=
  (e.toEquiv.surjective.exists (p := fun c => α (e a) c ∧ β c (e b))).symm

private theorem congruencePermutable_of (e : AlgIso M N)
    (h : M.CongruencePermutable) : N.CongruencePermutable := by
  intro α β
  have h' := h (e.congruenceOrderIso α) (e.congruenceOrderIso β)
  change Relation.Comp α β = Relation.Comp β α
  funext x y
  obtain ⟨a, rfl⟩ := e.toEquiv.surjective x
  obtain ⟨b, rfl⟩ := e.toEquiv.surjective y
  apply propext
  rw [← e.comp_congruenceOrderIso_iff α β, ← e.comp_congruenceOrderIso_iff β α]
  exact Iff.of_eq (congrFun₂ h' a b)

theorem congruencePermutable_iff (e : AlgIso M N) :
    M.CongruencePermutable ↔ N.CongruencePermutable :=
  ⟨e.congruencePermutable_of, e.symm.congruencePermutable_of⟩

private theorem congruenceDistributive_of (e : AlgIso M N)
    (h : M.CongruenceDistributive) : N.CongruenceDistributive := by
  intro α β γ
  let f := e.congruenceOrderIso
  apply f.injective
  simpa only [OrderIso.map_inf, OrderIso.map_sup] using h (f α) (f β) (f γ)

theorem congruenceDistributive_iff (e : AlgIso M N) :
    M.CongruenceDistributive ↔ N.CongruenceDistributive :=
  ⟨e.congruenceDistributive_of, e.symm.congruenceDistributive_of⟩

private theorem congruenceModular_of (e : AlgIso M N)
    (h : M.CongruenceModular) : N.CongruenceModular := by
  intro α β γ hγα
  let f := e.congruenceOrderIso
  apply f.injective
  simpa only [OrderIso.map_inf, OrderIso.map_sup] using
    h (f α) (f β) (f γ) (f.monotone hγα)

theorem congruenceModular_iff (e : AlgIso M N) :
    M.CongruenceModular ↔ N.CongruenceModular :=
  ⟨e.congruenceModular_of, e.symm.congruenceModular_of⟩

private theorem map_eval_fin_three (e : AlgIso M N) (t : Term S (Fin 3)) (a b c : A) :
    e (t.eval M ![a, b, c]) = t.eval N ![e a, e b, e c] := by
  change e.toHom (t.eval M ![a, b, c]) = _
  rw [e.toHom.map_eval]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem map_eval_fin_four (e : AlgIso M N) (t : Term S (Fin 4)) (a b c d : A) :
    e (t.eval M ![a, b, c, d]) = t.eval N ![e a, e b, e c, e d] := by
  change e.toHom (t.eval M ![a, b, c, d]) = _
  rw [e.toHom.map_eval]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem isMalcev_of (e : AlgIso M N) (t : Term S (Fin 3)) (h : t.IsMalcev N) :
    t.IsMalcev M := by
  refine ⟨fun x y => e.toEquiv.injective ?_, fun x y => e.toEquiv.injective ?_⟩
  · simpa only [e.map_eval_fin_three] using h.1 (e x) (e y)
  · simpa only [e.map_eval_fin_three] using h.2 (e x) (e y)

theorem isMalcev_iff (e : AlgIso M N) (t : Term S (Fin 3)) :
    t.IsMalcev M ↔ t.IsMalcev N :=
  ⟨e.symm.isMalcev_of t, e.isMalcev_of t⟩

private theorem isMajority_of (e : AlgIso M N) (t : Term S (Fin 3)) (h : t.IsMajority N) :
    t.IsMajority M := by
  refine ⟨fun x y => e.toEquiv.injective ?_, fun x y => e.toEquiv.injective ?_,
    fun x y => e.toEquiv.injective ?_⟩
  · simpa only [e.map_eval_fin_three] using h.1 (e x) (e y)
  · simpa only [e.map_eval_fin_three] using h.2.1 (e x) (e y)
  · simpa only [e.map_eval_fin_three] using h.2.2 (e x) (e y)

theorem isMajority_iff (e : AlgIso M N) (t : Term S (Fin 3)) :
    t.IsMajority M ↔ t.IsMajority N :=
  ⟨e.symm.isMajority_of t, e.isMajority_of t⟩

private theorem isPixley_of (e : AlgIso M N) (t : Term S (Fin 3)) (h : t.IsPixley N) :
    t.IsPixley M := by
  refine ⟨fun x y => e.toEquiv.injective ?_, fun x y => e.toEquiv.injective ?_,
    fun x y => e.toEquiv.injective ?_⟩
  · simpa only [e.map_eval_fin_three] using h.1 (e x) (e y)
  · simpa only [e.map_eval_fin_three] using h.2.1 (e x) (e y)
  · simpa only [e.map_eval_fin_three] using h.2.2 (e x) (e y)

theorem isPixley_iff (e : AlgIso M N) (t : Term S (Fin 3)) :
    t.IsPixley M ↔ t.IsPixley N :=
  ⟨e.symm.isPixley_of t, e.isPixley_of t⟩

private theorem isJonssonSequence_of (e : AlgIso M N) {n : ℕ}
    (t : Fin (n + 1) → Term S (Fin 3)) (h : IsJonssonSequence N t) :
    IsJonssonSequence M t := by
  obtain ⟨first, last, absorb, even, odd⟩ := h
  refine ⟨fun x y z => e.toEquiv.injective ?_, fun x y z => e.toEquiv.injective ?_,
    fun i x y => e.toEquiv.injective ?_, fun i hi x y => e.toEquiv.injective ?_,
    fun i hi x y => e.toEquiv.injective ?_⟩
  · simpa only [e.map_eval_fin_three] using first (e x) (e y) (e z)
  · simpa only [e.map_eval_fin_three] using last (e x) (e y) (e z)
  · simpa only [e.map_eval_fin_three] using absorb i (e x) (e y)
  · simpa only [e.map_eval_fin_three] using even i hi (e x) (e y)
  · simpa only [e.map_eval_fin_three] using odd i hi (e x) (e y)

theorem isJonssonSequence_iff (e : AlgIso M N) {n : ℕ}
    (t : Fin (n + 1) → Term S (Fin 3)) :
    IsJonssonSequence M t ↔ IsJonssonSequence N t :=
  ⟨e.symm.isJonssonSequence_of t, e.isJonssonSequence_of t⟩

private theorem isDaySequence_of (e : AlgIso M N) {n : ℕ}
    (m : Fin (n + 1) → Term S (Fin 4)) (h : IsDaySequence N m) :
    IsDaySequence M m := by
  obtain ⟨first, last, absorb, even, odd⟩ := h
  refine ⟨fun x y z w => e.toEquiv.injective ?_, fun x y z w => e.toEquiv.injective ?_,
    fun i x y => e.toEquiv.injective ?_, fun i hi x y => e.toEquiv.injective ?_,
    fun i hi x y z => e.toEquiv.injective ?_⟩
  · simpa only [e.map_eval_fin_four] using first (e x) (e y) (e z) (e w)
  · simpa only [e.map_eval_fin_four] using last (e x) (e y) (e z) (e w)
  · simpa only [e.map_eval_fin_four] using absorb i (e x) (e y)
  · simpa only [e.map_eval_fin_four] using even i hi (e x) (e y)
  · simpa only [e.map_eval_fin_four] using odd i hi (e x) (e y) (e z)

theorem isDaySequence_iff (e : AlgIso M N) {n : ℕ}
    (m : Fin (n + 1) → Term S (Fin 4)) :
    IsDaySequence M m ↔ IsDaySequence N m :=
  ⟨e.symm.isDaySequence_of m, e.isDaySequence_of m⟩

end AlgIso
end UniversalAlgebra
