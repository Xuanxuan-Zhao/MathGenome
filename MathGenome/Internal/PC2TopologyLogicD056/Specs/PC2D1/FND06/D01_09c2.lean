import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.TypeRecords

open JointFoundations.FND02
open PC2D1.FND06.PreExtender PC2D1.FND06.TypeRecords
universe u v
namespace PC2D1.FND06.D01_09c2.Expected

/-- One parameter-free formula defining the pair of predicate sets at each height. -/
def uniform : Prop :=
  ∃ φ : TupleForm 3, ∀ {M : Type u} [Nonempty M] (W : World M),
    SetTheory.models W.r Core.ZFC →
    ∃ A : M → Stage M, Hierarchy W A ∧
      ∀ η, IsOrdinal W.r η → ∀ l d,
        Core.satisfies W.r φ ![η,l,d] ↔ l = (A η).lower ∧ d = (A η).elastic

/-- Complete types exist as sets even for internally finite tuples. -/
def types : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M), SetTheory.models W.r Core.ZFC →
    ∀ A : M → Stage M, ∀ η δ n x κ, IsOrdinal W.r η → Domain W κ →
      W.r κ η → inV W δ η → Internal.Tuple W η n x →
      ∃ b, Internal.Realizes W A η δ n x κ b

/-- The least limit strictly above κ is κ+ω. -/
def ranks : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M), SetTheory.models W.r Core.ZFC →
    ∀ n κ b, Internal.Record W n κ b →
      (∀ c, W.r c b → inV W c κ) ∧
      ∀ l, Domain W l → W.r κ l → inV W (Internal.pack W n κ b) l

/-- Compare along any transitive inclusion, with no elementarity hypothesis.
The result applies also to two inclusions into a common universe. -/
def absolute : Prop :=
  ∀ {M : Type u} {N : Type v} [Nonempty N] (W : World M) (U : World N),
    SetTheory.models U.r Core.ZFC → ∀ j : M ↪ N,
    (∀ x z, U.r z (j x) ↔ ∃ y, W.r y x ∧ j y = z) →
    ∀ {n m : ℕ} (p : Fin n ↪ Fin m) (w : Fields M m) (a : Fields M n),
      (Elastic W a ↔ Elastic U (⟨j a.dom, j a.body⟩ : Fields N n)) ∧
      (Lower W p w a ↔ Lower U p ⟨j w.dom,j w.body⟩ ⟨j a.dom,j a.body⟩)

def lower : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M), SetTheory.models W.r Core.ZFC →
    ∀ A, Hierarchy W A → ∀ η δ, IsOrdinal W.r η →
    ∀ {n m : ℕ} (p : Fin n ↪ Fin m) (w : Fields M m) (a : Fields M n) x,
      Realizes W A η δ x a → Lower W p w a →
      ∃ ν z, W.r ν η ∧ Realizes W A ν δ z w ∧ ∀ i, z (p i) = x i

def lowerInternal : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M), SetTheory.models W.r Core.ZFC →
    ∀ A, Hierarchy W A → ∀ η δ, IsOrdinal W.r η →
    ∀ n m p τ d κ b x, Internal.Realizes W A η δ n x κ b →
      Internal.Lower W n m p τ d κ b →
      ∃ ν z, W.r ν η ∧ Internal.Realizes W A ν δ m z τ d ∧ Internal.Match W n p x z

def subtuple : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M), SetTheory.models W.r Core.ZFC →
    ∀ A η δ n m p x z κ b, Internal.Realizes W A η δ m z κ b →
      Internal.Inj W n m p → Internal.Vec W n x → Internal.Match W n p x z →
      ∃ d, {c | W.r c d} = Internal.slots W n m p κ b ∧
        Internal.Realizes W A η δ n x κ d

def restrictSlots : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M), SetTheory.models W.r Core.ZFC →
    ∀ A η δ {n m : ℕ} (p : Fin n ↪ Fin m) (a : Fields M m) z,
      Realizes W A η δ z a →
      ∃ b, {c | W.r c b} = slots W p a ∧ Realizes W A η δ (z ∘ p) ⟨a.dom,b⟩

def projection : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M), SetTheory.models W.r Core.ZFC →
    ∀ A η δ n x κ b l, Internal.Realizes W A η δ n x κ b →
      Domain W l → (W.r l κ ∨ l = κ) →
      ∃ d, {c | W.r c d} = Internal.pr W l n κ b ∧ Internal.Realizes W A η δ n x l d

def elasticTest : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M), SetTheory.models W.r Core.ZFC →
    ∀ A, Hierarchy W A → ∀ η δ, IsOrdinal W.r η →
    ∀ {n : ℕ} (a : Fields M n) x, Realizes W A η δ x a →
      (Elastic W a ↔ ElasticClause W A η δ a.dom x)

end PC2D1.FND06.D01_09c2.Expected
