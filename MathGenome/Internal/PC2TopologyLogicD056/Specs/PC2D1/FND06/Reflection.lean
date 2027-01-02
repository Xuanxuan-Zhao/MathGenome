import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Relativize
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C05_01

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Absolute Core.Omega
universe u
namespace PC2D1.FND06.Reflection

variable {M : Type u} (E : M → M → Prop)

/-- Slot zero is the object being defined. -/
def singles {n : ℕ} (p : TupleForm (n+1)) (v : Fin n → M) (x : M) :=
  ∀ y, Core.truth E p (Fin.cons y v) ↔ y = x

def localSingles {n : ℕ} (p : TupleForm (n+1)) (v : Fin n → M) (x t : M) :=
  E x t ∧ ∃ w : Fin n → {z // E z t}, (∀ i, (w i).val = v i) ∧
    ∀ y : {z // E z t}, Core.inside E {z | E z t} p (Fin.cons y w) ↔ y.val = x

/-- The distinguished parameter can be any set, in particular a real. -/
def allowed (r : M) {n : ℕ} (v : Fin n → M) :=
  ∀ i, Core.ordinalAt E (v i) ∨ v i = r

variable [Nonempty M]

def scheme (R V : ClassRec.Rel 0) :=
  hierarchy E (instanceRel E R Fin.elim0) (instanceRel E V Fin.elim0) ∧
  (∀ (Φ : List (Σ n, TupleForm n)) (γ : M), Core.ordinalAt E γ → ∀ A : M,
    ∃ η t, Core.ordinalAt E η ∧ E γ η ∧ instanceRel E V Fin.elim0 η t ∧
      ¬ voidSet E t ∧ incl E A t ∧
      ∀ n (p : TupleForm n), Sigma.mk n p ∈ Φ → ∀ s : Fin n → {z // E z t},
        Core.truth E p (fun i => (s i).val) ↔ Core.inside E {z | E z t} p s) ∧
  (∀ {n : ℕ} (p : TupleForm (n+1)), ∃ q : TupleForm (n+2),
    ∀ v x,
      (singles E p v x → ∃ η t, Core.ordinalAt E η ∧ instanceRel E V Fin.elim0 η t ∧
        localSingles E p v x t) ∧
      ∀ η t, instanceRel E V Fin.elim0 η t → localSingles E p v x t →
        singles E q (Fin.cons η v) x) ∧
  ∀ r x : M, (∃ (n : ℕ) (p : TupleForm (n+1)) (v : Fin n → M), allowed E r v ∧ singles E p v x) ↔
    ∃ (n : ℕ) (p : TupleForm (n+1)) (v : Fin n → M) (η t : M), allowed E r v ∧ Core.ordinalAt E η ∧
      instanceRel E V Fin.elim0 η t ∧ localSingles E p v x t

namespace Expected
def reflection : Prop :=
  Specs.JointFoundations.FND02.finiteReflection_type.{u} ∧
  ∃ R V : ClassRec.Rel 0, ∀ {M : Type u} [Nonempty M] (E : M → M → Prop),
    (modelsZF E → scheme E R V) ∧
    ∀ (W : Set M) [Nonempty W], Core.innerModel E Core.ZF W → scheme (sub E W) R V
end Expected
end PC2D1.FND06.Reflection
