import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RM

namespace PC2D1.FND05.RMLogic
open PC2D1.FND04 TwoSort RM Function
universe w

def difference {M : Type w} [A : (Arithmetic.lang []).Structure M]
    (strict : Bool) (m n : M) : Prop :=
  ∃ z : M, A.funMap Arithmetic.Op.add (fun i => if i.val = 0 then z else
    if strict then A.funMap Arithmetic.Op.succ (fun _ => m) else m) = n

namespace Expected
def weaken : Prop := ∀ {T U : Theory} {a : Formula}, T ⊆ U → Derives T a → Derives U a
def compose : Prop := ∀ {T U : Theory} {a : Formula}, provesScheme U T → Derives T a → Derives U a
def transfer : Prop := ∀ {T U A B : Theory}, T ⊆ U → provesScheme U A →
  provesScheme (T ∪ A) B → provesScheme U B
def instantiate : Prop := ∀ {T : Theory} {a b : Formula} (x : Nat) (t : Tm),
  Derives T (.all x a) → (a.inst x t).Alpha b → Derives T b
def instantiateSet : Prop := ∀ {T : Theory} {a b : Formula} (u v : Nat),
  Derives T (.allSet u a) → (a.instSet u v).Alpha b → Derives T b
def parameters : Prop := ∀ {T : Theory} {a : Formula} (σ : Nat → Tm) (τ : Nat → Nat),
  Derives T a → Derives T (a.subst σ τ)
def specializeClosure : Prop := ∀ {T : Theory} {a : Formula}, Proves T (close a) → Derives T a
def fresh : Prop := ∀ (a : Formula) (σ : Nat → Tm) (τ : Nat → Nat),
  ∃ u, u ∉ (a.subst σ τ).fs ∧ ∀ i ∈ a.fs, τ i ≠ u
def bounded : Prop := ∀ (d : Bool) (x : Nat) (s t : Tm) (a : Formula),
  Delta0 (comparison d s t) ∧ (x ∉ t.varFinset → Delta0 a →
    Delta0 (boundedAll d x t a) ∧ Delta0 (boundedEx d x t a))
def sound : Prop := ∀ {M : Type w} [(Arithmetic.lang []).Structure M] [Nonempty M]
  (S : Set (Set M)) [Nonempty S] {T : Theory} {a : Formula}, Models S T → Derives T a → Valid S a
def substitution : Prop := ∀ {M : Type w} [(Arithmetic.lang []).Structure M] [Nonempty M]
  (S : Set (Set M)) [Nonempty S] (a : Formula) (σ : Nat → Tm) (τ : Nat → Nat) (ρ : Nat → M) (η : Nat → S),
  (a.subst σ τ).Realize S ρ η ↔ a.Realize S (fun i => (σ i).realize ρ) (η ∘ τ)
def alpha : Prop := ∀ {M : Type w} [(Arithmetic.lang []).Structure M] [Nonempty M]
  (S : Set (Set M)) [Nonempty S] {a b : Formula}, a.Alpha b → ∀ ρ η, a.Realize S ρ η ↔ b.Realize S ρ η
def comprehend : Prop := ∀ {M : Type w} [(Arithmetic.lang []).Structure M] [Nonempty M]
  (S : Set (Set M)) [Nonempty S] (a : Formula) (x u : Nat), u ∉ a.fs → (Valid S (comprehension x u a).val ↔
    ∀ ρ η, ∃ U : S, ∀ m, m ∈ U.val ↔ a.Realize S (update ρ x m) η)
def order : Prop := ∀ {M : Type w} [(Arithmetic.lang []).Structure M] [Nonempty M]
  (S : Set (Set M)) [Nonempty S] (d : Bool) (s t : Tm) (ρ : Nat → M) (η : Nat → S),
  (comparison d s t).Realize S ρ η ↔ difference d (s.realize ρ) (t.realize ρ)
def bounds : Prop := ∀ {M : Type w} [(Arithmetic.lang []).Structure M] [Nonempty M]
  (S : Set (Set M)) [Nonempty S] (d : Bool) (x : Nat) (t : Tm) (a : Formula) (ρ : Nat → M) (η : Nat → S),
  x ∉ t.varFinset →
  ((boundedAll d x t a).Realize S ρ η ↔ ∀ m, difference d m (t.realize ρ) →
    a.Realize S (update ρ x m) η) ∧
  ((boundedEx d x t a).Realize S ρ η ↔ ∃ m, difference d m (t.realize ρ) ∧
    a.Realize S (update ρ x m) η)
end Expected
end PC2D1.FND05.RMLogic
