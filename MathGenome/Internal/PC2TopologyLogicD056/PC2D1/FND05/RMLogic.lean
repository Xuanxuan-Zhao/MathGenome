import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMLogic
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicSemantics
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicOrder

/-! FND05 D03. The syntactic rules and their interpretation use the
same named two-sorted formulas, including for open instances of schemes. -/
namespace PC2D1.FND05.RMLogic
open PC2D1.FND04 TwoSort RM Function
universe w

section
variable {T U A B : Theory} {a b : Formula}

theorem weaken (h : T ⊆ U) (d : Derives T a) : Derives U a :=
  Derivation.weaken h d

theorem compose (h : provesScheme U T) (d : Derives T a) : Derives U a :=
  Derivation.compose h d

theorem transfer (h : T ⊆ U) (ha : provesScheme U A) (hb : provesScheme (T ∪ A) B) :
    provesScheme U B :=
  Derivation.transfer h ha hb

theorem instantiate (x : Nat) (t : Tm) (d : Derives T (.all x a)) (h : (a.inst x t).Alpha b) :
    Derives T b :=
  Derivation.instantiate x t d h

theorem instantiateSet (u v : Nat) (d : Derives T (.allSet u a)) (h : (a.instSet u v).Alpha b) :
    Derives T b :=
  Derivation.instantiateSet u v d h

theorem parameters (σ : Nat → Tm) (τ : Nat → Nat) (d : Derives T a) :
    Derives T (a.subst σ τ) :=
  Derivation.parameters σ τ d

theorem specializeClosure (d : Proves T (close a)) : Derives T a :=
  Derivation.specializeClosure d

end

theorem fresh (a : Formula) (σ : Nat → Tm) (τ : Nat → Nat) :
    ∃ u, u ∉ (a.subst σ τ).fs ∧ ∀ i ∈ a.fs, τ i ≠ u :=
  Derivation.fresh a σ τ

/-- The two tests for Δ₁ comprehension can share a fresh output name
even when distinct parameter names are identified by the substitution. -/
theorem freshPair (p q : Formula) (σ : Nat → Tm) (τ : Nat → Nat) :
    ∃ u, u ∉ (p.subst σ τ).fs ∧ u ∉ (q.subst σ τ).fs ∧
      ∀ i ∈ p.fs ∪ q.fs, τ i ≠ u := by
  obtain ⟨u, hu, hi⟩ := fresh (.imp p q) σ τ
  exact ⟨u, fun h => hu (Finset.mem_union_left _ h),
    fun h => hu (Finset.mem_union_right _ h), hi⟩

theorem bounded (d : Bool) (x : Nat) (s t : Tm) (a : Formula) :
    Delta0 (comparison d s t) ∧ (x ∉ t.varFinset → Delta0 a →
      Delta0 (boundedAll d x t a) ∧ Delta0 (boundedEx d x t a)) :=
  Order.bounded d x s t a

section
variable {M : Type w} [(Arithmetic.lang []).Structure M] [Nonempty M]
  (S : Set (Set M)) [Nonempty S]

theorem sound {T : Theory} {a : Formula} (h : Models S T) (d : Derives T a) : Valid S a :=
  Semantics.sound S h d

theorem substitution (a : Formula) (σ : Nat → Tm) (τ : Nat → Nat) (ρ : Nat → M) (η : Nat → S) :
    (a.subst σ τ).Realize S ρ η ↔ a.Realize S (fun i => (σ i).realize ρ) (η ∘ τ) :=
  Semantics.substitution S a σ τ ρ η

theorem alpha {a b : Formula} (h : a.Alpha b) (ρ : Nat → M) (η : Nat → S) :
    a.Realize S ρ η ↔ b.Realize S ρ η :=
  Semantics.alpha S h ρ η

theorem comprehend (a : Formula) (x u : Nat) (hu : u ∉ a.fs) :
    Valid S (comprehension x u a).val ↔
      ∀ ρ η, ∃ U : S, ∀ m, m ∈ U.val ↔ a.Realize S (update ρ x m) η :=
  Semantics.comprehend S a x u hu

open private realizeIff from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicSemantics in
/-- Both tests use the same parameters. Only the consequent binds the output set. -/
theorem validDeltaInstance (x u : Nat) (p q : Formula) (hu : u ∉ p.fs) :
    Valid S (deltaInstance x u p q).val ↔ ∀ ρ η,
      (∀ m, p.Realize S (update ρ x m) η ↔ ¬ q.Realize S (update ρ x m) η) →
      ∃ U : S, ∀ m, m ∈ U.val ↔ p.Realize S (update ρ x m) η := by
  rw [deltaInstance, Semantics.validClose]
  simp only [Valid, Formula.exSet, Formula.Realize, realizeIff,
    FirstOrder.Language.Term.realize_var, update_self, Semantics.updateSet S p hu,
    not_forall, not_exists, not_not]

/-- A fresh name for both predicates always exists, so its choice imposes
no restriction on the parameters in the semantic comprehension condition. -/
theorem modelsDeltaComprehension :
    Models S deltaComprehension ↔
      ∀ (x : Nat) (p q : Formula), Sigma1 p → Sigma1 q → ∀ ρ η,
        (∀ m, p.Realize S (update ρ x m) η ↔ ¬ q.Realize S (update ρ x m) η) →
        ∃ U : S, ∀ m, m ∈ U.val ↔ p.Realize S (update ρ x m) η := by
  constructor
  · intro h x p q hp hq
    obtain ⟨u, _, _, hu⟩ := freshPair p q FirstOrder.Language.Term.var id
    have hpu : u ∉ p.fs := fun e => hu u (Finset.mem_union_left _ e) rfl
    have hqu : u ∉ q.fs := fun e => hu u (Finset.mem_union_right _ e) rfl
    exact (validDeltaInstance S x u p q hpu).mp (h _ ⟨x, u, p, q, hp, hq, hpu, hqu, rfl⟩)
  · rintro h s ⟨x, u, p, q, hp, hq, hpu, _, rfl⟩
    exact (validDeltaInstance S x u p q hpu).mpr (h x p q hp hq)

theorem order (d : Bool) (s t : Tm) (ρ : Nat → M) (η : Nat → S) :
    (comparison d s t).Realize S ρ η ↔ difference d (s.realize ρ) (t.realize ρ) :=
  Order.order S d s t ρ η

theorem bounds (d : Bool) (x : Nat) (t : Tm) (a : Formula) (ρ : Nat → M) (η : Nat → S)
    (hx : x ∉ t.varFinset) :
    ((boundedAll d x t a).Realize S ρ η ↔ ∀ m, difference d m (t.realize ρ) →
      a.Realize S (update ρ x m) η) ∧
    ((boundedEx d x t a).Realize S ρ η ↔ ∃ m, difference d m (t.realize ρ) ∧
      a.Realize S (update ρ x m) η) :=
  Order.bounds S d x t a ρ η hx

end
end PC2D1.FND05.RMLogic
