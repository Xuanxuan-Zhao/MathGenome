import Mathlib.ModelTheory.Bundled

open FirstOrder FirstOrder.Language Cardinal
universe u v w z

namespace Specs.JointFoundations.FND03

def downwardBound_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] (A : Set M),
    ∃ S : L.ElementarySubstructure M, A ⊆ S ∧
      lift.{max u v} #S ≤ max (max (lift.{w} L.card) (lift.{max u v} #A)) ℵ₀

def downwardExact_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) (κ : Cardinal.{z}), ℵ₀ ≤ κ →
    lift.{z} L.card ≤ lift.{max u v} κ → lift.{z} #A ≤ lift.{w} κ →
    lift.{w} κ ≤ lift.{z} #M →
    ∃ S : L.ElementarySubstructure M, A ⊆ S ∧ lift.{z} #S = lift.{w} κ

def upwardExact_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Infinite M]
    (κ : Cardinal.{z}), lift.{z} L.card ≤ lift.{max u v} κ →
    lift.{z} #M ≤ lift.{w} κ →
    ∃ N : CategoryTheory.Bundled.{z} L.Structure, Nonempty (M ↪ₑ[L] N) ∧ #N = κ

def modelExact_type : Prop :=
  ∀ {L : Language.{u,v}} (T : L.Theory),
    (∃ M : Theory.ModelType.{u,v,w} T, Infinite M) →
    ∀ κ : Cardinal.{z}, ℵ₀ ≤ κ → lift.{z} L.card ≤ lift.{max u v} κ →
    ∃ N : Theory.ModelType.{u,v,z} T, #N = κ

end Specs.JointFoundations.FND03
