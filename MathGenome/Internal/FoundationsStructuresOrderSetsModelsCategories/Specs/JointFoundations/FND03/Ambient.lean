import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Types

open FirstOrder FirstOrder.Language Cardinal
open JointFoundations.FND03
universe u v w z t i
namespace Specs.JointFoundations.FND03

def IsStronglyHomogeneous_type := ∀ (L : Language.{u,v}) (M : Type w)
    [L.Structure M] [Nonempty M] (κ : Cardinal.{z}), Prop

def IsStronglyHomogeneous_value (L : Language.{u,v}) (M : Type w)
    [L.Structure M] [Nonempty M] (κ : Cardinal.{z}) : Prop :=
  ∀ (A : Set M) (f : A → M), IsPartialElementary_value L A f →
    lift.{z} (#A) < lift.{w} κ → ∃ e : M ≃[L] M, ∀ a : A, e a = f a

def ambientExtension_type : Prop :=
  ∀ (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M]
    (κ : Cardinal.{z}), ℵ₀ ≤ κ →
    ∃ (N : Type (max u v w z)) (_ : L.Structure N) (_ : Nonempty N),
      Nonempty (M ↪ₑ[L] N) ∧ IsSaturated_value L N κ ∧ IsStronglyHomogeneous_value L N κ

def embedSmallOver_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {N : Type z} [L.Structure N] [Nonempty N] {κ : Cardinal.{t}},
    IsSaturated_value L N κ → lift.{t} (#M) < lift.{w} κ →
    ∀ (A : Set M) (f : A → N), IsPartialElementary_value L A f →
      ∃ e : M ↪ₑ[L] N, ∀ a : A, e a = f a

def transportTuple_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{z}}, ℵ₀ ≤ κ → IsStronglyHomogeneous_value L M κ →
    ∀ (A : Set M), lift.{z} (#A) < lift.{w} κ →
    ∀ {n : ℕ} (a b : Fin n → M), (namedTheory L A).typeOf a = (namedTheory L A).typeOf b →
      ∃ e : M ≃[L] M, (∀ x : A, e x = x.val) ∧ ∀ i, e (a i) = b i

def commonAmbientOver_type : Prop := ∀ {L : Language.{u,v}} {T : L.Theory}
    (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T]
    {κ : Cardinal.{z}} (hk : ℵ₀ ≤ κ) {ι : Type i}
    (X : ι → Theory.ModelType.{u,v,t} T)
    (small : ∀ j, lift.{z} (#(X j)) < lift.{t} κ)
    (A : ∀ j, Set (X j)) (p : ∀ j, A j → M)
    (agree : ∀ j, IsPartialElementary_value L (A j) (p j)),
    ∃ (N : Type (max u v w z)) (_ : L.Structure N) (_ : Nonempty N)
      (e : M ↪ₑ[L] N) (f : ∀ j, X j ↪ₑ[L] N),
      N ⊨ T ∧ IsSaturated_value L N κ ∧ IsStronglyHomogeneous_value L N κ ∧
      ∀ j (a : A j), f j a = e (p j a)

end Specs.JointFoundations.FND03
