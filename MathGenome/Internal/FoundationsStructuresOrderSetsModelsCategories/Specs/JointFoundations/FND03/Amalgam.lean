import Mathlib.ModelTheory.ElementaryMaps

open FirstOrder FirstOrder.Language
universe u v u' v' w z t
namespace Specs.JointFoundations.FND03

def jointEmbedding_type : Prop :=
  ∀ {L : Language.{u,v}} {K : Language.{u',v'}} (ρ : L →ᴸ K)
    (B : Type w) [L.Structure B] [Nonempty B]
    (C : Type z) [K.Structure C] [L.Structure C] [ρ.IsExpansionOn C] [Nonempty C],
    ElementarilyEquivalent L B C →
    ∃ (D : Type (max w z)) (_ : K.Structure D) (_ : Nonempty D),
      letI := ρ.reduct D
      Nonempty (B ↪ₑ[L] D) ∧ Nonempty (C ↪ₑ[K] D)

def amalgamOver_type : Prop :=
  ∀ {L : Language.{u,v}} {K : Language.{u',v'}} (ρ : L →ᴸ K)
    (B : Type w) [L.Structure B] [Nonempty B]
    (C : Type z) [K.Structure C] [L.Structure C] [ρ.IsExpansionOn C] [Nonempty C],
    ∀ (A : Type t) [L.Structure A] [Nonempty A] (i : A ↪ₑ[L] B) (j : A ↪ₑ[L] C),
    ∃ (D : Type (max w z)) (_ : K.Structure D) (_ : Nonempty D),
      letI := ρ.reduct D
      ∃ (f : B ↪ₑ[L] D) (g : C ↪ₑ[K] D), ∀ a, f (i a) = g (j a)

end Specs.JointFoundations.FND03
