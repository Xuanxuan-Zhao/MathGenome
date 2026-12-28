import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.ElementarySubstructures

open FirstOrder FirstOrder.Language
universe u v w z

namespace Specs.JointFoundations.FND03

def atomicDiagramIff_type : Prop :=
  ∀ (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M]
    (N : Type z) [L.Structure N] [Nonempty N] [L[[M]].Structure N]
    [(L.lhomWithConstants M).IsExpansionOn N],
    N ⊨ ({σ | (M ⊨ σ) ∧ (σ.IsAtomic ∨
      ∃ τ : L[[M]].Sentence, τ.IsAtomic ∧ σ = τ.not)} : L[[M]].Theory) ↔
      ∃ f : M ↪[L] N, ∀ a, f a = (L.con a : N)

def elementaryDiagramIff_type : Prop :=
  ∀ (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M]
    (N : Type z) [L.Structure N] [Nonempty N] [L[[M]].Structure N]
    [(L.lhomWithConstants M).IsExpansionOn N],
    N ⊨ L.elementaryDiagram M ↔ ∃ f : M ↪ₑ[L] N, ∀ a, f a = (L.con a : N)

def diagramExtension_type : Prop :=
  ∀ (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M]
    (N : Type z) [L.Structure N] [Nonempty N] [L[[M]].Structure N]
    [(L.lhomWithConstants M).IsExpansionOn N], N ⊨ L.elementaryDiagram M →
    ∃ (C : Type z) (_ : L.Structure (M ⊕ C)) (e : (M ⊕ C) ≃[L] N)
      (i : M ↪[L] (M ⊕ C)), i.toHom.range.IsElementary ∧
      ∀ a, i a = Sum.inl a ∧ e (Sum.inl a) = (L.con a : N)

end Specs.JointFoundations.FND03
