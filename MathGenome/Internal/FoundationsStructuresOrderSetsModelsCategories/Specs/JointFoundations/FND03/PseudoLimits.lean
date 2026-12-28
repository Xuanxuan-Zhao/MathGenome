import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Values
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

noncomputable section
namespace JointFoundations.FND03.Valued
open Polynomial Filter IntermediateField
universe u v w

def PseudoLimit {L : Type v} [Field L] (B : ValuationSubring L)
    {I : Type w} (c : I → L) (γ : I → WithTop (Gamma B)) (z : L) : Prop :=
  ∀ i, value B (z - c i) = γ i

def PseudoConvergent {L : Type v} [Field L] (B : ValuationSubring L)
    {I : Type w} [LinearOrder I] (c : I → L) (γ : I → WithTop (Gamma B)) : Prop :=
  StrictMono γ ∧ ∀ i j, i < j → value B (c j - c i) = γ i

namespace Laws
def immediate_approx : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L}
    (h : IsValuedEmbedding A B f), Immediate h → ∀ x : L, x ∉ Set.range f →
    (∀ a : K, ∃ b : K, value B (x - f a) < value B (x - f b)) ∧
    ∃ (I : Type v) (_ : LinearOrder I), Nonempty I ∧ WellFoundedLT I ∧ NoMaxOrder I ∧
      ∃ c : I → K, Function.Injective c ∧
        PseudoConvergent B (f ∘ c) (fun i => value B (x - f (c i))) ∧
        ∀ a : K, ∃ i, value B (x - f a) < value B (x - f (c i))

def pseudo_separation : Prop :=
  ∀ {L : Type v} [Field L] {B : ValuationSubring L}
    {I : Type w} [LinearOrder I] [NoMaxOrder I]
    {c : I → L} {γ : I → WithTop (Gamma B)}, PseudoConvergent B c γ →
    ∀ z : L, ¬ PseudoLimit B c γ z →
      ∃ δ, ∀ᶠ j in atTop, value B (z - c j) = δ ∧ δ < γ j

def algebraic_pseudo_limit : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] [IsAlgClosed L]
    {A : ValuationSubring K} {B : ValuationSubring L},
    IsValuedEmbedding A B (algebraMap K L) →
    ∀ {I : Type w} [LinearOrder I] [Nonempty I] [NoMaxOrder I]
    (c : I → K) (γ : I → WithTop (Gamma B)),
    PseudoConvergent B (algebraMap K L ∘ c) γ →
    (∀ a : K, ¬ PseudoLimit B (algebraMap K L ∘ c) γ (algebraMap K L a)) →
    (∃ z, IsAlgebraic K z ∧ PseudoLimit B (algebraMap K L ∘ c) γ z) →
    ∃ z, IsAlgebraic K z ∧ PseudoLimit B (algebraMap K L ∘ c) γ z ∧
      (∀ y, IsAlgebraic K y → PseudoLimit B (algebraMap K L ∘ c) γ y →
        (minpoly K z).natDegree ≤ (minpoly K y).natDegree) ∧
      (∀ g : K[X], g ≠ 0 → g.natDegree < (minpoly K z).natDegree →
        ∀ᶠ i in atTop, g.eval (c i) ≠ 0 ∧
          0 < value B (aeval z g / algebraMap K L (g.eval (c i)) - 1)) ∧
      K⟮z⟯ ≠ ⊥ ∧ Algebra.IsAlgebraic K K⟮z⟯ ∧
      ∃ h : IsValuedEmbedding A (B.comap K⟮z⟯.val.toRingHom) (algebraMap K K⟮z⟯), Immediate h
end Laws
end JointFoundations.FND03.Valued
