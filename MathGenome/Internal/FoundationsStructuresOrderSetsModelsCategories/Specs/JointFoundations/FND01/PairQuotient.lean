import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.PairField
import Mathlib.RingTheory.AdjoinRoot

namespace JointFoundations.FND01.PairQuotientSpecs
open Polynomial AdjoinRoot
universe u

noncomputable abbrev modulus (F : Type u) [Field F] : F[X] := X ^ 2 + 1

def uniqueComparison : Prop :=
  ∀ (F : Type u) [Field F], ∃! e : AdjoinRoot (modulus F) ≃ₐ[F] Pair F,
    e (root (modulus F)) = Pair.i F

def evaluation : Prop :=
  ∀ (F : Type u) [Field F],
    Function.Surjective (aeval (Pair.i F) : F[X] →ₐ[F] Pair F) ∧
    (∀ p : F[X], aeval (Pair.i F) p = 0 ↔ modulus F ∣ p) ∧
    ∀ e : AdjoinRoot (modulus F) ≃ₐ[F] Pair F, e (root (modulus F)) = Pair.i F →
      ∀ p : F[X], e (mk (modulus F) p) = aeval (Pair.i F) p

def conjugation : Prop :=
  ∀ (F : Type u) [Field F] (e : AdjoinRoot (modulus F) ≃ₐ[F] Pair F),
    e (root (modulus F)) = Pair.i F →
    ∃ s : AdjoinRoot (modulus F) ≃ₐ[F] AdjoinRoot (modulus F),
      Function.Involutive s ∧
      (∀ p : F[X], s (mk (modulus F) p) = mk (modulus F) (p.comp (-X))) ∧
      ∀ z, e (s z) = Pair.conj F (e z)

end JointFoundations.FND01.PairQuotientSpecs
