import Mathlib.FieldTheory.KummerExtension

open Polynomial IntermediateField Module

namespace JointFoundations.FND03.CyclicForms
universe u v

def artinSchreierGeneratorType : Prop :=
  ∀ (F : Type u) (L : Type v) [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] [IsCyclic Gal(L/F)]
    (p : ℕ) [Fact p.Prime] [CharP F p], finrank F L = p →
    ∃ (z : L) (b : F), z ^ p - z = algebraMap F L b ∧ F⟮z⟯ = ⊤

def kummerGeneratorType : Prop :=
  ∀ (F : Type u) (L : Type v) [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] [IsCyclic Gal(L/F)]
    (p : ℕ) [Fact p.Prime], finrank F L = p → (primitiveRoots p F).Nonempty →
    ∃ (z : L) (b : F), z ^ p = algebraMap F L b ∧ F⟮z⟯ = ⊤

def artinSchreierDichotomyType : Prop :=
  ∀ (F : Type u) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] (b : F),
    (∃ x : F, x ^ p - x = b) ∨
      (Irreducible (X ^ p - X - C b) ∧ (X ^ p - X - C b).natDegree = p)

end JointFoundations.FND03.CyclicForms
