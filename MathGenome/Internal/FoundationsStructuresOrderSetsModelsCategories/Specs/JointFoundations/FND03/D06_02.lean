import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ACVF
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Padic
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Laurent
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.ModelTheory.Satisfiability

open FirstOrder FirstOrder.Language
namespace JointFoundations.FND03.Valued.ACVF
open ValuedSyntax

noncomputable def pair {K : Type} [Field K] (A : ValuationSubring K) :=
  (ringChar K, ringChar (Residue A))

def Compatible (c : ℕ × ℕ) : Prop :=
  c = (0,0) ∨ ∃ p : ℕ, p.Prime ∧ (c = (0,p) ∨ c = (p,p))

def Specifies (S : divLanguage.Theory) (c : ℕ × ℕ) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (A : ValuationSubring K),
    (∃ x : K, x ∉ A) → letI := divStructure A
                       K ⊨ S ↔ pair A = c

def Witness {K : Type} [Field K] (A : ValuationSubring K) (c : ℕ × ℕ) : Prop :=
  ∃ B : ValuationSubring (AlgebraicClosure K), Extends A B (algebraMap K _) ∧
    (∃ x, x ∉ B) ∧ pair B = c

namespace Laws

def examples : Prop :=
  Witness (Laurent.ringOfIntegers ℚ) (0,0) ∧
  ∀ (p : ℕ) [Fact p.Prime], Witness (PAdic.integers p) (0,p) ∧
    Witness (Laurent.ringOfIntegers (ZMod p)) (p,p)

def primeFields : Prop :=
  ∀ (K : Type) [Field K] (A : ValuationSubring K), Compatible (pair A) ∧
    (∀ [CharZero K], ringChar (Residue A) = 0 →
      ∀ x y : ℚ, Divides A x y ↔ x ≠ 0 ∨ y = 0) ∧
    (∀ [CharZero K] (p : ℕ) [Fact p.Prime], ringChar (Residue A) = p →
      ∀ x y : ℚ, Divides A x y ↔ y = 0 ∨
        (x ≠ 0 ∧ padicValRat p x ≤ padicValRat p y)) ∧
    (∀ (p : ℕ) [Fact p.Prime] [CharP K p] (x y : ZMod p),
      Divides A (ZMod.castHom (dvd_refl p) K x) (ZMod.castHom (dvd_refl p) K y) ↔
        x ≠ 0 ∨ y = 0)

def classification : Prop :=
  ∃ T : divLanguage.Theory, Specs.JointFoundations.FND03.EliminatesQuantifiers_value T ∧
    (∀ (K : Type) [Nonempty K] [S : divLanguage.Structure K],
      K ⊨ T ↔ ∃ (_ : Field K) (A : ValuationSubring K), S = divStructure A ∧
        IsAlgClosed K ∧ ∃ x : K, x ∉ A) ∧
    (∀ (K L : Type) [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
      (A : ValuationSubring K) (B : ValuationSubring L),
      (∃ x, x ∉ A) → (∃ y, y ∉ B) →
      letI := divStructure A
      letI := divStructure B
      ElementarilyEquivalent divLanguage K L ↔ pair A = pair B) ∧
    (∀ c, Compatible c → ∃ S, T ⊆ S ∧ S.IsComplete ∧ Specifies S c) ∧
    (∀ S, T ⊆ S → S.IsComplete → ∃! c, Compatible c ∧ Specifies S c)

end Laws
end JointFoundations.FND03.Valued.ACVF
