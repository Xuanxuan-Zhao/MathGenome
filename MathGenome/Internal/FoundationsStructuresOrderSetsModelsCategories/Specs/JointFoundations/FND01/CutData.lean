import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.OrderedField
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Set.Basic

universe u

namespace JointFoundations.FND01

def IsRatCut (A : Set ℚ) : Prop :=
  A.Nonempty ∧ (∃ r : ℚ, r ∉ A) ∧
    (∀ ⦃a b : ℚ⦄, a ≤ b → b ∈ A → a ∈ A) ∧
    ∀ a ∈ A, ∃ b ∈ A, a < b

abbrev D := {A : Set ℚ // IsRatCut A}

def cutLE (A B : D) : Prop := A.val ⊆ B.val

/-- The raw comparison map. Archimedeanness enters when proving cut properties. -/
def lowerCut {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (x : F) : Set ℚ := {q : ℚ | (q : F) < x}

def ratCut (r : ℚ) : Set ℚ := {q | q < r}

def cutZero : Set ℚ := ratCut 0

def cutOne : Set ℚ := ratCut 1

def cutAdd (A B : Set ℚ) : Set ℚ :=
  {q | ∃ a ∈ A, ∃ b ∈ B, q = a + b}

def cutNeg (A : Set ℚ) : Set ℚ :=
  {q | ∃ r : ℚ, r ∉ A ∧ q < -r}

def cutMulNonneg (A B : Set ℚ) : Set ℚ :=
  cutZero ∪ {q | ∃ a ∈ A, ∃ b ∈ B, 0 < a ∧ 0 < b ∧ q < a * b}

def cutInvPos (A : Set ℚ) : Set ℚ :=
  {q | ∃ r : ℚ, r ∉ A ∧ 0 < r ∧ q < 1 / r}

open scoped Classical in
noncomputable def cutMul (A B : Set ℚ) : Set ℚ :=
  if cutZero ⊆ A then
    if cutZero ⊆ B then cutMulNonneg A B
    else cutNeg (cutMulNonneg A (cutNeg B))
  else
    if cutZero ⊆ B then cutNeg (cutMulNonneg (cutNeg A) B)
    else cutMulNonneg (cutNeg A) (cutNeg B)

open scoped Classical in
noncomputable def cutInv (A : Set ℚ) : Set ℚ :=
  if A = cutZero then cutZero
  else if cutZero ⊂ A then cutInvPos A
  else cutNeg (cutInvPos (cutNeg A))

namespace Specs

def cutPredicateType := Set ℚ → Prop
def cutCarrierType := Type
def cutRelationType := D → D → Prop
def lowerCutType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F], F → Set ℚ
def ratCutType := ℚ → Set ℚ
def cutConstantType := Set ℚ
def cutUnaryType := Set ℚ → Set ℚ
def cutBinaryType := Set ℚ → Set ℚ → Set ℚ

end Specs
end JointFoundations.FND01
