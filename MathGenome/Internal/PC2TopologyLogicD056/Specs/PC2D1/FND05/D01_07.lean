import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.StageApprox
import Mathlib.Data.Nat.Find

namespace PC2D1.FND05.TrueStages
open StageApprox Oracle
noncomputable section
open Classical

variable (S : ℕ → Set ℕ)

def lengthAt (s : ℕ) : ℕ :=
  Nat.find (show ∃ i, i = s ∨ i ∈ S s \ S (s-1) from ⟨s, Or.inl rfl⟩)

def ancestor (s t : ℕ) : Prop :=
  s ≤ t ∧ ∀ v, s < v → v ≤ t → lengthAt S s ≤ lengthAt S v

def parent (t : ℕ) : ℕ :=
  t - 1 - Nat.find (show ∃ i, i = t ∨ ancestor S (t-1-i) t from ⟨t, Or.inl rfl⟩)

def chain (D : Set ℕ) : Set ℕ :=
  {s | ∀ i < lengthAt S s, i ∈ S s ↔ i ∈ D}

def consecutive (D : Set ℕ) (s t : ℕ) : Prop :=
  s ∈ chain S D ∧ t ∈ chain S D ∧ s < t ∧
  ∀ v, s < v → v < t → v ∉ chain S D

def missed (T : ℕ → Set ℕ) (D : Set ℕ) (s u t y : ℕ) : Prop :=
  s < u ∧ u < t ∧ consecutive S D s t ∧ parent S t = s ∧
  y ∈ T t \ T (parent S t) ∧ y ∈ T (t-1) ∧ y ∉ T t \ T (t-1)

namespace Expected

def effective : Prop := ∀ S D, Presentation S D →
  lengthAt S 0 = 0 ∧ Computable (lengthAt S) ∧
  Computable₂ (fun s => bit {t | ancestor S s t}) ∧ Computable (parent S) ∧
  turingLE (chain S D) D

def tree : Prop := ∀ S D, Presentation S D →
  (∀ t, ancestor S 0 t) ∧ (∀ t, ancestor S t t) ∧
  (∀ s t, ancestor S s t → ancestor S t s → s = t) ∧
  (∀ s t v, ancestor S s t → ancestor S t v → ancestor S s v) ∧
  (∀ s t v, ancestor S s v → ancestor S t v → ancestor S s t ∨ ancestor S t s) ∧
  (∀ t, 0 < t → parent S t < t ∧ ancestor S (parent S t) t ∧
    ∀ s, s < t → ancestor S s t → ancestor S s (parent S t)) ∧
  (∀ s t, ancestor S s t → ∀ i < lengthAt S s, i ∈ S s ↔ i ∈ S t)

def truth : Prop := ∀ S D, Presentation S D →
  (∀ b, ∃ n, ∀ s ≥ n, b ≤ lengthAt S s) ∧
  (∀ s, s ∈ chain S D ↔ ∀ t ≥ s, ancestor S s t) ∧
  0 ∈ chain S D ∧ (∀ b, ∃ t ≥ b, t ∈ chain S D) ∧
  (∀ s t, s ∈ chain S D → t ∈ chain S D → ancestor S s t ∨ ancestor S t s) ∧
  (∀ s t, ancestor S s t → t ∈ chain S D → s ∈ chain S D) ∧
  (∀ s t, consecutive S D s t → parent S t = s)

def comparison : Prop := ∀ S D, Presentation S D →
  ∀ T : ℕ → Set ℕ, Monotone T → ∀ u y, 0 < u → u ∉ chain S D →
    y ∈ T u \ T (u-1) → ∃ s t, missed S T D s u t y

def gaps : Prop := ∃ S T D C, Presentation S D ∧ Presentation T C ∧
  Enumeration.CE D ∧ Enumeration.CE C ∧ turingLE D C ∧ ¬ turingLE C D ∧
  ∀ B : ℕ, ∃ s u t y, 0 < u ∧ u ∉ chain S D ∧ y ∈ T u \ T (u-1) ∧
    missed S T D s u t y ∧ B < t - parent S t

end Expected
end
end PC2D1.FND05.TrueStages
