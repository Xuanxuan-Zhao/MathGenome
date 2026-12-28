import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.C03_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.C03_04

namespace JointFoundations.FND01.C03_05

universe u v w x

theorem comparisonRefl :
  ∀ (A : Type u), Nonempty (A ↪ A) := by
  intro A
  exact ⟨Function.Embedding.refl A⟩

theorem comparisonTrans :
  ∀ (A : Type u) (B : Type v) (C : Type w),
    Nonempty (A ↪ B) → Nonempty (B ↪ C) → Nonempty (A ↪ C) := by
  rintro A B C ⟨f⟩ ⟨g⟩
  exact ⟨f.trans g⟩

theorem comparisonAntisymm :
  ∀ (A : Type u) (B : Type v),
    Nonempty (A ↪ B) → Nonempty (B ↪ A) → Nonempty (A ≃ B) := by
  rintro A B ⟨f⟩ ⟨g⟩
  obtain ⟨h, hh⟩ := schroederBernstein f.injective g.injective
  exact ⟨Equiv.ofBijective h hh⟩

theorem comparisonCongr :
  ∀ (A : Type u) (B : Type v) (A' : Type w) (B' : Type x),
    Nonempty (A ≃ A') → Nonempty (B ≃ B') →
    (Nonempty (A ↪ B) ↔ Nonempty (A' ↪ B')) := by
  rintro A B A' B' ⟨a⟩ ⟨b⟩
  constructor
  · rintro ⟨f⟩
    exact ⟨(a.symm.toEmbedding.trans f).trans b.toEmbedding⟩
  · rintro ⟨f⟩
    exact ⟨(a.toEmbedding.trans f).trans b.symm.toEmbedding⟩

theorem sumProdCongr :
  ∀ (A : Type u) (B : Type v) (A' : Type w) (B' : Type x),
    Nonempty (A ≃ A') → Nonempty (B ≃ B') →
    Nonempty ((A ⊕ B) ≃ (A' ⊕ B')) ∧ Nonempty ((A × B) ≃ (A' × B')) := by
  rintro A B A' B' ⟨a⟩ ⟨b⟩
  exact ⟨⟨Equiv.sumCongr a b⟩, ⟨Equiv.prodCongr a b⟩⟩

theorem sumProdMono :
  ∀ (A : Type u) (B : Type v) (A' : Type w) (B' : Type x),
    Nonempty (A ↪ A') → Nonempty (B ↪ B') →
    Nonempty ((A ⊕ B) ↪ (A' ⊕ B')) ∧ Nonempty ((A × B) ↪ (A' × B')) := by
  rintro A B A' B' ⟨a⟩ ⟨b⟩
  exact ⟨⟨a.sumMap b⟩, ⟨a.prodMap b⟩⟩

theorem finiteSumProd :
  ∀ (A : Type u) (B : Type v) (m n : ℕ),
    Nonempty (A ≃ Fin m) → Nonempty (B ≃ Fin n) →
    Nonempty ((A ⊕ B) ≃ Fin (m + n)) ∧ Nonempty ((A × B) ≃ Fin (m * n)) := by
  intro A B m n ha hb
  exact (C03_01.finiteCardinality A B m n ha hb).2.2.2

end JointFoundations.FND01.C03_05
