import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set

namespace JointAnalysis.AN11.ConeSums.Specs

def pairCone : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A B C : Set E},
    IsClosed A → IsClosed B →
    IsClosed C → (∀ t : ℝ, 0 ≤ t → ∀ x ∈ C, t • x ∈ C) →
    (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) →
    (∀ x ∈ C, -x ∈ C → x = 0) →
    (∃ a : E, ∀ x ∈ A, x - a ∈ C) →
    (∃ a : E, ∀ x ∈ B, x - a ∈ C) →
    ∀ K : Set E, IsCompact K →
    IsCompact ((A ×ˢ B) ∩
      (fun p : E × E => p.1 + p.2) ⁻¹' K)

def tripleCone : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A B D C : Set E},
    IsClosed A → IsClosed B → IsClosed D →
    IsClosed C → (∀ t : ℝ, 0 ≤ t → ∀ x ∈ C, t • x ∈ C) →
    (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) →
    (∀ x ∈ C, -x ∈ C → x = 0) →
    (∃ a : E, ∀ x ∈ A, x - a ∈ C) →
    (∃ a : E, ∀ x ∈ B, x - a ∈ C) →
    (∃ a : E, ∀ x ∈ D, x - a ∈ C) →
    ∀ K : Set E, IsCompact K →
    IsCompact ((A ×ˢ B ×ˢ D) ∩
      (fun p : E × E × E => p.1 + p.2.1 + p.2.2) ⁻¹' K)

def pairCompact : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : Set E},
    IsClosed A → IsClosed B →
    (IsCompact A ∨ IsCompact B) →
    ∀ K : Set E, IsCompact K →
    IsCompact ((A ×ˢ B) ∩
      (fun p : E × E => p.1 + p.2) ⁻¹' K)

def tripleCompact : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A B D : Set E},
    IsClosed A → IsClosed B → IsClosed D →
    (IsCompact A ∧ IsCompact B ∨ IsCompact A ∧ IsCompact D ∨ IsCompact B ∧ IsCompact D) →
    ∀ K : Set E, IsCompact K →
    IsCompact ((A ×ˢ B ×ˢ D) ∩
      (fun p : E × E × E => p.1 + p.2.1 + p.2.2) ⁻¹' K)

end JointAnalysis.AN11.ConeSums.Specs
