import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.DimValue

namespace PC2D1.TOP01.DimTest.Expected
open TopologicalSpace Covers DimValue
universe u v w

def dim_le_iff : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] (n : ℕ),
    Dim X ≤ ((n : ℤ) : WithTop ℤ) ↔ DimLE X n

def dimLE_iff_finite_refinements : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] (n : ℕ),
    DimLE X n ↔ ∀ (ι : Type v) (U : ι → Set X), OpenCover U →
      ∃ (m : ℕ) (V : Fin m → Set X), OpenCover V ∧ Refines V U ∧ OrderLE V (n + 1)

def dimLE_iff_refinements : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] (n : ℕ),
    DimLE X n ↔ ∀ (ι : Type v) (U : ι → Set X), OpenCover U →
      ∃ (κ : Type w) (V : κ → Set X), OpenCover V ∧ Refines V U ∧ OrderLE V (n + 1)

def dim_eq_iff_isLeast : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] [Nonempty X]
    (n : ℕ), Dim X = ((n : ℤ) : WithTop ℤ) ↔ IsLeast {k | DimLE X k} n

def dim_eq_top_iff : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] [Nonempty X],
    Dim X = ⊤ ↔ ¬ ∃ n, DimLE X n

end PC2D1.TOP01.DimTest.Expected
