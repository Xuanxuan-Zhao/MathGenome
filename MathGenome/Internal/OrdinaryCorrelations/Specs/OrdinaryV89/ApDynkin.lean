import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! Appendix A, “Products” (paper.tex 5296–5304). -/

namespace Specs.OrdinaryV89.ApDynkin

open Set MeasurableSpace MeasureTheory

/-- A λ-system is closed under differences of nested members. -/
def nestedDifference : Prop :=
  ∀ {α : Type*} (D : DynkinSystem α) {A B : Set α},
    D.Has A → D.Has B → B ⊆ A → D.Has (A \ B)

/-- The generated λ-system is least among those containing the family. -/
def leastDynkinSystem : Prop :=
  ∀ {α : Type*} (P : Set (Set α)),
    IsLeast {D : DynkinSystem α | ∀ A ∈ P, D.Has A} (DynkinSystem.generate P)

/-- The least λ-system containing the given family is its generated σ-field. -/
def dynkinSystemEqGenerated : Prop :=
  ∀ {α : Type*} (P : Set (Set α)), univ ∈ P →
    (∀ A ∈ P, ∀ B ∈ P, A ∩ B ∈ P) →
    DynkinSystem.generate P = DynkinSystem.ofMeasurableSpace (generateFrom P)

/-- Finite measures on the generated σ-field are determined by the generating family. -/
def finiteMeasureUniqueness : Prop :=
  ∀ {α : Type*} {m : MeasurableSpace α} (P : Set (Set α)),
    m = generateFrom P → univ ∈ P → (∀ A ∈ P, ∀ B ∈ P, A ∩ B ∈ P) →
    ∀ (μ ν : @Measure α m) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ A ∈ P, μ A = ν A) → μ = ν

end Specs.OrdinaryV89.ApDynkin
