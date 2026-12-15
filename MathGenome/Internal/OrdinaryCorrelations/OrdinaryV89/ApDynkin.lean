import Mathlib.MeasureTheory.Measure.Restrict
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDynkin

/-! The π–λ theorem and finite-measure uniqueness from Appendix A. -/

namespace OrdinaryV89.ApDynkin

open Set MeasurableSpace MeasureTheory

/-- A λ-system is closed under differences of nested members. -/
theorem nestedDifference {α : Type*} (D : DynkinSystem α) {A B : Set α}
    (hA : D.Has A) (hB : D.Has B) (hBA : B ⊆ A) : D.Has (A \ B) :=
  D.has_sdiff hA hB hBA

/-- The generated λ-system is least among those containing the family. -/
theorem leastDynkinSystem {α : Type*} (P : Set (Set α)) :
    IsLeast {D : DynkinSystem α | ∀ A ∈ P, D.Has A} (DynkinSystem.generate P) :=
  ⟨DynkinSystem.GenerateHas.basic, fun D hD => D.generate_le hD⟩

/-- The least λ-system containing the given family is its generated σ-field. -/
theorem dynkinSystemEqGenerated {α : Type*} (P : Set (Set α)) (_hUniv : univ ∈ P)
    (hInter : ∀ A ∈ P, ∀ B ∈ P, A ∩ B ∈ P) :
    DynkinSystem.generate P = DynkinSystem.ofMeasurableSpace (generateFrom P) := by
  have hPi : IsPiSystem P := fun A hA B hB _ => hInter A hA B hB
  rw [DynkinSystem.generateFrom_eq hPi, DynkinSystem.ofMeasurableSpace_toMeasurableSpace]

/-- Finite measures on the generated σ-field are determined by the generating family. -/
theorem finiteMeasureUniqueness {α : Type*} {m : MeasurableSpace α} (P : Set (Set α))
    (hGen : m = generateFrom P) (hUniv : univ ∈ P)
    (hInter : ∀ A ∈ P, ∀ B ∈ P, A ∩ B ∈ P)
    (μ ν : @Measure α m) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hAgree : ∀ A ∈ P, μ A = ν A) : μ = ν := by
  have hPi : IsPiSystem P := fun A hA B hB _ => hInter A hA B hB
  exact Measure.ext_of_generateFrom_of_iUnion P (fun _ : ℕ => univ) hGen hPi
    (Set.iUnion_const univ) (fun _ => hUniv) (fun _ => measure_ne_top μ univ) hAgree

end OrdinaryV89.ApDynkin
