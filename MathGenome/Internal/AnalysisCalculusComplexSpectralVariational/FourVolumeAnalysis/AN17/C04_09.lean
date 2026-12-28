import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.CompactMap
import MathGenome.Internal.VariationalMethods.VariationalNotes.FixedPoints.Schauder
import MathGenome.Internal.VariationalMethods.VariationalNotes.FixedPoints.Schaefer
import Mathlib.Analysis.RCLike.Basic

namespace FourVolumeAnalysis.AN17

universe u

theorem schauder :
  ∀ (𝕜 : Type) (X : Type u) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X],
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    ∀ C : Set X, C.Nonempty → IsClosed C → Convex ℝ C →
      ∀ T : C → C, CompactMap T → ∃ x : C, T x = x := by
  intro 𝕜 X _ _ _ _
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  intro C hne hclosed hconv T hT
  apply VariationalNotes.FixedPoints.Schauder.fixed_point X C hne hclosed hconv T hT.1
  -- The compact subtype closure maps to a closed set containing the ambient range.
  have hK := hT.2.image (continuous_subtype_val (p := fun x => x ∈ C))
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  rintro _ ⟨x, rfl⟩
  exact ⟨T x, subset_closure (Set.mem_range_self x), rfl⟩

theorem schaefer :
  ∀ (𝕜 : Type) (X : Type u) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X],
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    ∀ T : X → X, Continuous T →
      (∀ B : Set X, Bornology.IsBounded B → IsCompact (closure (T '' B))) →
      Bornology.IsBounded {x : X | ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧ x = t • T x} →
      ∃ x : X, T x = x := by
  intro 𝕜 X _ _ _ _
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  exact VariationalNotes.FixedPoints.Schaefer.schaefer X

end FourVolumeAnalysis.AN17
