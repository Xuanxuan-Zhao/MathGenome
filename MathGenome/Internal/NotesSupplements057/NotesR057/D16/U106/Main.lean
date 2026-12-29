import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D16.U106.Main
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C12InitialProperties

namespace NotesR057.D16.U106

open ExpandedFA.P1

/-- R057-D16-106. The evaluation map identifies every common zero with zero. -/
theorem separatingRight_of_hausdorff : Spec.Necessity := by
  intro 𝕜 X Y _ _ _ _ _ B
  letI := C12DualPairSpec.DualPairTopologyValue 𝕜 X Y B
  intro hT x hx
  have heval : (fun y => B y x) = (fun y => B y 0) :=
    funext fun y => (hx y).trans (map_zero (B y)).symm
  apply Inseparable.eq
  apply inseparable_iff_forall_isOpen.mpr
  rintro s ⟨t, ⟨u, _, rfl⟩, rfl⟩
  change (fun y => B y x) ∈ u ↔ (fun y => B y 0) ∈ u
  rw [heval]

/-- R057-D16-106. Exactly the pairings separating X give a Hausdorff topology. -/
theorem dualPairTopology_hausdorff_iff : Spec.HausdorffIff := by
  intro 𝕜 X Y _ _ _ _ _ B
  exact ⟨separatingRight_of_hausdorff 𝕜 X Y B,
    C12InitialProperties.dualPairTopology_hausdorff 𝕜 X Y B⟩

end NotesR057.D16.U106
