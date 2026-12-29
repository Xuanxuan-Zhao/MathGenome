import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P102.U121.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.P102.U121.Endpoint
import MathGenome.Internal.NotesSupplements057.NotesR057.P102.U121.FiniteNorms

open MeasureTheory P102.Sobolev
open scoped ENNReal

namespace NotesR057.P102.U121

/-- R057-P1-02-121. The supremum dominates the limit along the lifted profiles. -/
theorem complexSharpness : ComplexSharpness := by
  intro d hd
  let : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ d)⟩
  intro Ω hne hb α hα
  obtain ⟨_, _, u, _, _, hu, _, _, hdiv⟩ := concentration d hd Ω hne hb
  apply top_unique
  exact le_of_tendsto' (hdiv α hα) fun n =>
    le_iSup₂_of_le (u n) (hu n).2.2.le le_rfl

/-- R057-P1-02-121. The sharp Trudinger–Moser threshold including complex scalars. -/
theorem sharpThreshold : SharpThreshold :=
  ⟨trudinger_moser_upperBound, trudinger_moser_sharpness, embedding, complexProfile,
    concentration, complexSharpness, complexFiniteNorms, endpoint⟩

end NotesR057.P102.U121
