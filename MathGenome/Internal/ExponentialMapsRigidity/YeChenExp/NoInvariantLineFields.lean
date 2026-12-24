import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.NoInvariantLineFields
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LContradiction
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LocalEquivalence
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LineEquivalence

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LContradiction
open Specs.YeChenExp

namespace YeChenExp

theorem no_invariant_line_fields_conditional (noStanding : LContradiction.no_standing_type) :
    NoInvariantLineFields.no_invariant_line_fields_type := by
  intro c hc μ hμ
  let parameter : Exp.Parameter := ⟨c, hc⟩
  have hinterior := (invariant_line_field_iff_interior_nonhyperbolic parameter).mp ⟨μ, hμ⟩
  obtain ⟨ν, hstanding⟩ := standing_of_interior_nonhyperbolic parameter hinterior
  exact noStanding c ν hstanding

theorem no_invariant_geometric_line_fields_conditional
    (noStanding : LContradiction.no_standing_type) :
    NoInvariantLineFields.no_invariant_geometric_line_fields_type := by
  intro c hc E L hL
  obtain ⟨μ, hμ⟩ := (invariant_line_field_iff c hc).mp ⟨E, L, hL⟩
  exact no_invariant_line_fields_conditional noStanding c hc μ hμ

end YeChenExp

theorem _root_.«YeChenExp».«no_invariant_geometric_line_fields» : _root_.«Specs».«YeChenExp».«NoInvariantLineFields».«no_invariant_geometric_line_fields_type» :=
  @_root_.«YeChenExp».«no_invariant_geometric_line_fields_conditional» (@_root_.«YeChenExp».«no_standing»)
theorem _root_.«YeChenExp».«no_invariant_line_fields» : _root_.«Specs».«YeChenExp».«NoInvariantLineFields».«no_invariant_line_fields_type» :=
  @_root_.«YeChenExp».«no_invariant_line_fields_conditional» (@_root_.«YeChenExp».«no_standing»)
