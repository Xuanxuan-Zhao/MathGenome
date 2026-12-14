import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.FixedStrip
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ResultZ
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Width
import Mathlib.Tactic.NormNum

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.FixedStrip
namespace LocalUniformity.ResultZ

theorem continuation_conditional : ResultZSpec.continuationStatement := by
  intro q _ χ
  constructor
  · intro s hs
    exact DirichletCharacter.LFunction_eq_LSeries χ hs
  · intro s _ hs
    exact DirichletCharacter.differentiableAt_LFunction χ s hs.symm

theorem nonvanishing_conditional
    (hfixed : Eisenstein.FixedStripSpec.nonvanishingStatement) :
    ResultZSpec.nonvanishingStatement := by
  intro q _ χ hχ s hs hpole
  have hwidth : (47 / 48 : ℝ) = 1 - WidthSpec.delta := by
    norm_num [WidthSpec.delta]
  exact hfixed q χ hχ s (hwidth ▸ hs) hpole

theorem nonvanishing_of_width_conditional
    (hfixed : Eisenstein.FixedStripSpec.nonvanishingStatement) :
    ResultZSpec.nonvanishingOfWidthStatement := by
  intro Δ _ hΔ q _ χ hχ s hs hpole
  exact nonvanishing_conditional hfixed q χ hχ s
    ((sub_le_sub_left hΔ 1).trans_lt hs) hpole

theorem width_parameters_conditional : ResultZSpec.widthParametersStatement :=
  ⟨Width.rho0_pos, Width.rho0_at_delta⟩

end LocalUniformity.ResultZ

theorem _root_.«LocalUniformity».«ResultZ».«continuation» : _root_.«LocalUniformity».«ResultZSpec».«continuationStatement» :=
  @_root_.«LocalUniformity».«ResultZ».«continuation_conditional»
theorem _root_.«LocalUniformity».«ResultZ».«nonvanishing» : _root_.«LocalUniformity».«ResultZSpec».«nonvanishingStatement» :=
  @_root_.«LocalUniformity».«ResultZ».«nonvanishing_conditional» (@_root_.«LocalUniformity».«Eisenstein».«FixedStrip».«nonvanishing»)
theorem _root_.«LocalUniformity».«ResultZ».«nonvanishing_of_width» : _root_.«LocalUniformity».«ResultZSpec».«nonvanishingOfWidthStatement» :=
  @_root_.«LocalUniformity».«ResultZ».«nonvanishing_of_width_conditional» (@_root_.«LocalUniformity».«Eisenstein».«FixedStrip».«nonvanishing»)
theorem _root_.«LocalUniformity».«ResultZ».«width_parameters» : _root_.«LocalUniformity».«ResultZSpec».«widthParametersStatement» :=
  @_root_.«LocalUniformity».«ResultZ».«width_parameters_conditional»
