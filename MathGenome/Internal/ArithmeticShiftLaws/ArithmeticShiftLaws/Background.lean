import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Background

open MeasureTheory

namespace ArithmeticShiftLaws

noncomputable section

abbrev BackgroundPoint := BackgroundSpec.Point
abbrev BackgroundSite := BackgroundSpec.Site
abbrev BackgroundLaw := BackgroundSpec.Law
abbrev frequencyPhase := BackgroundSpec.frequencyPhase
abbrev HasPolynomialFrequencyGrowth := @BackgroundSpec.HasPolynomialFrequencyGrowth
abbrev backgroundEmpiricalLaw := @BackgroundSpec.backgroundEmpiricalLaw
abbrev IsBackgroundLimitAlong := @BackgroundSpec.IsBackgroundLimitAlong
abbrev IsAllowedBackground := @BackgroundSpec.IsAllowedBackground
abbrev expandBackground := @BackgroundSpec.expandBackground
abbrev backgroundShift := @BackgroundSpec.backgroundShift
abbrev expandedBackgroundLaw := @BackgroundSpec.expandedBackgroundLaw
abbrev backgroundField := @BackgroundSpec.backgroundField

theorem measurableExpandBackground : BackgroundSpec.measurableExpandBackgroundStatement := by
  intro I
  apply Measurable.of_eval
  intro h
  exact (measurable_fst.add_const (ResidueSpecs.diagonalValue h)).prodMk
    (measurable_fst.comp measurable_snd |>.prodMk
      ((measurable_pi_apply h).comp (measurable_snd.comp measurable_snd)))

theorem continuousExpandBackground : BackgroundSpec.continuousExpandBackgroundStatement := by
  intro I
  apply continuous_pi
  intro h
  exact (continuous_fst.add continuous_const).prodMk
    ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_apply h).comp (continuous_snd.comp continuous_snd)))

theorem expandBackgroundShift : BackgroundSpec.expandBackgroundShiftStatement := by
  intro I x
  funext h
  change (x.1 + ((1 : ℤ) : OrdinaryV89.ProfiniteInt) + (h : OrdinaryV89.ProfiniteInt),
      x.2.1, x.2.2 (h + 1)) =
    (x.1 + ((h + 1 : ℤ) : OrdinaryV89.ProfiniteInt), x.2.1, x.2.2 (h + 1))
  rw [Int.cast_add, add_assoc, add_comm ((1 : ℤ) : OrdinaryV89.ProfiniteInt)]

private def backgroundPointOfPath {I : Type*} (A : ℤ → BackgroundSite I) : BackgroundPoint I :=
  ((A 0).1, (A 0).2.1, fun h => (A h).2.2)

private theorem measurableBackgroundPointOfPath {I : Type*} :
    Measurable (@backgroundPointOfPath I) :=
  (measurable_fst.comp (measurable_pi_apply 0)).prodMk
    ((measurable_fst.comp (measurable_snd.comp (measurable_pi_apply 0))).prodMk
      (Measurable.of_eval fun h => measurable_snd.comp (measurable_snd.comp (measurable_pi_apply h))))

theorem backgroundFieldExpand : BackgroundSpec.backgroundFieldExpandStatement := by
  intro Ω I _ P Y
  unfold BackgroundSpec.backgroundField
  congr 1
  have hrecover : Y = backgroundPointOfPath ∘ (expandBackground ∘ Y) := by
    funext ω
    simp [backgroundPointOfPath, expandBackground, BackgroundSpec.expandBackground,
      ResidueSpecs.translateValue, ResidueSpecs.diagonalValue]
  apply le_antisymm
  · rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurableExpandBackground (I := I)).comap_le
  · conv_lhs => rw [hrecover]
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurableBackgroundPointOfPath (I := I)).comap_le

end

end ArithmeticShiftLaws
