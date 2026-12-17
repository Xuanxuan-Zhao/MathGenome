import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.InvariantData
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Background
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ConditionalLaw

namespace ArithmeticShiftLaws

noncomputable section

abbrev lagDifference := @InvariantDataSpec.lagDifference
abbrev multiplicativeDifference := @InvariantDataSpec.multiplicativeDifference
abbrev iteratedDifference := @InvariantDataSpec.iteratedDifference
abbrev MonomialExponents := InvariantDataSpec.MonomialExponents
abbrev pathMonomial := @InvariantDataSpec.pathMonomial
abbrev InvariantMonomial := @InvariantDataSpec.InvariantMonomial
abbrev invariantData := @InvariantDataSpec.invariantData
abbrev invariantDataField := @InvariantDataSpec.invariantDataField
abbrev residueCharacter := InvariantDataSpec.residueCharacter
abbrev invariantField := @InvariantDataSpec.invariantField
abbrev IsShiftEigenvalue := @InvariantDataSpec.isShiftEigenvalue
abbrev IsIID := @InvariantDataSpec.isIID

open MeasureTheory

instance {I : Type*} [Countable I] (μ : Measure (BackgroundSpec.Point I)) :
    Countable (InvariantMonomial μ) := by
  change Countable {a : MonomialExponents I // _}
  infer_instance

theorem measurablePathMonomial {I : Type*} (a : MonomialExponents I) :
    Measurable (pathMonomial a) := by
  classical
  change Measurable (fun x : BackgroundSpec.Point I =>
    ∏ ih ∈ a.support, x.2.2 ih.2 ih.1 ^ a ih)
  refine Finset.measurable_prod _ fun ih _ => ?_
  have hsite : Measurable (fun x : BackgroundSpec.Point I => x.2.2 ih.2) :=
    (measurable_pi_apply ih.2).comp (measurable_snd.comp measurable_snd)
  have hphase : Measurable (fun x : BackgroundSpec.Point I => x.2.2 ih.2 ih.1) :=
    (measurable_pi_apply ih.1).comp hsite
  exact (continuous_zpow (G := Circle) (a ih)).measurable.comp hphase

theorem measurableInvariantData {I : Type*} (μ : Measure (BackgroundSpec.Point I)) :
    Measurable (invariantData μ) :=
  (measurable_fst.comp measurable_snd).prodMk
    (Measurable.of_eval fun a : InvariantMonomial μ => measurablePathMonomial a.val)

theorem aeInvariantDataShift {I : Type*} [Countable I]
    (μ : Measure (BackgroundSpec.Point I)) :
    invariantData μ ∘ backgroundShift =ᵐ[μ] invariantData μ := by
  have hinv : ∀ a : InvariantMonomial μ,
      pathMonomial a.val ∘ backgroundShift =ᵐ[μ] pathMonomial a.val :=
    fun a => a.property
  filter_upwards [ae_all_iff.mpr hinv] with x hx
  exact Prod.ext rfl (funext hx)

end

end ArithmeticShiftLaws
