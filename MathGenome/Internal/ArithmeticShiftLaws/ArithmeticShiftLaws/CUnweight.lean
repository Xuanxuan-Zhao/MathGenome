import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CUnweight
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CTables
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.CommonBlock

open Filter MeasureTheory OrdinaryV89

namespace ArithmeticShiftLaws.CUnweight

open CodingModelSpec CodingObservableSpec CodingCodeSpec CodingTableSpec CodingLiftSpec
open CodingRemoveWeightSpec
open CodingBackgroundSpec (initialInformation information message)
open CodingCommonSpec (background shortMessage)

noncomputable section

universe u

abbrev liftedMessage : CUnweightSpecs.liftedMessageType := @CUnweightSpecs.liftedMessageValue

private theorem liftedInformation_eq {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω}
    {κ : ℝ} {N : ℕ+} (D : Block M N) (V : Observable M) (b : Table κ N.val) (hκ : 0 < κ)
    (heq : CTablesSpecs.paddedInformationValue V b hκ = information V b hκ)
    (hy : @Measurable _ _ (background D b) (initialInformation M.toPrefixData b)
      (sample M b D.law)) :
    background D b ⊔ MeasurableSpace.comap (liftedMessage D V b hκ) inferInstance =
      background D b ⊔ MeasurableSpace.comap (shortMessage D V b hκ) inferInstance := by
  let bg := background D b
  let y := sample M b D.law
  have hbg : bg ⊔ (initialInformation M.toPrefixData b).comap y = bg :=
    sup_eq_left.mpr (Measurable.comap_le hy)
  change bg ⊔ MeasurableSpace.comap (CTablesSpecs.paddedMessageValue V b hκ ∘ y) inferInstance =
    bg ⊔ MeasurableSpace.comap (message V b hκ ∘ y) inferInstance
  have h := congrArg (fun m : MeasurableSpace Ω => bg ⊔ m.comap y) heq
  simpa only [CTablesSpecs.paddedInformationValue, information, MeasurableSpace.comap_sup,
    ← sup_assoc, hbg, MeasurableSpace.comap_comp] using h

theorem changeOfScale : CUnweightSpecs.changeOfScaleStatement.{u} := by
  intro Ω mΩ M κ hκ hκ₁ B hB E hE length blocks hblocks
  have hpadded := hblocks.1.eventually (CTables.paddedInformationEq.{u} κ hκ hκ₁ B hB)
  filter_upwards [ComplexShiftLimits.Companion.CommonBlock.changeOfScale
    M κ hκ hκ₁ B hB E hE blocks hblocks, hpadded] with l hblock hpad
  intro b
  obtain ⟨hcover, haux, hlaw, hcoordinates, hbackground, hphases, hrows, hprediction⟩ := hblock b
  refine ⟨hcover, haux, hlaw, hcoordinates, ?_, hbackground, hphases, hrows, ?_⟩
  · change _ ⊔ _ ≤ _ ⊔ _
    exact sup_le_sup (MeasurableSpace.comap_mono bot_le)
      (MeasurableSpace.comap_mono (CTables.priorLeInitialInformation M.toPrefixData b))
  · intro V g hread hbound
    have heq := hpad b V
    rw [heq] at hread
    obtain ⟨hletters, hbounded, hreadable, herror⟩ := hprediction V g hread hbound
    refine ⟨hletters, hbounded, fun x => CTables.paddedMessageMemAlphabet V b hκ _, ?_, herror⟩
    rw [liftedInformation_eq (blocks l) V b hκ heq hbackground]
    exact hreadable

end

end ArithmeticShiftLaws.CUnweight
