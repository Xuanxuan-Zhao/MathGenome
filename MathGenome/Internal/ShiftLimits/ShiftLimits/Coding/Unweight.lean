import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Unweight
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRemoveWeight
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory OrdinaryV89

namespace ShiftLimits.Coding

open CodingModelSpec CodingObservableSpec CodingCodeSpec CodingTableSpec
open CodingLiftSpec CodingRemoveWeightSpec

open private ae_tagged from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRemoveWeight

/-- A single short prediction with the simultaneous test-row error bounds of §24. -/
theorem changeOfScale : UnweightSpec.changeOfScaleStatement := by
  intro Ω mΩ M κ hκ hκ₁ B hB E hE length blocks hblocks
  have hphases := hblocks.1.eventually (CodingLift.conditionalPhasesWithAuxiliary κ hκ hκ₁ B hB)
  filter_upwards [CodingLift.segmentCoverage κ blocks hblocks.1,
    hphases, CodingLift.coprime κ hκ hκ₁ B hB E hE blocks hblocks,
    CodingRemoveWeight.testErrorBound κ hκ hκ₁ B hB E hE blocks hblocks] with
    l hcover hphase hcop herror
  intro b
  refine ⟨hcover b, CodingLift.auxiliaryProbability b (blocks l).law (fun a ha => (hcover b a ha).1),
    ?_, ?_, CodingLift.backgroundWithAuxiliary M b (blocks l).law,
    hphase b M.toPrefixData (blocks l).law, ?_, ?_⟩
  · intro a ha
    exact ⟨fun j => CodingLift.sampleLaw M b a j.val, CodingLift.jointDistribution M b a,
      CodingLift.domination (blocks l) b a ha⟩
  · intro x n
    obtain ⟨hα, hshift, hz, _⟩ :=
      CodingLift.coordinates M b x.1.1.val x.1.2.1 x.1.2.2.val n.val x.2
    exact ⟨CodingLift.indexBound b x.1.1.val x.1.2.1 x.1.2.2 n, hα, hshift, hz⟩
  · intro F d hd v hv s hs
    have hc (a : ℕ+) (ha : a ∈ (blocks l).law.mass.support) : a.val.Coprime s.val := by
      rw [hs]
      exact hcop b a ha F d hd v hv
    refine ⟨hc, fun x n => ?_⟩
    exact CodingLift.row M b x.1.1.val s x.1.2.1 x.1.2.2.val n.val x.2
      (hc x.1.1.val x.1.1.property)
  · intro V g hread hbound
    refine ⟨?_, CodingRemoveWeight.bounded (blocks l) V b g hbound,
      CodingRemoveWeight.readable (blocks l) V b hκ g hread, herror b V g hread hbound⟩
    let := M.probability (shortCutoff b)
    apply ae_tagged
    intro t
    filter_upwards [CodingLift.letters V b t.1.val] with ω hω
    exact fun n => hω t.2.1 t.2.2.val n.val

end ShiftLimits.Coding
