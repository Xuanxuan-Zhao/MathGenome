import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D02_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.StrictEmbedding
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.StrictEscape
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_03

open ExpandedFA.P1

namespace JointAnalysis.AN07.D02_05

theorem closedStepsAndBoundedSets : D02_05Spec.closedStepsAndBoundedSets := by
  intro 𝕜 _ E _ _ _ _ F _ _ _ _ _ j _ h
  obtain ⟨hT, hj⟩ := StrictEmbedding.closedSteps j h
  refine ⟨hT, hj, ?_⟩
  intro B
  have ambient := C02_03.bounded_iff_seminorm_bddAbove 𝕜 _ B h.2
  have step (n : ℕ) := by
    let := h.1.hausdorff n
    exact C02_03.bounded_iff_seminorm_bddAbove 𝕜 _ (j n ⁻¹' B)
      (with_continuous_seminorms (h.1.lcs n))
  constructor
  · intro hB
    have bound (p : Seminorm 𝕜 E) (hp : Continuous p) : BddAbove (p '' B) :=
      ambient.mp hB ⟨p, fun n => hp.comp (hj n).continuous⟩
    have contained : ∃ n, B ⊆ LinearMap.range (j n) := by
      by_contra hn
      have escape (n : ℕ) : ∃ x ∈ B, x ∉ LinearMap.range (j n) :=
        Set.not_subset.mp (fun hs => hn ⟨n, hs⟩)
      obtain ⟨p, hp, hu⟩ := StrictEscape.unbounded j h B escape
      obtain ⟨C, hC⟩ := bound p hp
      obtain ⟨x, hx, hgt⟩ := hu C
      exact (not_lt_of_ge (hC ⟨x, hx, rfl⟩)) hgt
    obtain ⟨n, hn⟩ := contained
    refine ⟨n, hn, (step n).mpr ?_⟩
    intro p
    obtain ⟨q, hq, he⟩ := StrictEmbedding.extension j h n p.val p.property
    apply (bound q hq).mono
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨j n x, hx, he x⟩
  · rintro ⟨n, hn, hb⟩
    apply ambient.mpr
    intro p
    apply ((step n).mp hb ⟨p.val.comp (j n), p.property n⟩).mono
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := hn hx
    exact ⟨y, hx, rfl⟩

end JointAnalysis.AN07.D02_05
