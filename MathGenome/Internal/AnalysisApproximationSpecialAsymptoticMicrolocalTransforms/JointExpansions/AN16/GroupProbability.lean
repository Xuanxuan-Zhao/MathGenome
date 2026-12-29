import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.GroupProbability

open MeasureTheory AN06.Groups.Haar

namespace JointExpansions.AN16

universe u

/-- Normalized Haar probability for the group and both fibers in AN16-D01-01. -/
theorem groupProbability (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [mG : MeasurableSpace G] [BorelSpace G] :
    IsProbabilityMeasure (compactHaar G) ∧
    (compactHaar G).Regular ∧ (compactHaar G).IsHaarMeasure ∧
    (∀ μ : Measure G, μ.Regular → μ.IsMulLeftInvariant → IsProbabilityMeasure μ →
      μ = compactHaar G) ∧
    (∀ a : G, MeasurePreserving (fun x => a * x) (compactHaar G) (compactHaar G)) ∧
    (∀ a : G, MeasurePreserving (fun x => x * a) (compactHaar G) (compactHaar G)) ∧
    MeasurePreserving (fun x : G => x⁻¹) (compactHaar G) (compactHaar G) := by
  have hm : mG = borel G := BorelSpace.measurable_eq
  subst mG
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  have hleft := compactHaar_leftHaar G
  obtain ⟨_, hright, hinv⟩ := compact_haar_invariance _ hleft
  refine ⟨inferInstance, inferInstance, inferInstance, ?_,
    compactHaar_measurePreserving_mul_left G, haar_measurePreserving_mul_right _ hright, hinv⟩
  intro μ hreg hmul hprob
  have hμ : D11.Ch21.isLeftHaarMeasure μ := by
    refine ⟨?_, (D11.Ch18.isRadon_iff_regular _).mpr hreg, ?_⟩
    · intro hz
      have hmass : μ Set.univ = 1 := measure_univ
      simp [hz] at hmass
    · intro a E _
      let e := Homeomorph.mulLeft a
      change μ (e.toEquiv '' E) = μ E
      rw [e.toEquiv.image_eq_preimage_symm E]
      exact measure_preimage_mul μ a⁻¹ E
  exact (unique_haar_probability G).unique ⟨hμ, measure_univ⟩ ⟨hleft, measure_univ⟩

end JointExpansions.AN16
