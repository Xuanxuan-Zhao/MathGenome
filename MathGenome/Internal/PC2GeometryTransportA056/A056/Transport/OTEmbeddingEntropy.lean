import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEmbeddingEntropy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTRelativeEntropy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTClosedEmbedding

open MeasureTheory Filter
noncomputable section
namespace A056.OT

theorem relativeEntropy_map_isometry : Spec.relativeEntropy_map_isometry := by
  intro X Z _ _ _ _ _ _ _ _ i hi μ m
  have e := hi.isClosedEmbedding.measurableEmbedding
  by_cases ha : μ.toMeasure ≪ m.toMeasure
  · obtain ⟨g, mg, hg⟩ := e.exists_measurable_extend (measurable_id : Measurable (id : X → X))
      (fun _ => μ.nonempty)
    have left : Function.LeftInverse g i := fun x => congrFun hg x
    let u := entropyDensity μ m.toMeasure
    obtain ⟨hu, hn, he⟩ := OTEntropy.densityLaw μ m.toMeasure ha
    let v := u ∘ g
    have hv : Measurable v := hu.comp mg
    have hvu (x : X) : v (i x) = u x := congrArg u (left x)
    have hd : (m.map i).toMeasure.withDensity (fun z => ENNReal.ofReal (v z)) =
        (μ.map i).toMeasure := by
      ext s hs
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        withDensity_apply _ hs, setLIntegral_map hs hv.ennreal_ofReal e.measurable,
        e.map_apply, ← he, withDensity_apply _ (e.measurable hs)]
      simp only [hvu, u]
    rw [relativeEntropy_density _ _ hv.aemeasurable (Eventually.of_forall fun z => hn (g z)) hd,
      relativeEntropy_density μ m hu.aemeasurable (Eventually.of_forall hn) he,
      ProbabilityMeasure.toMeasure_map,
      integral_map (f := fun z => ↑(v z * Real.log (v z))) e.measurable.aemeasurable
        (hv.mul hv.log).coe_real_ereal.aemeasurable]
    congr 1
    funext x
    simp only [Function.comp_apply, hvu, u]
  · have hmap : ¬ (μ.map i).toMeasure ≪ (m.map i).toMeasure := by
      intro h
      apply ha
      apply Measure.AbsolutelyContinuous.mk
      intro s hs hzero
      have him := e.measurableSet_image.mpr hs
      have eq (ρ : ProbabilityMeasure X) : (ρ.map i).toMeasure (i '' s) = ρ.toMeasure s := by
        rw [ProbabilityMeasure.map_apply' ρ e.measurable.aemeasurable him,
          Set.preimage_image_eq _ e.injective]
      rw [← eq μ]
      exact h ((eq m).trans hzero)
    simp only [relativeEntropy, entropyAgainst, ite_eq_right ha, ite_eq_right hmap]

theorem entropyGeodesicEmbedding : Spec.entropyGeodesicEmbedding := by
  intro X Z _ _ _ _ _ _ _ _ i hi m
  have : Nonempty X := m.nonempty
  have : Nonempty Z := (m.map i).nonempty
  obtain ⟨_, _, F, hF, _, _, hd, _⟩ := wpEmbedding hi 2 (by norm_num)
  refine ⟨F, hF, hd, fun γ K => ⟨fun s t => ?_, fun t => ?_⟩⟩
  · rw [hd, hd]
  · simp only [hd, hF, relativeEntropy_map_isometry hi]

end A056.OT
