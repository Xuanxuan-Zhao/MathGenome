import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GCountingKernel
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OpenBallVolumes

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace A056
universe u

theorem poisson_boolean_coverage {d : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {γ : ℝ≥0} {η : Ω → PointConfig d} (h : IsHomogeneousPoisson P γ η)
    (r : ℝ≥0) :
      let p : ℝ≥0∞ := 1 - ENNReal.ofReal (Real.exp (-((γ : ℝ) * (ω d).toReal * (r : ℝ)^d)))
      (∀ x : E d, P {w | x ∈ booleanCoverage (η w) r} = p) ∧
      (∀ W : Set (E d), MeasurableSet W → Bornology.IsBounded W →
        (∫⁻ w, euclideanVolume d (W ∩ booleanCoverage (η w) r) ∂P) =
          euclideanVolume d W * p) := by
  intro p
  have : IsProbabilityMeasure P := h.2.1
  have point (x : E d) : P {w | x ∈ booleanCoverage (η w) r} = p := by
    let B := Metric.closedBall x (r : ℝ)
    have law := h.2.2.2.1 B measurableSet_closedBall Metric.isBounded_closedBall
    have vol : euclideanVolume d B = ω d * ENNReal.ofReal (r : ℝ) ^ d := by
      rw [← lebesgueVolume_apply]
      exact lebesgueVolume_closedBall x r.property
    have event : {w | x ∈ booleanCoverage (η w) r} =
        (fun w => pointCount (η w) B) ⁻¹' ({0} : Set ℕ)ᶜ := by
      ext w
      simp only [Set.mem_ofPred_eq, mem_booleanCoverage_iff, Set.mem_preimage,
        Set.mem_compl_iff, Set.mem_singleton_iff, B]
      omega
    rw [event, ← Measure.map_apply_of_aemeasurable law.aemeasurable
      (measurableSet_singleton 0).compl, law.map_eq,
      prob_compl_eq_one_sub (measurableSet_singleton 0), poissonMeasure_singleton, vol]
    simp [p, ENNReal.coe_toNNReal_eq_toReal, mul_assoc]
  refine ⟨point, ?_⟩
  intro W hW _
  let S := {z : Ω × E d | z.2 ∈ booleanCoverage (η z.1) r}
  have hs : MeasurableSet S :=
    (measurableSet_booleanCoverage r).preimage
      ((h.2.2.1.comp measurable_fst).prodMk measurable_snd)
  calc
    _ = P.prod ((euclideanVolume d).restrict W) S := by
      rw [Measure.prod_apply hs]
      apply lintegral_congr
      intro w
      rw [Measure.restrict_apply' hW, Set.inter_comm W]
      rfl
    _ = ∫⁻ _x in W, p ∂euclideanVolume d := by
      rw [Measure.prod_apply_symm hs]
      exact lintegral_congr point
    _ = _ := by rw [setLIntegral_const, mul_comm]

end A056
