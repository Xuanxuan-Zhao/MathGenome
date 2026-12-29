import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P106.U014.NullExample
import MathGenome.Internal.RealAnalysis.D11.Ch03.PositiveOuterNonmeasurable

open MeasureTheory Set

namespace NotesR057.P106.U014

/-- R057-P1-06-014. Place a nonmeasurable real set on the first axis. -/
theorem nullExample : Specs.NotesR057.P106.U014.nullExample := by
  obtain ⟨V, _, hV⟩ :=
    D11.Ch03.PositiveOuterNonmeasurable.positive_set_nonmeasurable_subset
      (Icc 0 1) (by simp [Real.volume_Icc])
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun x => x • EuclideanSpace.single 0 1
  have hf : Continuous f := continuous_id.smul continuous_const
  have hleft : Function.LeftInverse (fun y : EuclideanSpace ℝ (Fin 2) => y 0) f := by
    intro x
    simp [f, EuclideanSpace.single, PiLp.smul_apply]
  let K := LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2))
  have hK : K ≠ ⊤ := by
    intro h
    have he : EuclideanSpace.single 1 (1 : ℝ) ∈ K := h.symm ▸ Submodule.mem_top
    change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 0 at he
    simp [EuclideanSpace.single] at he
  have hnull : volume (f '' V) = 0 := by
    apply measure_mono_null _ (Measure.addHaar_submodule volume K hK)
    rintro _ ⟨x, _, rfl⟩
    change f x 1 = 0
    simp [f, EuclideanSpace.single, PiLp.smul_apply]
  refine ⟨f '' V, NullMeasurableSet.of_null hnull, ?_, hnull,
    Measure.restrict_eq_zero.mpr hnull⟩
  intro h
  have hpre := hf.measurable h
  rw [Set.preimage_image_eq _ hleft.injective] at hpre
  exact hV hpre.nullMeasurableSet

end NotesR057.P106.U014
