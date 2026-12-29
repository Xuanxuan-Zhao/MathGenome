import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C04_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C04_04

open D13Unified
open scoped Matrix Matrix.Norms.Operator
namespace FourVolumes.EQ02.C04_04

theorem translate : Specs.FourVolumes.EQ02.C04_04.translate := by
  intro 𝕂 _ n I A b h
  constructor
  · obtain ⟨s, hs⟩ := I.nonempty
    obtain ⟨p, hp, _⟩ := C04_01.initialValue I A b s 0 h hs
    exact ⟨p, hp.1⟩
  intro p hp x
  constructor
  · intro hx
    refine ⟨hx.1.sub hp.1, fun t ht => ?_⟩
    simpa [Matrix.mulVec_sub] using (hx.2 t ht).sub (hp.2 t ht)
  · intro hx
    have add (z) (hz : HomogeneousSolution I A z) : LinearSolution I A b (z + p) := by
      refine ⟨hz.1.add hp.1, fun t ht => ?_⟩
      simpa [Matrix.mulVec_add, add_assoc] using (hz.2 t ht).add (hp.2 t ht)
    simpa using add (x - p) hx

theorem variation : Specs.FourVolumes.EQ02.C04_04.variation := by
  intro 𝕂 _ n I A b s ξ h hs
  obtain ⟨_, hi, hd, hc, hu, hf⟩ :=
    Ch07.VariationConstants.variation_of_constants 𝕂 n I A b s ξ hs h.2.1 h.2.2
  refine ⟨⟨⟨hc, hd⟩, hs, hi⟩, fun x hx => ?_⟩
  have eq := hu x hx.1.1.continuousOn hx.2.2 hx.1.2
  refine ⟨eq, fun X hX t ht => ?_⟩
  exact (eq ht).trans (hf X ((C04_02.fundamental_iff I A h.1 h.2.1 X).mp hX) t ht)

theorem scalarKernel : Specs.FourVolumes.EQ02.C04_04.scalarKernel := by
  intro 𝕂 _ I a hI ha r hr t ht
  let M : 𝕂 → Matrix (Fin 1) (Fin 1) 𝕂 := fun z => Matrix.of fun _ _ => z
  have hM : Continuous M := continuous_matrix fun _ _ => continuous_id
  let A := M ∘ a
  have hA : ContinuousOn A I.carrier := hM.comp_continuousOn ha
  obtain ⟨hf, hi, _⟩ := C04_02.transport I A hI hA r hr
  have hX := (C04_02.fundamental_iff I A hI hA _).mp hf
  have eq := Ch07.Liouville.det_eq_exp_trace_integral I A (fun u => evolution I A u r)
    hA hX.1.continuousOn hX.2.1 hr ht
  rw [hi, Matrix.det_one, one_mul, Matrix.det_fin_one] at eq
  simp only [Matrix.trace_fin_one] at eq
  exact eq

end FourVolumes.EQ02.C04_04
