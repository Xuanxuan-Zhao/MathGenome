import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.MeanMinors
import MathGenome.Internal.VariationalMethods.VariationalNotes.Sobolev.QuasiconvexTest
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory VariationalNotes.Sobolev
open VariationalNotes.Sobolev.MinorDivergence VariationalNotes.Sobolev.Minors
open VariationalNotes.Sobolev.QuasiconvexTest

namespace FourVolumeAnalysis.AN17

theorem unitCube_isBounded (n : ℕ) :
    Bornology.IsBounded (unitCube n : Set (Domain n)) := by
  refine ((isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).image
    (PiLp.continuous_toLp 2 _)).isBounded.subset ?_
  intro x hx
  have h : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 := Set.mem_iInter.mp hx
  exact ⟨WithLp.ofLp x, ⟨fun i => (h i).1.le, fun i => (h i).2.le⟩, rfl⟩

theorem volume_unitCube (n : ℕ) :
    volume (unitCube n : Set (Domain n)) = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    (unitCube n).isOpen.measurableSet.nullMeasurableSet]
  have he : WithLp.toLp 2 ⁻¹' (unitCube n : Set (Domain n)) =
      Set.pi Set.univ (fun _ : Fin n => Set.Ioo (0 : ℝ) 1) := by
    ext x
    simp [unitCube, Set.mem_pi]
  rw [he, Real.volume_pi_Ioo (a := fun _ => 0) (b := fun _ => 1)]
  simp

theorem meanMinors : MeanMinorsSpec := by
  intro m n hm hn A φ
  have hb := unitCube_isBounded n
  have hv := volume_unitCube n
  have h := test_minor_average (unitCube n) hb (by rw [hv]; exact one_ne_zero) A φ
  rw [average_eq, Measure.real, Measure.restrict_apply_univ, hv] at h
  simp only [ENNReal.toReal_one, inv_one, one_smul] at h
  refine ⟨h, ?_⟩
  let g := fun x => A + classicalGradient (φ : Domain n → State m) x
  have hg : Integrable g (domainMeasure (unitCube n)) :=
    memLp_one_iff_integrable.mp (continuous_memLp_on_bounded _ hb
      (continuous_const.add (continuous_classicalGradient φ.contDiff)) 1)
  apply PiLp.ext
  intro ij
  rw [eval_integral_piLp (fun i => hg.eval_piLp i)]
  let a : AllIndex m n := ⟨⟨0, lt_min (NeZero.pos m) (NeZero.pos n)⟩, entryIndex ij⟩
  have ha := test_minor_integral (unitCube n) hb A φ a
  rw [Measure.real, Measure.restrict_apply_univ, hv, ENNReal.toReal_one, one_mul] at ha
  change (∫ x, minor (entryIndex ij) (g x) ∂domainMeasure (unitCube n)) =
    minor (entryIndex ij) A at ha
  simp only [minor_one_entry, entryIndex, singletonSelection, Prod.mk.eta] at ha
  exact ha

end FourVolumeAnalysis.AN17
