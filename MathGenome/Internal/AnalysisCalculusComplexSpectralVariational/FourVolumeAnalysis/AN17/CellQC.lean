import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CellQC
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.SmoothRecovery
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D01_QC_DEF
import MathGenome.Internal.VariationalMethods.VariationalNotes.Sobolev.CaratheodoryIntegrands

open MeasureTheory VariationalNotes.Sobolev
open VariationalNotes.Sobolev.MinorDivergence (classicalGradient)

namespace FourVolumeAnalysis.AN17

variable {m n : ℕ} [NeZero m] [NeZero n] {f : Gradient m n → ℝ} {p α C : ℝ}

omit [NeZero m] [NeZero n] in
private lemma gradient_test_add (ψ ξ : CellGrid.Test m n) (x : Domain n) :
    classicalGradient (ψ + ξ : CellGrid.Test m n) x =
      classicalGradient ψ x + classicalGradient ξ x := by
  ext ij
  have hd (φ : CellGrid.Test m n) : DifferentiableAt ℝ (fun y => φ y ij.1) x :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => ℝ) ij.1).differentiableAt.comp _
      (φ.contDiff.differentiable (by simp) _)
  exact DFunLike.congr_fun (fderiv_fun_add (hd ψ) (hd ξ)) (P102.U4.coordinateVector n ij.2)

theorem cellValue_integrable (h : CellGrowth f p α C) (A : Gradient m n)
    (ψ : CellGrid.Test m n) :
    Integrable (fun x => cellValue f (A + classicalGradient ψ x))
      (domainMeasure (unitCube n)) := by
  obtain ⟨_, _, _, hi, _⟩ := smoothRecovery h A ψ 1 one_pos
  exact hi

theorem cellQC (h : CellGrowth f p α C) : IsQuasiconvex (cellValue f) := by
  refine ⟨(cellBounds h).1.measurable, ?_⟩
  intro A ψ
  have hi := cellValue_integrable h A ψ
  refine ⟨Or.inr ((negativePartIntegrable_iff hi.aestronglyMeasurable.aemeasurable).mp
    hi.neg_part), ?_⟩
  change (cellValue f A : EReal) ≤ extendedIntegral (domainMeasure (unitCube n))
    (fun x => cellValue f (A + classicalGradient ψ x))
  rw [extendedIntegral_eq_integral hi, EReal.coe_le_coe_iff]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨ξ, _, _, _, hξ⟩ := smoothRecovery h A ψ ε hε
  have lower : cellValue f A ≤ CellSpecs.cost f A (ψ + ξ) :=
    ((cellBounds h).2 A).1.2.1 ⟨ψ + ξ, rfl⟩
  simp only [CellSpecs.cost, gradient_test_add, ← add_assoc] at lower
  exact lower.trans hξ

end FourVolumeAnalysis.AN17
