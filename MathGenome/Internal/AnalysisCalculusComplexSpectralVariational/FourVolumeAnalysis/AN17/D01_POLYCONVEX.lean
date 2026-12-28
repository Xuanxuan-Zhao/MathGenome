import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D01_POLYCONVEX
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D01_QC_DEF
import MathGenome.Internal.VariationalMethods.VariationalNotes.Sobolev.QuasiconvexTest
import MathGenome.Internal.VariationalMethods.VariationalNotes.Sobolev.CaratheodoryIntegrands
import MathGenome.Internal.VariationalMethods.VariationalNotes.Sobolev.Minors
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Convex.Mul

noncomputable section
open MeasureTheory Set
open VariationalNotes.Sobolev (Domain domainMeasure VectorTest extendedIntegral_eq_integral
  negativePartIntegrable_iff)
open VariationalNotes.Sobolev.Minors
open VariationalNotes.Sobolev.MinorDivergence (classicalGradient)
open VariationalNotes.Sobolev.QuasiconvexTest
namespace FourVolumeAnalysis.AN17
open PolyconvexSpecs (exampleEnergy)

variable {m n : ℕ} [NeZero m] [NeZero n]

theorem convex_isPolyconvex (f : Gradient m n → ℝ)
    (h : ConvexOn ℝ univ f) : IsPolyconvex f := by
  have H := convex_implies_polyconvex (NeZero.pos m) (NeZero.pos n)
    (fun _ _ => f) (fun _ _ => h)
  exact ⟨(continuousOn_univ.mp (h.continuousOn isOpen_univ)).measurable,
    _, H.2 0 0, H.1 0 0⟩

private theorem cube_eq (d : ℕ) :
    (unitCube d : Set (Domain d)) =
      WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin d => Ioo (0 : ℝ) 1) := by
  ext x
  simp [unitCube, Set.mem_pi]

theorem unitCube_volume (d : ℕ) : volume (unitCube d : Set (Domain d)) = 1 := by
  rw [cube_eq, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet,
    volume_pi_pi]
  simp

theorem unitCube_bounded (d : ℕ) : Bornology.IsBounded (unitCube d : Set (Domain d)) := by
  rw [cube_eq]
  apply (PiLp.antilipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).isBounded_preimage
  apply (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := fun _ => 1)).isBounded.subset
  intro x hx
  exact ⟨fun i => (hx i trivial).1.le, fun i => (hx i trivial).2.le⟩

theorem polyconvex_isQuasiconvex (f : Gradient m n → ℝ)
    (h : IsPolyconvex f) : IsQuasiconvex f := by
  obtain ⟨hm, G, hg, he⟩ := h
  refine ⟨hm, ?_⟩
  intro A φ
  have hc : Continuous f := by
    rw [funext he]
    exact (continuousOn_univ.mp (hg.continuousOn isOpen_univ)).comp continuous_allMinors
  have hi : Integrable (fun x => f (A + classicalGradient (φ : Domain n → State m) x))
      (domainMeasure (unitCube n)) :=
    memLp_one_iff_integrable.mp (continuous_memLp_on_bounded _ (unitCube_bounded n)
      (hc.comp (continuous_const.add (continuous_classicalGradient φ.contDiff))) 1)
  refine ⟨Or.inr ((negativePartIntegrable_iff hi.aemeasurable).mp hi.neg_part), ?_⟩
  refine le_trans ?_ (extendedIntegral_eq_integral hi).symm.le
  rw [EReal.coe_le_coe_iff]
  have ht := polyconvex_test _ (unitCube_bounded n) (by simp [unitCube_volume]) f G he hg A φ
  simpa [Measure.real, unitCube_volume] using ht

private def detIndex : AllIndex 2 2 :=
  ⟨⟨1, by decide⟩, (⟨id, strictMono_id⟩, ⟨id, strictMono_id⟩)⟩

private theorem example_polyconvex : IsPolyconvex exampleEnergy := by
  let L := firstMatrix (m := 2) (d := 2) (by decide) (by decide)
  let P : Coordinates 2 2 →ₗ[ℝ] ℝ :=
    { toFun := fun z => z detIndex
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let G := fun z : Coordinates 2 2 => ‖L z‖ ^ 4 + (P z - 1) ^ 2
  have h₁ : ConvexOn ℝ univ (fun A : Gradient 2 2 => ‖A‖ ^ 4) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 4
  have h₂ : ConvexOn ℝ univ (fun s : ℝ => (s - 1) ^ 2) := by
    simpa only [Pi.pow_def, Real.dist_eq, sq_abs] using
      (convexOn_univ_dist (1 : ℝ)).pow (fun _ _ => dist_nonneg) 2
  have hg : ConvexOn ℝ univ G := (h₁.comp_linearMap L).add (h₂.comp_linearMap P)
  have he : ∀ A, exampleEnergy A = G (allMinors A) := by
    intro A
    dsimp only [G, L]
    rw [matrix_recovery]
    rfl
  refine ⟨?_, G, hg, he⟩
  rw [funext he]
  exact ((continuousOn_univ.mp (hg.continuousOn isOpen_univ)).comp continuous_allMinors).measurable

private def diag (t : ℝ) : Gradient 2 2 :=
  WithLp.toLp 2 fun ij => if ij.1 = ij.2 then t else 0

private theorem example_diag (t : ℝ) :
    exampleEnergy (diag t) = 1 - 2 * t ^ 2 + 5 * t ^ 4 := by
  unfold exampleEnergy
  rw [show ‖diag t‖ ^ 4 = (‖diag t‖ ^ 2) ^ 2 by ring, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, Matrix.det_fin_two]
  simp [diag, Real.norm_eq_abs, sq_abs]
  ring

theorem quasiconvex_not_convex :
    IsQuasiconvex exampleEnergy ∧ ¬ ConvexOn ℝ univ exampleEnergy := by
  refine ⟨polyconvex_isQuasiconvex _ example_polyconvex, ?_⟩
  intro h
  have hm : (1/2 : ℝ) • diag (1/2) + (1/2 : ℝ) • diag (-(1/2)) = diag 0 := by
    ext ij
    simp [diag]
    split <;> ring
  have ht := h.2 (mem_univ (diag (1/2))) (mem_univ (diag (-(1/2))))
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [hm] at ht
  norm_num [example_diag, smul_eq_mul] at ht

end FourVolumeAnalysis.AN17
