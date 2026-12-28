import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CellBounds
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.CellValue
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.MeanMinors
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter VariationalNotes.Sobolev
open VariationalNotes.Sobolev.MinorDivergence VariationalNotes.Sobolev.QuasiconvexTest
open scoped Topology
namespace FourVolumeAnalysis.AN17
variable {m n : ℕ} [NeZero m] [NeZero n] {f : Gradient m n → ℝ} {p α C : ℝ}

private theorem cubeProbability (n : ℕ) : IsProbabilityMeasure (domainMeasure (unitCube n)) :=
  ⟨by rw [domainMeasure, Measure.restrict_apply_univ, volume_unitCube]⟩

theorem cellCost_continuous (hf : Continuous f) (φ : VectorTest (unitCube n) m) :
    Continuous (fun A => cellCost f A φ) := by
  let := cubeProbability n
  let g := classicalGradient (φ : Domain n → State m)
  have hg : Continuous g := continuous_classicalGradient φ.contDiff
  have h : Continuous (fun z : Gradient m n × Domain n => f (z.1 + g z.2)) :=
    hf.comp (continuous_fst.add (hg.comp continuous_snd))
  rw [continuous_iff_continuousAt]
  intro A
  obtain ⟨K, hk, ha⟩ := exists_compact_mem_nhds A
  obtain ⟨M, hM⟩ := (hk.prod (unitCube_isBounded n).isCompact_closure).bddAbove_image
    h.norm.continuousOn
  apply continuousAt_of_dominated (F := fun B x => f (B + g x))
    (μ := domainMeasure (unitCube n)) (bound := fun _ => M)
  · exact Eventually.of_forall fun B => (hf.comp (continuous_const.add hg)).aestronglyMeasurable
  · filter_upwards [ha] with B hb
    filter_upwards [ae_restrict_mem (unitCube n).isOpen.measurableSet] with x hx
    exact hM (Set.mem_image_of_mem _ (Set.mk_mem_prod hb (subset_closure hx)))
  · exact integrable_const _
  · exact Eventually.of_forall fun x => (hf.comp (continuous_id.add continuous_const)).continuousAt

omit [NeZero n] in
private theorem cubeIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Domain n → E} (hg : Continuous g) : Integrable g (domainMeasure (unitCube n)) :=
  memLp_one_iff_integrable.mp (continuous_memLp_on_bounded _ (unitCube_isBounded n) hg 1)

theorem cellCost_lower (h : CellGrowth f p α C) (A : Gradient m n)
    (φ : VectorTest (unitCube n) m) : α * ‖A‖ ^ p - C ≤ cellCost f A φ := by
  let := cubeProbability n
  let μ := domainMeasure (unitCube n)
  let g := fun x => A + classicalGradient (φ : Domain n → State m) x
  have hg : Continuous g := continuous_const.add (continuous_classicalGradient φ.contDiff)
  have hp : 0 ≤ p := zero_le_one.trans h.1.le
  have hc : Continuous (fun t : ℝ => t ^ p) :=
    continuous_id.rpow_const (fun _ => Or.inr hp)
  have hi : Integrable (fun x => ‖g x‖ ^ p) μ := cubeIntegrable (hc.comp hg.norm)
  have hj : (∫ x, ‖g x‖ ∂μ) ^ p ≤ ∫ x, ‖g x‖ ^ p ∂μ :=
    (convexOn_rpow h.1.le).map_integral_le hc.continuousOn isClosed_Ici
      (Eventually.of_forall fun x => norm_nonneg (g x)) (cubeIntegrable hg.norm) hi
  have hm : (∫ x, g x ∂μ) = A := (meanMinors A φ).2
  have hn : ‖A‖ ≤ ∫ x, ‖g x‖ ∂μ := hm ▸ norm_integral_le_integral_norm (μ := μ) g
  have hl := (Real.rpow_le_rpow (norm_nonneg A) hn hp).trans hj
  calc
    _ ≤ α * (∫ x, ‖g x‖ ^ p ∂μ) - C :=
      sub_le_sub (mul_le_mul_of_nonneg_left hl h.2.1.le) le_rfl
    _ = ∫ x, α * ‖g x‖ ^ p - C ∂μ := by
      rw [integral_sub (hi.const_mul α) (integrable_const C), integral_const_mul]
      simp [μ]
    _ ≤ ∫ x, f (g x) ∂μ := integral_mono ((hi.const_mul α).sub (integrable_const C))
      (cubeIntegrable (h.2.2.1.comp hg)) (fun x => (h.2.2.2 (g x)).1)

theorem cellCost_zero (f : Gradient m n → ℝ) (A : Gradient m n) :
    cellCost f A 0 = f A := by
  let := cubeProbability n
  have hz : classicalGradient ((0 : VectorTest (unitCube n) m) : Domain n → State m) =
      (0 : Domain n → Gradient m n) := by
    funext x
    apply PiLp.ext
    intro i
    simp [classicalGradient]
  simp only [cellCost, CellSpecs.cost, hz]
  simp

theorem cellBounds (h : CellGrowth f p α C) :
    UpperSemicontinuous (cellValue f) ∧
    ∀ A, HasFiniteCellValue f A ∧ cellValue f A ≤ f A ∧
      α * ‖A‖ ^ p - C ≤ cellValue f A ∧
      cellValue f A ≤ C * (1 + ‖A‖ ^ p) := by
  have hl (A : Gradient m n) :
      α * ‖A‖ ^ p - C ∈ lowerBounds (Set.range (cellCost f A)) := by
    rintro _ ⟨φ, rfl⟩
    exact cellCost_lower h A φ
  have hb (A : Gradient m n) : BddBelow (Set.range (cellCost f A)) := ⟨_, hl A⟩
  constructor
  · exact upperSemicontinuous_ciInf (f := fun φ A => cellCost f A φ) hb
      (fun φ => (cellCost_continuous h.2.2.1 φ).upperSemicontinuous)
  intro A
  have glb : IsGLB (Set.range (cellCost f A)) (cellValue f A) :=
    isGLB_csInf (Set.range_nonempty _) (hb A)
  have hu : cellValue f A ≤ f A := glb.1 ⟨0, cellCost_zero f A⟩
  refine ⟨⟨?_, glb⟩, hu, glb.2 (hl A), hu.trans (h.2.2.2 A).2⟩
  intro φ
  exact cubeIntegrable (h.2.2.1.comp
    (continuous_const.add (continuous_classicalGradient φ.contDiff)))

end FourVolumeAnalysis.AN17
