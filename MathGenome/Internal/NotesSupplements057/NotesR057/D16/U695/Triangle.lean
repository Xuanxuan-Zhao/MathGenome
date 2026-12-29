import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D16.U695.Triangle
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartV.SchurLp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.Linarith

/-! R057-D16-695. Computation of the box convolution on translated unit intervals. -/
noncomputable section
open MeasureTheory ExpandedFA.PartV.SchurLp
open scoped ENNReal
namespace NotesR057.D16.U695
variable (K : Type*) [RCLike K]

lemma box_bounds : KernelBounds volume volume (box K) 1 1 := by
  have h : ∀ z, ‖box K z‖ₑ = ‖box ℝ z‖ₑ := by
    intro z
    by_cases hz : z.1 - z.2 ∈ Set.Icc (0 : ℝ) 1 <;> simp [box, hz]
  have hb : KernelBounds volume volume (box ℝ) 1 1 :=
    noncompact_convolution.2.2.2.2.1
  simpa only [KernelBounds, h] using hb

private lemma overlap (x a : ℝ) :
    min x (a + 1) - max (x - 1) a = 1 - |x - a - 1| := by
  rcases le_total x (a + 1) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right h, max_eq_left (by linarith), abs_of_nonneg (by linarith)]
    linarith

lemma box_image (j : ℕ) (x : ℝ) :
    Integrable (fun y => box K (x,y) * input K j y) volume ∧
    kernelValue volume (box K) (input K j) x = triangle K j x := by
  let a : ℝ := 3 * j
  have he : (fun y => box K (x,y) * input K j y) =
      (Set.Icc (x - 1) x ∩ Set.Icc a (a + 1)).indicator (fun _ => (1 : K)) := by
    funext y
    have hy : x - y ∈ Set.Icc (0 : ℝ) 1 ↔ y ∈ Set.Icc (x - 1) x := by
      simp only [Set.mem_Icc]
      constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith
    by_cases h : y ∈ Set.Icc (x - 1) x <;>
      simp [box, input, Set.indicator, hy, h, a]
  unfold kernelValue
  rw [he, Set.Icc_inter_Icc]
  constructor
  · exact (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  · rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
      RCLike.real_smul_eq_coe_mul, mul_one, max_comm]
    change RCLike.ofReal (max 0 (min x (a + 1) - max (x - 1) a)) = triangle K j x
    rw [overlap]
    rfl

lemma triangle_support (j : ℕ) :
    Function.support (triangle K j) ⊆ Set.Icc (3 * (j : ℝ)) (3 * j + 2) := by
  intro x hx
  have h : 0 < 1 - |x - 3 * (j : ℝ) - 1| := by
    by_contra! h
    exact hx (by simp [triangle, max_eq_left h])
  have ha := abs_lt.mp (show |x - 3 * (j : ℝ) - 1| < 1 by linarith)
  constructor <;> linarith [ha.1, ha.2]

lemma triangle_disjoint : Pairwise fun i j =>
    Disjoint (Function.support (triangle K i)) (Function.support (triangle K j)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun x hi hj => ?_
  obtain ⟨hi₁, hi₂⟩ := triangle_support K i hi
  obtain ⟨hj₁, hj₂⟩ := triangle_support K j hj
  rcases lt_or_gt_of_ne hij with h | h
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
    linarith
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
    linarith

lemma triangle_memLp (p : ℝ≥0∞) (j : ℕ) : MemLp (triangle K j) p volume := by
  have hc : Continuous (triangle K j) := by
    unfold triangle
    apply RCLike.continuous_ofReal.comp
    fun_prop
  exact hc.memLp_of_hasCompactSupport
    (.of_support_subset_isCompact isCompact_Icc (triangle_support K j))

lemma input_memLp (p : ℝ≥0∞) (j : ℕ) : MemLp (input K j) p volume :=
  memLp_indicator_const p measurableSet_Icc.nullMeasurableSet (1 : K)
    (.inr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))

lemma input_norm (p : ℝ≥0∞) (hp : 1 ≤ p) (ht : p ≠ ∞) (j : ℕ) :
    ‖(input_memLp K p j).toLp (input K j)‖ = 1 := by
  rw [Lp.norm_toLp, input, eLpNorm_indicator_const measurableSet_Icc.nullMeasurableSet
    (ne_of_gt (zero_lt_one.trans_le hp)) ht, Real.volume_Icc]
  simp

theorem triangle_result : TriangleSpec := by
  refine ⟨rfl, ?_⟩
  intro k _ _ _
  refine ⟨?_, box_bounds k, box_image k, ?_, triangle_disjoint k, ?_⟩
  · exact (measurable_const.indicator measurableSet_Icc).comp (measurable_fst.sub measurable_snd)
  · intro j
    exact ⟨by simp [triangle], triangle_support k j⟩
  · intro p hp ht j
    exact ⟨⟨input_memLp k p j, input_norm k p hp ht j⟩, triangle_memLp k p j⟩

end NotesR057.D16.U695
