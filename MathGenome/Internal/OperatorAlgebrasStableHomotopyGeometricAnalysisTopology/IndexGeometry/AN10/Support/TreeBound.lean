import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TreeBound
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Haar
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Tactic.Linarith

noncomputable section
namespace IndexGeometry.AN10.TreeBound
open Spec MeasureTheory
open scoped InnerProductSpace

private def rev : Letter ≃ Letter where
  toFun a := (a.1, !a.2)
  invFun a := (a.1, !a.2)
  left_inv a := by simp
  right_inv a := by simp

private theorem reverse_letter (a : Letter) :
    (FreeGroup.mk [a])⁻¹ = FreeGroup.mk [rev a] := by
  rw [FreeGroup.inv_mk]
  rfl

/-- Only the letter at the head can shorten the word. Every other choice
prepends its inverse, including all four choices at the empty word. -/
private theorem neighbor_word (a : Letter) (x : G) :
    ((FreeGroup.mk [a])⁻¹ * x).toWord =
      if x.toWord.head? = some a then x.toWord.tail else rev a :: x.toWord := by
  rw [reverse_letter]
  rcases a with ⟨i,b⟩
  simp only [rev, Equiv.coe_fn_mk, FreeGroup.toWord_mk_mul_eq, Bool.not_not]

-- Each letter receives √3/3, with an additional 2√3/3 for the unique
-- parent direction when the word is nonempty.
private def weight (a : Letter) (x : G) : ℝ :=
  Real.sqrt 3 / 3 + if x.toWord.head? = some a then 2 * Real.sqrt 3 / 3 else 0

private theorem total_weight (x : G) :
    ∑ a : Letter, weight a x ≤ 2 * Real.sqrt 3 := by
  unfold weight
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    show Fintype.card Letter = 4 by decide, nsmul_eq_mul]
  cases h : x.toWord.head? with
  | none => simp; linarith [Real.sqrt_nonneg 3]
  | some b => simp; linarith

private theorem young (u v : ℝ) :
    2*u*v ≤ Real.sqrt 3*u^2 + Real.sqrt 3/3*v^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt 3 by positivity)
  nlinarith only [sq_nonneg (Real.sqrt 3*u-v),
    congrArg (fun t : ℝ => t * u^2) (Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)),
    congrArg (fun t : ℝ => t * v^2) (Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))]

private theorem edge (a : Letter) (x : G) (u v : ℝ) :
    2*u*v ≤ weight a x*u^2 + weight (rev a) ((FreeGroup.mk [a])⁻¹ * x)*v^2 := by
  have h : x.toWord.head? = some a ∨
      ((FreeGroup.mk [a])⁻¹ * x).toWord.head? = some (rev a) := by
    rw [neighbor_word]
    split <;> simp_all
  unfold weight
  have hu := mul_nonneg (Real.sqrt_nonneg 3) (sq_nonneg u)
  have hv := mul_nonneg (Real.sqrt_nonneg 3) (sq_nonneg v)
  rcases h with h | h
  · rw [ite_eq_left h]
    split <;> linarith [young u v]
  · rw [ite_eq_left h]
    split <;> linarith [young v u]

variable [TopologicalSpace G] [DiscreteTopology G]
local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩

private theorem symmetric : adjacency.toLinearMap.IsSymmetric := by
  intro f g
  change ⟪adjacency f, g⟫_ℂ = ⟪f, adjacency g⟫_ℂ
  simp only [adjacency, sum_apply, sum_inner, inner_sum]
  change (∑ a, ⟪shift a f, g⟫_ℂ) = ∑ a, ⟪f, shift a g⟫_ℂ
  rw [← rev.sum_comp (fun a => ⟪f, (shift a) g⟫_ℂ)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (shift a).inner_map_map f (shift (rev a) g)]
  unfold shift
  rw [← reverse_letter, map_inv]
  exact congrArg (fun y => ⟪shift a f, y⟫_ℂ) ((shift a).apply_symm_apply g).symm

private def cost (f : H) (a : Letter) (x : G) := weight a x * ‖f x‖^2

private theorem cost_int (f : H) (a : Letter) :
    Integrable (cost f a) Measure.count := by
  have h := L2.integrable_inner (𝕜 := ℝ) f f
  simp only [real_inner_self_eq_norm_sq] at h
  refine h.bdd_mul (f := weight a) (c := Real.sqrt 3)
    (continuous_of_discreteTopology.aestronglyMeasurable) (Filter.Eventually.of_forall ?_)
  intro x
  rw [Real.norm_eq_abs, abs_le]
  unfold weight
  split <;> constructor <;> linarith [Real.sqrt_nonneg 3]

-- Integrate the two endpoint costs, translating the second back by Haar invariance.
private theorem shift_bound (f : H) (a : Letter) :
    2 * ‖⟪shift a f, f⟫_ℂ‖ ≤
      (∫ x, cost f a x ∂Measure.count) + ∫ x, cost f (rev a) x ∂Measure.count := by
  let e := MeasurableEquiv.mulLeft (FreeGroup.mk [a])⁻¹
  have mp : MeasurePreserving e Measure.count Measure.count :=
    ⟨e.measurable, D11.Ch21.HaarTranslationIntegral.map_left_translation_eq_self Measure.count
      (D11.Ch21.EuclideanDiscreteHaarExamples.count_twoSidedHaar (G := G)).1 (FreeGroup.mk [a])⁻¹⟩
  have hi : Integrable (fun x => cost f (rev a) (e x)) Measure.count :=
    (mp.integrable_comp_emb (g := cost f (rev a)) e.measurableEmbedding).mpr (cost_int f (rev a))
  have hs : ⇑(shift a f) =ᵐ[Measure.count] fun x => f (e x) :=
    Haar.leftTranslation_ae Measure.count
      (D11.Ch21.EuclideanDiscreteHaarExamples.count_twoSidedHaar (G := G)).1 2
      (FreeGroup.mk [a]) f
  rw [L2.inner_def, ← mp.integral_comp' (cost f (rev a)), ← integral_add (cost_int f a) hi]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae ((L2.integrable_inner (𝕜 := ℂ) (shift a f) f).norm.const_mul 2)
    ((cost_int f a).add hi) ?_
  filter_upwards [hs] with x hx
  simp only [hx]
  refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℂ) (f (e x)) (f x)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_comm ‖f (e x)‖, ← mul_assoc]
  exact edge a x ‖f x‖ ‖f (e x)‖

private theorem total_cost (f : H) :
    (∑ a, ∫ x, cost f a x ∂Measure.count) ≤ 2 * Real.sqrt 3 * ‖f‖^2 := by
  have hi := L2.integrable_inner (𝕜 := ℝ) f f
  simp only [real_inner_self_eq_norm_sq] at hi
  have hn := L2.inner_def (𝕜 := ℝ) f f
  simp only [real_inner_self_eq_norm_sq] at hn
  have hc : ∀ a ∈ Finset.univ, Integrable (cost f a) Measure.count := fun a _ => cost_int f a
  rw [← integral_finsetSum _ hc, hn, ← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ hc) (hi.const_mul _)
  intro x
  simp only [cost, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (total_weight x) (sq_nonneg _)

private theorem quadratic (f : H) :
    ‖⟪adjacency f, f⟫_ℂ‖ ≤ 2 * Real.sqrt 3 * ‖f‖^2 := by
  simp only [adjacency, sum_apply, sum_inner]
  change ‖∑ a, ⟪shift a f, f⟫_ℂ‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => shift_bound f a)
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    rev.sum_comp (fun a => ∫ x, cost f a x ∂Measure.count)] at h
  linarith [total_cost f]

end IndexGeometry.AN10.TreeBound

namespace IndexGeometry.AN10.TreeBound
open Spec
open scoped InnerProductSpace

theorem normBound : Spec.normBound := by
  intro t d
  rw [adjacency.norm_eq_iSup_rayleighQuotient symmetric]
  refine ciSup_le fun f => ?_
  rw [ContinuousLinearMap.rayleighQuotient, abs_div, abs_sq]
  by_cases h : f = 0
  · rw [h, norm_zero]
    norm_num
  rw [div_le_iff₀ (by positivity : 0 < ‖f‖^2)]
  exact (Complex.abs_re_le_norm _).trans (quadratic f)

end IndexGeometry.AN10.TreeBound
