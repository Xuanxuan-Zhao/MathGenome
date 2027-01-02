import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C04.FreeGroup
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C04.GroupCstar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.TreeBound
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

noncomputable section
namespace IndexGeometry.AN10.C04.FreeGroupExample
open MeasureTheory TreeBound.Spec Haar.Spec GroupCstar

variable [TopologicalSpace G] [DiscreteTopology G]
local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩

private lemma onSteps {E : Type} [NormedAddCommGroup E] (f : G → E) :
    IntegrableOn f (↑steps : Set G) Measure.count := by
  rw [← (steps : Set G).biUnion_of_singleton, integrableOn_finite_biUnion steps.finite_toSet]
  intro x _
  exact integrableOn_singleton (by finiteness) (by simp)

private lemma distinct : Function.Injective (fun a : Letter => FreeGroup.mk [a]) := by
  intro a b h
  simpa only [FreeGroup.toWord_mk, FreeGroup.reduce_singleton, List.cons.injEq,
    and_true] using congrArg FreeGroup.toWord h

private lemma average {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (k : ScalarLp (Measure.count : Measure G) 1) (hk : ⇑k =ᵐ[Measure.count] kernel)
    (f : G → E) :
    (∫ g, k g • f g ∂Measure.count) =
      (1 / 4 : ℂ) • ∑ a : Letter, f (FreeGroup.mk [a]) := by
  have he : (fun g => k g • f g) =ᵐ[Measure.count] (fun g => kernel g • f g) := by
    filter_upwards [hk] with g hg using by rw [hg]
  rw [integral_congr_ae he, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := (steps : Set G)) (by intro g hg; simp [kernel, show g ∉ steps from hg]),
    setIntegral_finset steps (onSteps _), Finset.smul_sum]
  unfold steps
  rw [Finset.sum_image distinct.injOn]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ha : FreeGroup.mk [a] ∈ steps := Finset.mem_image_of_mem _ (Finset.mem_univ a)
  simp [measureReal_def, kernel, ha]

private lemma full_eq (k : ScalarLp (Measure.count : Measure G) 1)
    (hk : ⇑k =ᵐ[Measure.count] kernel) : full Measure.count k = 1 := by
  let S := {r : ℝ | ∃ (X : Model G) (T : X.H →L[ℂ] X.H),
    Evaluates Measure.count X.U.val k T ∧ ‖T‖ = r}
  have hc : Fintype.card Letter = 4 := by decide
  have h1 : (1 : ℝ) ∈ S := by
    let U : Representation G ℂ := ⟨1, fun _ => continuous_of_discreteTopology⟩
    refine ⟨{ H := ℂ, U := U }, ContinuousLinearMap.id ℂ ℂ, ?_, ContinuousLinearMap.norm_id⟩
    intro x
    change (x : ℂ) = ∫ g, k g • x ∂Measure.count
    rw [average k hk (fun _ => x), Finset.sum_const, Finset.card_univ, hc]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have hu : ∀ r ∈ S, r ≤ 1 := by
    rintro _ ⟨X, T, hT, rfl⟩
    refine T.opNorm_le_bound zero_le_one fun x => ?_
    rw [hT x, average k hk (fun g => X.U.val g x), norm_smul]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
    simp only [LinearIsometryEquiv.norm_map, Finset.sum_const, Finset.card_univ, hc,
      nsmul_eq_mul]
    norm_num
    linarith
  exact le_antisymm (csSup_le ⟨1, h1⟩ hu) (le_csSup ⟨1, hu⟩ h1)

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem norms : Spec.norms := by
  intro t d
  have hi : Integrable kernel Measure.count := by
    apply (integrableOn_iff_integrable_of_support_subset
      (s := (steps : Set G)) _).mp (onSteps kernel)
    intro g hg
    by_contra h
    exact hg (if_neg (show g ∉ steps from h))
  let hm := memLp_one_iff_integrable.mpr hi
  let k := hm.toLp kernel
  have hk : ⇑k =ᵐ[Measure.count] kernel := hm.coeFn_toLp
  refine ⟨k, hk, full_eq k hk, (1 / 4 : ℂ) • adjacency, ?_, ?_⟩
  · intro x
    rw [average k hk, ContinuousLinearMap.smul_apply, adjacency, ContinuousLinearMap.sum_apply]
    rfl
  · rw [norm_smul]
    norm_num
    linarith [@TreeBound.normBound t d]

end IndexGeometry.AN10.C04.FreeGroupExample
