import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.UnitVolume
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.DyadicIntervals
import Mathlib.Tactic.Ring
open MeasureTheory Set Function Filter Topology
open scoped unitInterval ENNReal
noncomputable section
namespace JointAnalysis.AN03.DyadicIntervals
open UnitVolume
universe u
def J := Specs.JointAnalysis.AN03.DyadicIntervals.JValue
def step {E : Type u} [NormedAddCommGroup E] := @Specs.JointAnalysis.AN03.DyadicIntervals.stepValue E _

theorem measurable_J (k : ℕ) : MeasurableSet (J k) :=
  extends_borel.1 _ (measurableSet_Ioc.preimage measurable_subtype_coe)

private theorem ordered {i j : ℕ} (h : i < j) : Disjoint (J i) (J j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  exact (not_lt_of_ge (hj.2.trans (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (Nat.succ_le_of_lt h)))) hi.1

theorem disjoint_J : Pairwise (Disjoint on J) := by
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim ordered (fun h => (ordered h).symm)

theorem volume_J (k : ℕ) : lebesgueVolume (J k) =
    ENNReal.ofReal ((1/2 : ℝ)^(k+1)) := by
  rw [(extends_borel.2 (J k)).1, (extends_borel.2 (J k)).2]
  change (volume : Measure ℝ) ((Subtype.val : I → ℝ) '' ((Subtype.val : I → ℝ) ⁻¹' Ioc ((1/2:ℝ)^(k+1)) ((1/2:ℝ)^k))) = _
  rw [image_preimage_eq_of_subset, Real.volume_Ioc]
  · congr 1
    rw [pow_succ]
    ring
  · intro x hx
    exact ⟨⟨x, (show (0:ℝ) < (1/2:ℝ)^(k+1) by positivity).le.trans hx.1.le,
      hx.2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩, rfl⟩

theorem union_J : (⋃ k, J k) = {x : Completed | 0 < (x : I).val} := by
  classical
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨k,hk⟩
    exact lt_trans (by positivity : (0:ℝ) < (1/2:ℝ)^(k+1)) hk.1
  · intro hx
    have h := exists_pow_lt_of_lt_one (show 0 < (x : I).val from hx)
      (by norm_num : (1/2:ℝ) < 1)
    have hs := Nat.find_spec h
    cases he : Nat.find h with
    | zero =>
      rw [he, pow_zero] at hs
      exact absurd hs (not_lt.mpr (x : I).property.2)
    | succ k =>
      rw [he] at hs
      exact ⟨k, hs, le_of_not_gt (Nat.find_min h (m := k) (by rw [he]; exact Nat.lt_succ_self _))⟩

section
variable {F : Type u} [NormedAddCommGroup F] (v : ℕ → F)

private theorem off (x : Completed) (hx : x ∉ ⋃ k, J k) : step v x = 0 := by
  change (∑' i, (J i).indicator (fun _ => v i) x) = 0
  have h : ∀ k, x ∉ J k := fun k h => hx (mem_iUnion.mpr ⟨k,h⟩)
  simp [h]

theorem step_mem {k : ℕ} {x : Completed} (hx : x ∈ J k) : step v x = v k := by
  change (∑' i, (J i).indicator (fun _ => v i) x) = _
  rw [tsum_eq_single k, indicator_of_mem hx]
  intro i hi
  exact indicator_of_notMem (fun h => Set.disjoint_left.mp (disjoint_J hi) h hx) _

theorem step_zero : step v (0 : I) = 0 := by
  apply off
  rw [union_J]
  exact lt_irrefl (0 : ℝ)

theorem stronglyMeasurable_step : StronglyMeasurable (step v) := by
  let g : ℕ → Completed → F := fun k => (J k).indicator (fun _ => v k)
  refine stronglyMeasurable_of_tendsto atTop (f := fun n x => ∑ k ∈ Finset.range n, g k x)
    (fun n => Finset.stronglyMeasurable_fun_sum _ fun k _ =>
      stronglyMeasurable_const.indicator (measurable_J k)) (tendsto_pi_nhds.mpr ?_)
  intro x
  have hs : Summable (fun k => g k x) := by
    by_cases h : x ∈ ⋃ k, J k
    · obtain ⟨k,hk⟩ := mem_iUnion.mp h
      exact (hasSum_single (f := fun i => g i x) k fun i hi =>
        indicator_of_notMem (fun h => Set.disjoint_left.mp (disjoint_J hi) h hk) _).summable
    · have hn : ∀ i, x ∉ J i := fun i hi => h (mem_iUnion.mpr ⟨i,hi⟩)
      simp [g, hn]
  exact hs.hasSum.tendsto_sum_nat

theorem norm_integral {A : Set Completed} (_hA : MeasurableSet A) :
    (∫⁻ x in A, ‖step v x‖ₑ ∂lebesgueVolume) =
      ∑' k, lebesgueVolume (A ∩ J k) * ‖v k‖ₑ := by
  let g := fun x => ‖step v x‖ₑ
  have he : (⋃ k, J k).indicator g = g := by
    apply indicator_eq_self.mpr
    intro x hx
    by_contra hn
    exact hx (by simp [g, off v x hn])
  change (∫⁻ x, g x ∂lebesgueVolume.restrict A) = _
  have hi := lintegral_indicator (μ := lebesgueVolume.restrict A) (f := g) (MeasurableSet.iUnion measurable_J)
  rw [he] at hi
  rw [hi, lintegral_iUnion measurable_J disjoint_J]
  refine tsum_congr fun k => ?_
  rw [setLIntegral_congr_fun (measurable_J k) (g := fun _ => ‖v k‖ₑ)
    (fun x hx => by simp [g, step_mem v hx]), setLIntegral_const,
    Measure.restrict_apply (measurable_J k), inter_comm, mul_comm]

end

theorem scalar_integral {𝕜 : Type} [RCLike 𝕜] {F : Type u} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (v : ℕ → F)
    (L : F →L[𝕜] 𝕜) {A : Set Completed} (_hA : MeasurableSet A)
    (hi : IntegrableOn (fun x => L (step v x)) A lebesgueVolume) :
    HasSum (fun k => (lebesgueVolume (A ∩ J k)).toReal • L (v k))
      (∫ x in A, L (step v x) ∂lebesgueVolume) := by
  have h := hasSum_integral_iUnion measurable_J disjoint_J
    (show Integrable (fun x => L (step v x)) (lebesgueVolume.restrict A) from hi).integrableOn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [off v x hx, map_zero])] at h
  refine h.congr_fun fun k => ?_
  rw [setIntegral_congr_fun (measurable_J k) (g := fun _ => L (v k))
    (fun x hx => by rw [step_mem v hx]), setIntegral_const, Measure.real,
    Measure.restrict_apply (measurable_J k), inter_comm]
end JointAnalysis.AN03.DyadicIntervals
