import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApApproximation
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Metrizable.Basic

/-! Appendix A, “Approximation” (paper.tex 5422–5429). -/

namespace OrdinaryV89.ApApproximation

open Filter Set MeasureTheory
open scoped ENNReal symmDiff Topology

theorem closedIndicatorApproximation : Specs.OrdinaryV89.ApApproximation.closedIndicatorApproximation := by
  intro X _ F hF hne
  refine ⟨fun m ↦ continuous_const.max
    (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt F))), ?_⟩
  intro x
  by_cases hx : x ∈ F
  · simp [hx, Metric.infDist_zero_of_mem hx]
  · have hd : 0 < Metric.infDist x F := (hF.notMem_iff_infDist_pos hne).mp hx
    obtain ⟨N, hN⟩ := exists_nat_gt ((Metric.infDist x F)⁻¹)
    rw [indicator_of_notMem hx]
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
    have hmul : 1 ≤ (n : ℝ) * Metric.infDist x F := by
      apply (div_le_iff₀ hd).mp
      rw [one_div]
      exact hN.le.trans (Nat.cast_le.mpr hn)
    exact (max_eq_left (sub_nonpos.mpr hmul)).symm

theorem continuousLpDensity : Specs.OrdinaryV89.ApApproximation.continuousLpDensity := by
  intro X 𝕜 _ _ _ _ _ μ _ p _ hp
  exact ContinuousMap.toLp_denseRange 𝕜 μ ℝ hp

theorem cylindersGenerateBorel : Specs.OrdinaryV89.ApApproximation.cylindersGenerateBorel := by
  intro ι _ X _ _ _ _
  exact generateFrom_squareCylinders.trans (BorelSpace.measurable_eq (α := ∀ i, X i))

theorem cylinderSetApproximation : Specs.OrdinaryV89.ApApproximation.cylinderSetApproximation := by
  intro ι _ X _ _ _ _ μ _ A hA ε hε
  let R := squareCylinders fun i ↦ {s : Set (X i) | MeasurableSet s}
  let B := BooleanSubalgebra.closure R
  have hR : (inferInstance : MeasurableSpace (∀ i, X i)) = MeasurableSpace.generateFrom R :=
    generateFrom_squareCylinders.symm
  have hgen : (inferInstance : MeasurableSpace (∀ i, X i)) = MeasurableSpace.generateFrom (B : Set _) := by
    refine le_antisymm (hR.le.trans (MeasurableSpace.generateFrom_mono BooleanSubalgebra.subset_closure))
      (MeasurableSpace.generateFrom_le fun S hS ↦ ?_)
    induction hS using BooleanSubalgebra.closure_bot_sup_induction with
    | mem T hT => exact hR.ge T (MeasurableSpace.measurableSet_generateFrom hT)
    | bot => exact MeasurableSet.empty
    | sup T U _ _ hT hU => exact hT.union hU
    | compl T _ hT => exact hT.compl
  have hring : IsSetRing (B : Set (Set (∀ i, X i))) := {
    empty_mem := B.bot_mem
    union_mem := by
      intro S T hS hT
      exact B.sup_mem (a := S) (b := T) hS hT
    sdiff_mem := by
      intro S T hS hT
      exact B.sdiff_mem (a := S) (b := T) hS hT }
  refine exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ) hring ?_ hgen hA hε
  refine ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr B.top_mem, ?_⟩
  simp

section ContinuousCylinders

variable {ι 𝕜 : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [RCLike 𝕜]

/-- Restriction from the full product to a finite coordinate set. -/
private def coordinateProjection (s : Finset ι) : C((∀ i, X i), (∀ i : s, X i)) :=
  ⟨s.restrict, continuous_pi fun i ↦ continuous_apply (i : ι)⟩

private def smallerProjection {s t : Finset ι} (h : s ⊆ t) :
    C((∀ i : t, X i), (∀ i : s, X i)) :=
  ⟨Finset.restrict₂ h, continuous_pi fun i ↦ continuous_apply (⟨i, h i.2⟩ : t)⟩

private def cylinderAlgebra : StarSubalgebra 𝕜 C((∀ i, X i), 𝕜) where
  carrier := {f | ∃ (s : Finset ι) (g : C((∀ i : s, X i), 𝕜)), g.comp (coordinateProjection s) = f}
  add_mem' := by
    classical
    rintro _ _ ⟨s, g, rfl⟩ ⟨t, h, rfl⟩
    refine ⟨s ∪ t, g.comp (smallerProjection Finset.subset_union_left) +
      h.comp (smallerProjection Finset.subset_union_right), ?_⟩
    rfl
  mul_mem' := by
    classical
    rintro _ _ ⟨s, g, rfl⟩ ⟨t, h, rfl⟩
    refine ⟨s ∪ t, g.comp (smallerProjection Finset.subset_union_left) *
      h.comp (smallerProjection Finset.subset_union_right), ?_⟩
    rfl
  algebraMap_mem' k := by
    refine ⟨∅, ContinuousMap.const _ k, ?_⟩
    ext x
    simp [algebraMap_apply]
  zero_mem' := ⟨∅, 0, rfl⟩
  one_mem' := ⟨∅, 1, rfl⟩
  star_mem' := by
    rintro _ ⟨s, g, rfl⟩
    exact ⟨s, star g, rfl⟩

end ContinuousCylinders

theorem cylinderLpDensity : Specs.OrdinaryV89.ApApproximation.cylinderLpDensity := by
  intro ι 𝕜 _ X _ _ _ _ _ μ _ p _ hp
  classical
  let A : StarSubalgebra 𝕜 C((∀ i, X i), 𝕜) := cylinderAlgebra
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have h : ∃ i, x i ≠ y i := by
      by_contra! heq
      exact hxy (funext heq)
    obtain ⟨i, hi⟩ := h
    let j : (↑({i} : Finset ι) : Type _) := ⟨i, Finset.mem_singleton_self i⟩
    let g : C((∀ j : ({i} : Finset ι), X j), 𝕜) :=
      ⟨fun z ↦ RCLike.ofReal (dist (z j) (x i)),
        RCLike.continuous_ofReal.comp ((continuous_apply j).dist continuous_const)⟩
    refine ⟨_, ⟨g.comp (coordinateProjection {i}), ⟨{i}, g, rfl⟩, rfl⟩, ?_⟩
    change RCLike.ofReal (dist (x i) (x i)) ≠ (RCLike.ofReal (dist (y i) (x i)) : 𝕜)
    rw [dist_self]
    exact fun heq ↦ (ne_of_gt (dist_pos.mpr hi.symm)) (RCLike.ofReal_injective heq.symm)
  have hclosure := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hdense : Dense (A : Set C((∀ i, X i), 𝕜)) := by
    apply dense_iff_closure_eq.mpr
    change (↑A.topologicalClosure : Set C((∀ i, X i), 𝕜)) = univ
    rw [hclosure]
    rfl
  let T : C((∀ i, X i), 𝕜) →L[ℝ] Lp 𝕜 p μ := ContinuousMap.toLp p μ ℝ
  have hT : DenseRange T := ContinuousMap.toLp_denseRange 𝕜 μ ℝ hp
  refine (hT.dense_image T.continuous hdense).mono ?_
  rintro u ⟨f, hf, rfl⟩
  obtain ⟨s, g, rfl⟩ := hf
  exact ⟨s, g, rfl⟩

end OrdinaryV89.ApApproximation
