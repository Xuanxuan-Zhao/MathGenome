import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.WeilLift
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.WeilTest
import Mathlib.Topology.UrysohnsLemma

open Set Function MeasureTheory
open scoped CompactlySupported Manifold ContDiff Topology BigOperators

namespace GeoEleven.C06.WeilLift

open Specs.GeoEleven.C06.WeilLift
open Specs.GeoEleven.C06.WeilTest

section Topological

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G]
  {H : Subgroup G} [MeasurableSpace H] [BorelSpace H] {μ : Measure H} [μ.IsHaarMeasure]
  {T : C_c(G, ℝ) →ₗ[ℝ] C_c(G ⧸ H, ℝ)}

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [BorelSpace H]
  [μ.IsHaarMeasure] in
private theorem average_nonneg (hT : IsFiberAverage μ T) {b : C_c(G, ℝ)}
    (hb : 0 ≤ b) (x : G ⧸ H) : 0 ≤ T b x := by
  induction x using QuotientGroup.induction_on with
  | _ g =>
    rw [hT.1]
    exact integral_nonneg fun h => CompactlySupportedContinuousMap.le_def.mp hb _

private theorem exists_positive_average_at (hH : IsClosed (H : Set G))
    (hT : IsFiberAverage μ T) (x : G ⧸ H) :
    ∃ b : C_c(G, ℝ), 0 ≤ b ∧ 0 < T b x := by
  induction x using QuotientGroup.induction_on with
  | _ g =>
    obtain ⟨u, hu, hu_nonneg, hu_g⟩ := exists_continuous_nonneg_pos (X := G) g
    let b : C_c(G, ℝ) := ⟨u, hu⟩
    refine ⟨b, CompactlySupportedContinuousMap.le_def.mpr hu_nonneg, ?_⟩
    rw [hT.1]
    have hcont : Continuous (fun h : H => b (g * (h : G))) :=
      b.continuous.comp (continuous_const.mul continuous_subtype_val)
    have hs := WeilTest.uniformFiberSupport H b id ({g} : Set G) hH isCompact_singleton
      continuous_id.continuousOn
    have hc : HasCompactSupport (fun h : H => b (g * (h : G))) :=
      hs.1.of_isClosed_subset isClosed_closure (hs.2 g (mem_singleton g))
    apply hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hc (fun h => hu_nonneg _)
      (x := (1 : H))
    simpa [b] using hu_g

private theorem exists_positive_average_on (hH : IsClosed (H : Set G))
    (hT : IsFiberAverage μ T) {K : Set (G ⧸ H)} (hK : IsCompact K) :
    ∃ b : C_c(G, ℝ), 0 ≤ b ∧ ∀ x ∈ K, 0 < T b x := by
  classical
  choose b hb hb_pos using exists_positive_average_at hH hT
  let U (x : G ⧸ H) : Set (G ⧸ H) := {y | 0 < T (b x) y}
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U
    (fun x => isOpen_lt continuous_const (T (b x)).continuous)
    (fun x _ => mem_iUnion.mpr ⟨x, hb_pos x⟩)
  refine ⟨∑ x ∈ s, b x, Finset.sum_nonneg (fun x _ => hb x), ?_⟩
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (hs hy)
  rw [map_sum, CompactlySupportedContinuousMap.sum_apply]
  exact lt_of_lt_of_le hxy (Finset.single_le_sum
    (fun z _ => average_nonneg hT (hb z) y) hx)

theorem weilTest_positiveLifts : weilTest_positiveLiftsType := by
  intro G _ _ _ _ _ H _ _ μ _ hH T hT φ
  obtain ⟨b, hb, hb_pos⟩ := exists_positive_average_on hH hT φ.hasCompactSupport'
  let q : G ⧸ H → ℝ := fun x => φ x / T b x
  have hq : Continuous q := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ tsupport (φ : G ⧸ H → ℝ)
    · exact φ.continuous.continuousAt.div (T b).continuous.continuousAt (hb_pos x hx).ne'
    · apply (continuousAt_const : ContinuousAt (fun _ : G ⧸ H => (0 : ℝ)) x).congr
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      have hφy : φ y = 0 := notMem_support.mp fun hn => hy (subset_closure hn)
      simp [q, hφy]
  let f : C_c(G, ℝ) :=
    ⟨⟨fun g => q (g : G ⧸ H) * b g,
      (hq.comp QuotientGroup.continuous_mk).mul b.continuous⟩, b.hasCompactSupport.mul_left⟩
  refine ⟨f, ?_, ?_⟩
  · ext x
    induction x using QuotientGroup.induction_on with
    | _ g =>
      rw [hT.1]
      change (∫ h : H, q ((g * (h : G) : G) : G ⧸ H) * b (g * (h : G)) ∂μ) =
        φ (g : G ⧸ H)
      have hcoset (h : H) : ((g * (h : G) : G) : G ⧸ H) = (g : G ⧸ H) :=
        QuotientGroup.mk_mul_of_mem g h.property
      simp only [hcoset, integral_const_mul, ← hT.1]
      by_cases hg : (g : G ⧸ H) ∈ tsupport (φ : G ⧸ H → ℝ)
      · exact div_mul_cancel₀ _ (hb_pos _ hg).ne'
      · have hφg : φ (g : G ⧸ H) = 0 := notMem_support.mp fun hn => hg (subset_closure hn)
        simp [q, hφg]
  · intro hφ
    apply CompactlySupportedContinuousMap.le_def.mpr
    intro g
    exact mul_nonneg (div_nonneg (CompactlySupportedContinuousMap.le_def.mp hφ _)
      (average_nonneg hT hb _)) (CompactlySupportedContinuousMap.le_def.mp hb _)

end Topological

theorem weilTest_positiveLiftsLie : weilTest_positiveLiftsLieType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H μ hH hμ T hT
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓘(ℝ, E)) (n := ∞)
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let : SecondCountableTopology H :=
    hH.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  let : μ.IsHaarMeasure := (HaarProbability.isLeftHaarMeasure_iff_isHaarMeasure μ).mp hμ
  exact weilTest_positiveLifts H μ hH T hT

end GeoEleven.C06.WeilLift
