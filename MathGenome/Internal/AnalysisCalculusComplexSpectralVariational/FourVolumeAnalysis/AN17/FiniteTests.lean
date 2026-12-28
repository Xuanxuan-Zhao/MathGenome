import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.FiniteTests
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.CellBounds
import Mathlib.Topology.Compactness.Lindelof

open MeasureTheory Filter VariationalNotes.Sobolev
open scoped Topology
namespace FourVolumeAnalysis.AN17
variable {m n : ℕ} [NeZero m] [NeZero n] {f : Gradient m n → ℝ} {p α C : ℝ}

/-- Cover the strict epigraph in matrix-threshold space, simultaneously
handling all strict sublevels. -/
private lemma countableTests (h : CellGrowth f p α C) :
    ∃ u : ℕ → VectorTest (unitCube n) m, ∀ A b, cellValue f A < b →
      ∃ i, cellCost f A (u i) < b := by
  let U := fun φ : VectorTest (unitCube n) m =>
    {z : Gradient m n × ℝ | cellCost f z.1 φ < z.2}
  have ho : ∀ φ, IsOpen (U φ) := fun φ =>
    isOpen_lt ((cellCost_continuous h.2.2.1 φ).comp continuous_fst) continuous_snd
  obtain ⟨u, hu⟩ := (HereditarilyLindelofSpace.isLindelof (⋃ φ, U φ)).indexed_countable_subcover
    U ho (Set.Subset.refl _)
  refine ⟨u, fun A b hb => ?_⟩
  have glb : IsGLB (Set.range (cellCost f A)) (cellValue f A) :=
    ((cellBounds h).2 A).1.2
  obtain ⟨_, ⟨φ, rfl⟩, _, hφ⟩ := glb.exists_between hb
  have ht := Set.mem_iUnion.mp (hu (show (A,b) ∈ ⋃ t, U t from Set.mem_iUnion.mpr ⟨φ, hφ⟩))
  exact ht

theorem finiteTests (h : CellGrowth f p α C) (Z : Domain n → Gradient m n)
    (hZ : ContinuousOn Z (closure (unitCube n : Set (Domain n)))) (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : Finset (VectorTest (unitCube n) m)) (hs : s.Nonempty),
      0 ∈ s ∧
      let μ := domainMeasure (unitCube n)
      let g := fun x => s.inf' hs (cellCost f (Z x))
      Integrable g μ ∧ Integrable (fun x => cellValue f (Z x)) μ ∧
      (∫ x, g x ∂μ) ≤ (∫ x, cellValue f (Z x) ∂μ) + ε := by
  classical
  obtain ⟨u, hu⟩ := countableTests h
  let s := fun k : ℕ => insert 0 ((Finset.range k).image u)
  have hz (k) : 0 ∈ s k := Finset.mem_insert_self _ _
  have hs (k) : (s k).Nonempty := ⟨0, hz k⟩
  let F := fun k x => (s k).inf' (hs k) (cellCost f (Z x))
  let q := fun x => cellValue f (Z x)
  let μ := domainMeasure (unitCube n)
  have : IsProbabilityMeasure μ :=
    ⟨by rw [show μ = volume.restrict (unitCube n : Set (Domain n)) from rfl,
      Measure.restrict_apply_univ, volume_unitCube]⟩
  have hlo (k x) : q x ≤ F k x := by
    apply Finset.le_inf'
    intro φ _
    exact ((cellBounds h).2 (Z x)).1.2.1 (Set.mem_range_self φ)
  have hhi (k x) : F k x ≤ f (Z x) :=
    (Finset.inf'_le (cellCost f (Z x)) (hz k)).trans_eq (cellCost_zero f _)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun k => F k x) atTop (𝓝 (q x)) := by
    apply Eventually.of_forall
    intro x
    refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun k =>
      hb.trans_le (hlo k x), ?_⟩
    intro b hb
    obtain ⟨i, hi⟩ := hu (Z x) b hb
    filter_upwards [eventually_gt_atTop i] with k hk
    have hi' : u i ∈ s k :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk))
    exact lt_of_le_of_lt (Finset.inf'_le (cellCost f (Z x)) hi') hi
  have hm (k) : AEStronglyMeasurable (F k) μ := by
    have hc : ContinuousOn (F k) (unitCube n : Set (Domain n)) :=
      ContinuousOn.finset_inf'_apply (f := fun φ x => cellCost f (Z x) φ) (hs k)
        fun φ _ => (cellCost_continuous h.2.2.1 φ).comp_continuousOn
          (hZ.mono subset_closure)
    exact hc.aestronglyMeasurable (unitCube n).isOpen.measurableSet
  obtain ⟨M, hM⟩ := (unitCube_isBounded n).isCompact_closure.bddAbove_image
    (h.2.2.1.comp_continuousOn hZ)
  have hdom : Integrable (fun _ : Domain n => max C M) μ := integrable_const _
  have bound (g : Domain n → ℝ) (hl : ∀ x, q x ≤ g x) (hr : ∀ x, g x ≤ f (Z x)) :
      ∀ᵐ x ∂μ, ‖g x‖ ≤ max C M := by
    filter_upwards [ae_restrict_mem (μ := volume) (unitCube n).isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_le]
    have hp := mul_nonneg h.2.1.le (Real.rpow_nonneg (norm_nonneg (Z x)) p)
    have ht : -C ≤ q x := le_trans (by simpa using (sub_le_sub hp (le_refl C)))
      ((cellBounds h).2 (Z x)).2.2.1
    exact ⟨(neg_le_neg (le_max_left C M)).trans (ht.trans (hl x)),
      (hr x).trans ((hM ⟨x, subset_closure hx, rfl⟩).trans (le_max_right C M))⟩
  have hb := fun k => bound (F k) (hlo k) (hhi k)
  have hq := hdom.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hlim)
    (bound q (fun _ => le_rfl) (fun x => ((cellBounds h).2 (Z x)).2.1))
  have ht := tendsto_integral_of_dominated_convergence _ hm hdom hb hlim
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨s k, hs k, hz k, hdom.mono' (hm k) (hb k), hq, hk.le⟩

end FourVolumeAnalysis.AN17
