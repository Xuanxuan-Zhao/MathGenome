import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.WindowConvergence
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CompactTests
import Mathlib.MeasureTheory.Measure.Prokhorov

open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace ComplexShiftLimits.WindowConvergence

private theorem map_map_of_continuous {X Y Z : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (law : ProbabilityMeasure X) {f : X → Y} {g : Y → Z}
    (hf : Continuous f) (hg : Continuous g) :
    (law.map f).map g = law.map (g ∘ f) :=
  Subtype.ext (Measure.map_map hg.measurable hf.measurable)

private theorem tight_of_tendsto {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {laws : ℕ → ProbabilityMeasure X} {limit : ProbabilityMeasure X}
    (h : Tendsto laws atTop (𝓝 limit)) :
    IsTightMeasureSet
      {((law : ProbabilityMeasure X) : Measure X) | law ∈ insert limit (range laws)} := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  exact isTightMeasureSet_of_isCompact_closure h.isCompact_insert_range.closure

/-- Summable coordinate bounds give one compact product for the entire family. -/
private theorem compact_product_of_tight_coordinates
    {ι : Type*} [Countable ι] {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] [∀ i, PolishSpace (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (S : Set (ProbabilityMeasure (∀ i, E i))) (a : ∀ i, E i)
    (tight : ∀ i, IsTightMeasureSet
      {(law.map (fun x : ∀ j, E j => x i) : Measure (E i)) | law ∈ S})
    (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∃ K : ∀ i, Set (E i), (∀ i, IsCompact (K i)) ∧ (∀ i, a i ∈ K i) ∧
      ∀ law ∈ S, (law : Measure (∀ i, E i)) (Set.pi univ K)ᶜ ≤ δ := by
  obtain ⟨tol, htol, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hδ.ne' ι
  choose L hL hbound using fun i =>
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (tight i) (tol i) (htol i)
  let K (i : ι) := insert (a i) (L i)
  have hK i : IsCompact (K i) := (hL i).insert (a i)
  refine ⟨K, hK, fun i => mem_insert _ _, fun law hlaw => ?_⟩
  have hesc i :
      (law : Measure (∀ i, E i)) ((fun x => x i) ⁻¹' (K i)ᶜ) ≤ tol i := by
    rw [← Measure.map_apply (measurable_pi_apply i) (hK i).isClosed.measurableSet.compl]
    exact (measure_mono (compl_subset_compl.mpr (subset_insert _ _))).trans
      (hbound i _ ⟨law, hlaw, rfl⟩)
  have hcompl : (Set.pi univ K)ᶜ = ⋃ i, (fun x : ∀ j, E j => x i) ⁻¹' (K i)ᶜ := by
    ext x
    simp [Set.mem_pi]
  rw [hcompl]
  exact ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hesc)).trans hsum.le

theorem weakConverges_product_iff : WindowConvergenceSpec.productStatement := by
  classical
  intro ι _ E _ _ _ _ laws limit
  constructor
  · intro h H
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous laws limit h
      (Finset.continuous_restrict H)
  · intro h
    let S := insert limit (range laws)
    have hlaws n : laws n ∈ S := mem_insert_of_mem _ (mem_range_self n)
    have hlimit : limit ∈ S := mem_insert _ _
    have tight i : IsTightMeasureSet
        {(law.map (fun x : ∀ j, E j => x i) : Measure (E i)) | law ∈ S} := by
      let H : Finset ι := {i}
      let j : H := ⟨i, Finset.mem_singleton_self i⟩
      have hcoord : Tendsto (fun n => (laws n).map (fun x => x i)) atTop
          (𝓝 (limit.map (fun x => x i))) := by
        have hcomp : (fun x : ∀ k : H, E k => x j) ∘ H.restrict =
            (fun x : ∀ k, E k => x i) := rfl
        simpa only [map_map_of_continuous _ (Finset.continuous_restrict H)
          (continuous_apply j), hcomp] using
          (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (h H) (continuous_apply j))
      refine (tight_of_tendsto hcoord).subset ?_
      rintro _ ⟨law, hlaw, rfl⟩
      refine ⟨law.map (fun x => x i), ?_, rfl⟩
      rcases mem_insert_iff.mp hlaw with rfl | ⟨n, rfl⟩
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (mem_range_self n)
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ : ℝ := ε / 8 / (2 * ‖f‖ + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    let a := Classical.choice limit.nonempty
    obtain ⟨K, hK, ha, hmass⟩ :=
      compact_product_of_tight_coordinates S a tight (ENNReal.ofReal δ)
        (ENNReal.ofReal_pos.mpr hδ)
    let (i : ι) := TopologicalSpace.upgradeIsCompletelyMetrizable (E i)
    let (i : ι) : CompactSpace (K i) := isCompact_iff_compactSpace.mp (hK i)
    let fK : C((∀ i, K i), ℝ) :=
      ⟨fun x => f (fun i => x i), f.continuous.comp
        (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))⟩
    obtain ⟨H, hclose, _⟩ :=
      CompactTests.finiteCoordinateApproximation ι (fun i => K i) ℝ fK (ε / 8) (by positivity)
    -- Restore missing coordinates with a point of the compact product. Composing
    -- the original test with this extension preserves its bound everywhere.
    let restore (y : ∀ i : H, E i) (i : ι) :=
      if hi : i ∈ H then y ⟨i, hi⟩ else a i
    have hrestore : Continuous restore := continuous_pi fun i => by
      by_cases hi : i ∈ H
      · simpa only [restore, dite_eq_left hi] using
          (continuous_apply (⟨i, hi⟩ : H) : Continuous fun y : (∀ j : H, E j) => y ⟨i, hi⟩)
      · simpa only [restore, dite_eq_right hi] using
          (continuous_const : Continuous fun _ : (∀ j : H, E j) => a i)
    let g := f.compContinuous ⟨restore, hrestore⟩
    let gH := g.compContinuous ⟨H.restrict, Finset.continuous_restrict H⟩
    let box := Set.pi univ K
    have hbox : MeasurableSet box := (isCompact_univ_pi hK).isClosed.measurableSet
    have happrox (x : ∀ i, E i) (hx : x ∈ box) : ‖f x - gH x‖ ≤ ε / 8 := by
      let xK (i : ι) : K i := ⟨x i, hx i (mem_univ i)⟩
      let yK (i : ι) : K i := if hi : i ∈ H then xK i else ⟨a i, ha i⟩
      have heq : (fun i => (yK i : E i)) = restore (H.restrict x) := by
        funext i
        by_cases hi : i ∈ H <;> simp [yK, restore, hi, xK]
      have hc := hclose xK yK (fun i hi => by simp [yK, hi])
      change dist (f x) (f (fun i => (yK i : E i))) < ε / 8 at hc
      rw [heq, dist_eq_norm] at hc
      exact hc.le
    have herror (law : ProbabilityMeasure (∀ i, E i)) (hlaw : law ∈ S) :
        dist (∫ x, f x ∂(law : Measure _)) (∫ x, gH x ∂(law : Measure _)) ≤ ε / 4 := by
      let μ := (law : Measure (∀ i, E i))
      have hm : μ.real boxᶜ ≤ δ := by
        simpa only [measureReal_def, ENNReal.toReal_ofReal hδ.le] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmass law hlaw)
      have hf : Integrable f μ := f.integrable μ
      have hg : Integrable gH μ := gH.integrable μ
      have hinside : ‖∫ x in box, (f x - gH x) ∂μ‖ ≤ ε / 8 :=
        (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _) happrox).trans
          (mul_le_of_le_one_right (by positivity) measureReal_le_one)
      have houtside : ‖∫ x in boxᶜ, (f x - gH x) ∂μ‖ ≤ ε / 8 := by
        calc
          _ ≤ (2 * ‖f‖) * μ.real boxᶜ := by
            apply norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _)
            intro x _
            exact (norm_sub_le _ _).trans (by
              change ‖f x‖ + ‖f (restore (H.restrict x))‖ ≤ 2 * ‖f‖
              rw [two_mul]
              exact
                add_le_add (f.norm_coe_le_norm x) (f.norm_coe_le_norm (restore (H.restrict x))))
          _ ≤ (2 * ‖f‖ + 1) * δ :=
            mul_le_mul (by linarith) hm measureReal_nonneg (by positivity)
          _ = ε / 8 := by
            dsimp [δ]
            field_simp
      rw [dist_eq_norm, ← integral_sub hf hg]
      change ‖∫ x, (⇑f - ⇑gH) x ∂μ‖ ≤ _
      rw [← integral_add_compl hbox (hf.sub hg)]
      refine (norm_add_le _ _).trans ((add_le_add hinside houtside).trans_eq ?_)
      ring
    have htests := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (h H)) g
    have hchange (law : ProbabilityMeasure (∀ i, E i)) :
        (∫ y, g y ∂(law.map H.restrict : Measure _)) = ∫ x, gH x ∂(law : Measure _) :=
      integral_map (Finset.measurable_restrict H).aemeasurable g.continuous.aestronglyMeasurable
    simp only [hchange] at htests
    filter_upwards [Metric.tendsto_nhds.mp htests (ε / 4) (by positivity)] with n hn
    have hlast := herror limit hlimit
    rw [dist_comm] at hlast
    exact (dist_triangle4 _ (∫ x, gH x ∂(laws n : Measure _))
      (∫ x, gH x ∂(limit : Measure _)) _).trans_lt
      (by linarith [herror (laws n) (hlaws n)])

theorem weakConverges_path_iff : WindowConvergenceSpec.pathStatement := by
  intro E _ _ _ _ laws limit
  exact weakConverges_product_iff (E := fun _ : ℤ => E) laws limit

theorem weakConverges_markedPath_iff : WindowConvergenceSpec.markedStatement := by
  intro M E _ _ _ _ _ _ _ _ laws limit
  let project (H : Finset ℤ) (x : M × ShiftSpec.Path E) :=
    (x.1, ShiftLimits.ProcessSpec.finiteProjection H x.2)
  have hproject (H : Finset ℤ) : Continuous (project H) :=
    continuous_fst.prodMk ((Finset.continuous_restrict H).comp continuous_snd)
  change Tendsto laws atTop (𝓝 limit) ↔ ∀ H : Finset ℤ,
    Tendsto (fun n => (laws n).map (project H)) atTop (𝓝 (limit.map (project H)))
  refine ⟨fun h H => ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    laws limit h (hproject H), fun h => ?_⟩
  -- Encode the shared mark in a product path, and recover that mark at site zero.
  let encode (x : M × ShiftSpec.Path E) (i : ℤ) : M × E := (x.1, x.2 i)
  let decode (y : ShiftSpec.Path (M × E)) : M × ShiftSpec.Path E :=
    ((y 0).1, fun i => (y i).2)
  have he : Continuous encode := continuous_pi fun i =>
    continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
  have hd : Continuous decode := ((continuous_apply (0 : ℤ)).fst).prodMk
    (continuous_pi fun i => (continuous_apply i).snd)
  have hp : Tendsto (fun n => (laws n).map encode) atTop (𝓝 (limit.map encode)) := by
    apply (weakConverges_product_iff (E := fun _ : ℤ => M × E) _ _).mpr
    intro H
    let pack (x : M × (H → E)) (i : H) : M × E := (x.1, x.2 i)
    have hpack : Continuous pack := continuous_pi fun i =>
      continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
    have hcomp : pack ∘ project H = H.restrict ∘ encode := rfl
    simpa only [map_map_of_continuous _ (hproject H) hpack, hcomp,
      map_map_of_continuous _ he (Finset.continuous_restrict H)] using
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (h H) hpack)
  have hmap (law : ProbabilityMeasure (M × ShiftSpec.Path E)) :
      (law.map encode).map decode = law := by
    rw [map_map_of_continuous _ he hd, show decode ∘ encode = id from rfl]
    exact Subtype.ext Measure.map_id
  simpa only [hmap] using
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp hd)

end ComplexShiftLimits.WindowConvergence
