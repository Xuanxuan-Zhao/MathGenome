import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MBrunn
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MAnnulus
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.MetricSpace.Thickening

open MeasureTheory Set unitInterval
open scoped ENNReal

namespace Geo05

universe u

private theorem expandedInterval_subset_cthickening {a b ε : ℝ}
    (hab : a ≤ b) :
    Icc (a - ε) (b + ε) ⊆ Metric.cthickening ε (Icc a b) := by
  intro r hr
  by_cases hlo : r < a
  · apply Metric.mem_cthickening_of_dist_le r a ε (Icc a b) (left_mem_Icc.mpr hab)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hlo.le)]
    linarith [hr.1]
  by_cases hhi : b < r
  · apply Metric.mem_cthickening_of_dist_le r b ε (Icc a b) (right_mem_Icc.mpr hab)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hhi.le)]
    linarith [hr.2]
  exact Metric.self_subset_cthickening _ ⟨le_of_not_gt hlo, le_of_not_gt hhi⟩

private theorem interval_measure_ge_of_expansions (ν : Measure ℝ) [IsFiniteMeasure ν]
    {a b : ℝ} {v : ℝ≥0∞}
    (h : ∀ δ : ℝ, 0 < δ → v ≤ ν (Icc (a - δ) (b + δ))) :
    v ≤ ν (Icc a b) := by
  let δ (n : ℕ) : ℝ := 1 / (n + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  let J (n : ℕ) := Icc (a - δ n) (b + δ n)
  have hJ : Antitone J := by
    intro n k hk
    have hd : δ k ≤ δ n := by
      change (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1)
      apply one_div_le_one_div_of_le (by positivity)
      have hnk : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    exact Icc_subset_Icc (by linarith) (by linarith)
  have hInter : (⋂ n, J n) = Icc a b := by
    refine Subset.antisymm (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · have hm (n : ℕ) : a - δ n ≤ r ∧ r ≤ b + δ n := mem_iInter.mp hr n
      refine ⟨?_, ?_⟩
      · by_contra! hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        have hn' : δ n < a - r := hn
        linarith [(hm n).1]
      · by_contra! hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        have hn' : δ n < r - b := hn
        linarith [(hm n).2]
    · exact mem_iInter.mpr (fun n ↦ ⟨by linarith [hr.1, hδ n], by linarith [hr.2, hδ n]⟩)
  rw [← hInter, hJ.measure_iInter (fun _ ↦ measurableSet_Icc.nullMeasurableSet)
    ⟨0, measure_ne_top ν _⟩]
  exact le_iInf fun n ↦ h (δ n) (hδ n)

private theorem radial_distortion_near_interval {K N t a b : ℝ} {c : ℝ≥0∞}
    (hN : 1 < N) (ht : 0 < t) (ht' : t < 1) (ha : 0 < a) (hab : a ≤ b)
    (hb : ENNReal.ofReal b < MDistortion.D K N)
    (hc : c < ⨅ r : Icc a b, MDistortion.tau K N t r ^ N) :
    ∃ e : ℝ, 0 < e ∧ ∀ r ∈ Icc (a - e) (b + e), c ≤ MDistortion.tau K N t r ^ N := by
  let U := {r : ℝ | 0 < r ∧ ENNReal.ofReal r < MDistortion.D K N}
  have hU : IsOpen U :=
    isOpen_lt continuous_const continuous_id |>.inter
      (isOpen_lt ENNReal.continuous_ofReal continuous_const)
  let f := fun r : ℝ => MDistortion.tau K N t r ^ N
  have hf : ContinuousOn f U := ENNReal.continuous_rpow_const.comp_continuousOn
    ((MCoefficients.tau_continuousOn K N t hN ht ht').mono fun _ hr ↦ ⟨hr.1.le, hr.2⟩)
  have ho : IsOpen (U ∩ f ⁻¹' Ioi c) := hf.isOpen_inter_preimage hU isOpen_Ioi
  have hsub : Icc a b ⊆ U ∩ f ⁻¹' Ioi c := by
    intro r hr
    exact ⟨⟨ha.trans_le hr.1, (ENNReal.ofReal_le_ofReal hr.2).trans_lt hb⟩,
      hc.trans_le (iInf_le (fun s : Icc a b ↦ f s) ⟨r, hr⟩)⟩
  obtain ⟨e, he, hE⟩ := isCompact_Icc.exists_cthickening_subset_open ho hsub
  refine ⟨e, he, fun r hr ↦ ?_⟩
  exact (show c < f r from (hE (expandedInterval_subset_cthickening hab hr)).2).le

private theorem pairDist_mem_expanded {X : Type u} [MetricSpace X] {x y z : X}
    {a b ε : ℝ} (hy : y ∈ Metric.closedBall x ε) (hz : dist x z ∈ Icc a b) :
    dist y z ∈ Icc (a - ε) (b + ε) := by
  have hxy : dist x y ≤ ε := by simpa [Metric.mem_closedBall, dist_comm] using hy
  have h := abs_le.mp (abs_dist_sub_le x y z)
  exact ⟨by linarith [hz.1, h.2], by linarith [hz.2, h.1]⟩

private theorem intermediate_subset_expanded {X : Type u} [MetricSpace X]
    (x : X) (a b ε : ℝ) (t : I) :
    intermediateSet (Metric.closedBall x ε) (dist x ⁻¹' Icc a b) t ⊆
      dist x ⁻¹' Icc ((t : ℝ) * a - (1 + (t : ℝ)) * ε)
        ((t : ℝ) * b + (1 + (t : ℝ)) * ε) := by
  rintro _ ⟨γ, hγ, rfl⟩
  change γ.val 0 ∈ Metric.closedBall x ε ∧ dist x (γ.val 1) ∈ Icc a b at hγ
  have hxy : dist x (γ.val 0) ≤ ε := by
    simpa [Metric.mem_closedBall, dist_comm] using hγ.1
  have hpair := pairDist_mem_expanded hγ.1 hγ.2
  have hspeed : dist (γ.val 0) (γ.val t) = (t : ℝ) * dist (γ.val 0) (γ.val 1) := by
    rw [γ.property]
    congr 1
    change dist (0 : ℝ) (t : ℝ) = (t : ℝ)
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg t.property.1]
  have h := abs_le.mp (abs_dist_sub_le x (γ.val 0) (γ.val t))
  have hlo := mul_le_mul_of_nonneg_left hpair.1 t.property.1
  have hhi := mul_le_mul_of_nonneg_left hpair.2 t.property.1
  change dist x (γ.val t) ∈ Icc _ _
  exact ⟨by nlinarith [h.1, hspeed], by nlinarith [h.2, hspeed]⟩

private theorem annulus_le_expanded_mass {X : Type u} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] {K N : ℝ} {m : ProbabilityMeasure X}
    (hCD : CD K N m) (x : X) {a b ε : ℝ} (hε : 0 < ε) (t : I)
    (ht : 0 < (t : ℝ)) (ht' : (t : ℝ) < 1) {c : ℝ≥0∞}
    (hc : ∀ r ∈ Icc (a - ε) (b + ε), c ≤ MDistortion.tau K N (t : ℝ) r ^ N)
    (hm : 0 < m.toMeasure (dist x ⁻¹' Icc a b)) :
    c * m.toMeasure (dist x ⁻¹' Icc a b) ≤
      m.toMeasure (dist x ⁻¹' Icc ((t : ℝ) * a - (1 + (t : ℝ)) * ε)
        ((t : ℝ) * b + (1 + (t : ℝ)) * ε)) := by
  let A := Metric.closedBall x ε
  let B := dist x ⁻¹' Icc a b
  let R := (fun z : X × X => dist z.1 z.2) '' (A ×ˢ B)
  have hA : IsCompact A := isCompact_closedBall _ _
  have hB : IsCompact B := (isClosed_Icc.preimage (continuous_const.dist continuous_id)).isCompact
  let : m.toMeasure.IsOpenPosMeasure := hCD.2.2.1
  have hmA : 0 < m.toMeasure A := Metric.measure_closedBall_pos m.toMeasure x hε
  have hneB : B.Nonempty := nonempty_of_measure_ne_zero hm.ne'
  obtain ⟨hlo, hhi⟩ :=
    pairDistance_extrema hA hB ⟨x, Metric.mem_closedBall_self hε.le⟩ hneB
  have hR : R ⊆ Icc (a - ε) (b + ε) := by
    rintro _ ⟨⟨y, z⟩, hyz, rfl⟩
    exact pairDist_mem_expanded hyz.1 hyz.2
  have hN : 0 < N := zero_lt_one.trans hCD.2.2.2.1
  have hC : c ^ N⁻¹ ≤ ⨅ r : Icc (sInf R) (sSup R), MDistortion.tau K N (t : ℝ) r := by
    refine le_iInf fun r ↦ (ENNReal.rpow_inv_le_iff hN).2 ?_
    exact hc r ⟨(hR hlo.1).1.trans r.property.1, r.property.2.trans (hR hhi.1).2⟩
  have hBM := brunnMinkowski K N m hCD hA hB hmA hm N le_rfl t ht ht'
  dsimp only at hBM
  have hpow (S : Set X) :
      ENNReal.ofReal (m.toMeasure.real S ^ (1 / N)) = (m.toMeasure S) ^ N⁻¹ := by
    rw [measureReal_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal (measure_ne_top _ _), one_div]
  have hh : c ^ N⁻¹ * (m.toMeasure B) ^ N⁻¹ ≤
      (m.toMeasure (intermediateSet A B t)) ^ N⁻¹ := by
    rw [← hpow B, ← hpow (intermediateSet A B t)]
    exact (mul_le_mul_left hC _).trans (le_add_self.trans hBM)
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hN.le)] at hh
  exact ((ENNReal.rpow_le_rpow_iff (inv_pos.mpr hN)).mp hh).trans
    (measure_mono (intermediate_subset_expanded x a b ε t))

/-- The radial annulus contraction estimate in D03.05. -/
theorem radial_annulus : _root_.Specs.Geo05.MAnnulus.radial_annulus := by
  intro X _ _ _ _ K N m hCD x a b ha hab hb t ht ht'
  let ν := Measure.map (dist x) m.toMeasure
  let C := ⨅ r : Icc a b, MDistortion.tau K N (t : ℝ) r ^ N
  change C * ν (Icc a b) ≤ ν (Icc _ _)
  have hd : Measurable (dist x) := (continuous_const.dist continuous_id).measurable
  have hmap (l u : ℝ) : ν (Icc l u) = m.toMeasure (dist x ⁻¹' Icc l u) :=
    Measure.map_apply hd measurableSet_Icc
  by_cases hm : ν (Icc a b) = 0
  · simp [hm]
  have hm' : 0 < m.toMeasure (dist x ⁻¹' Icc a b) := by
    rw [← hmap]
    exact pos_iff_ne_zero.mpr hm
  have hC : (⨆ c : Iio C, c.val) = C := by
    refine le_antisymm (iSup_le fun c ↦ c.property.le) ?_
    exact le_of_forall_lt_imp_le_of_dense fun c hc ↦ le_iSup (fun v : Iio C ↦ v.val) ⟨c, hc⟩
  rw [← hC, ENNReal.iSup_mul]
  refine iSup_le fun c ↦ interval_measure_ge_of_expansions ν (fun δ hδ ↦ ?_)
  obtain ⟨e, he, hnear⟩ :=
    radial_distortion_near_interval hCD.2.2.2.1 ht ht' ha hab hb c.property
  have htpos : 0 < 1 + (t : ℝ) := by linarith
  let ε := min e (δ / (1 + (t : ℝ)))
  have hε : 0 < ε := lt_min he (div_pos hδ htpos)
  have hεe : ε ≤ e := min_le_left _ _
  have hεδ : (1 + (t : ℝ)) * ε ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ htpos).mp (min_le_right _ _)
  rw [hmap, hmap]
  exact (annulus_le_expanded_mass hCD x hε t ht ht'
    (fun r hr ↦ hnear r (Icc_subset_Icc (by linarith) (by linarith) hr)) hm').trans
    (measure_mono (preimage_mono (Icc_subset_Icc (by linarith) (by linarith))))

end Geo05
