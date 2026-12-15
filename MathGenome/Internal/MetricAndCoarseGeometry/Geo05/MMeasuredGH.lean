import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MRealizationToMaps
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.CrossMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.CompactGluing
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCloseLaws
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MMeasuredGH

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Geo05

universe u

private theorem commonMeasuredRealization_of_measuredApproximationMaps
    {Xₙ : ℕ → Type u} {X : Type u}
    [∀ n, MetricSpace (Xₙ n)] [∀ n, CompactSpace (Xₙ n)]
    [∀ n, MeasurableSpace (Xₙ n)] [∀ n, BorelSpace (Xₙ n)]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {mₙ : (n : ℕ) → ProbabilityMeasure (Xₙ n)} {m : ProbabilityMeasure X}
    (h : HasMeasuredApproximationMaps mₙ m) : HasCommonMeasuredRealization mₙ m := by
  obtain ⟨f, ε, hf, hdistortion, hε, hdense, hlaws⟩ := h
  let : Nonempty X := m.nonempty
  let : ∀ n, Nonempty (Xₙ n) := fun n => (mₙ n).nonempty
  let R (n : ℕ) : Set (Xₙ n × X) := Set.range (fun x => (x, f n x))
  have hRne (n : ℕ) : (R n).Nonempty := Set.range_nonempty _
  have hgraph (n : ℕ) : relationDistortion (R n) = distortion (f n) := by
    apply le_antisymm
    · apply relationDistortion_le_iff.mpr
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      change ENNReal.ofReal |dist x y - dist (f n x) (f n y)| ≤
        ⨆ a, ⨆ b, ENNReal.ofReal |dist (f n a) (f n b) - dist a b|
      rw [abs_sub_comm (dist x y)]
      exact le_iSup₂_of_le x y le_rfl
    · simp only [distortion, Specs.Geo05.distortion, iSup_le_iff]
      intro x y
      have hpair := relationDistortion_le_iff.mp (le_refl (relationDistortion (R n)))
        (x, f n x) (Set.mem_range_self x) (y, f n y) (Set.mem_range_self y)
      simpa only [abs_sub_comm] using hpair
  have hfinite (n : ℕ) : relationDistortion (R n) ≠ ⊤ :=
    (relationDistortion_lt_top_of_bounded
      (isCompact_univ.isBounded.subset (Set.subset_univ (Prod.fst '' R n)))
      (isCompact_univ.isBounded.subset (Set.subset_univ (Prod.snd '' R n)))).ne
  let δ (n : ℕ) : ℝ := (distortion (f n)).toReal + (ε n : ℝ) + 1 / ((n : ℝ) + 1)
  have hδpos (n : ℕ) : 0 < δ n := by
    dsimp [δ]
    positivity
  have hεle (n : ℕ) : (ε n : ℝ) ≤ δ n := by
    have h₁ : 0 ≤ (distortion (f n)).toReal := ENNReal.toReal_nonneg
    have h₂ : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    dsimp [δ]
    linarith
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hdist : Tendsto (fun n => (distortion (f n)).toReal) atTop (𝓝 0) := by
      have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hdistortion
      rw [ENNReal.toReal_zero] at hreal
      exact hreal
    have hε' : Tendsto (fun n => (ε n : ℝ)) atTop (𝓝 0) :=
      NNReal.tendsto_coe.mpr (by simpa using hε)
    simpa only [δ, add_zero] using
      (hdist.add hε').add tendsto_one_div_add_atTop_nhds_zero_nat
  have hR (n : ℕ) : relationDistortion (R n) ≤ ENNReal.ofReal (2 * δ n) := by
    rw [ENNReal.le_ofReal_iff_toReal_le (hfinite n) (by positivity), hgraph]
    have h₁ : 0 ≤ (ε n : ℝ) := (ε n).coe_nonneg
    have h₂ : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    have h₃ : 0 ≤ (distortion (f n)).toReal := ENNReal.toReal_nonneg
    dsimp [δ]
    linarith
  let Z (n : ℕ) := Xₙ n ⊕ X
  let : ∀ n, MetricSpace (Z n) :=
    fun n => crossMetric (R n) (δ n) (hRne n) (hδpos n) (hR n)
  let iₙ (n : ℕ) : Xₙ n → Z n := Sum.inl
  let i (n : ℕ) : X → Z n := Sum.inr
  have hiₙ (n : ℕ) : Isometry (iₙ n) := crossMetric_isometry_inl (hRne n) (hδpos n) (hR n)
  have hi (n : ℕ) : Isometry (i n) := crossMetric_isometry_inr (hRne n) (hδpos n) (hR n)
  have hmove (n : ℕ) (x : Xₙ n) : dist (iₙ n x) (i n (f n x)) = δ n :=
    crossMetric_dist_of_mem (hRne n) (hδpos n) (hR n) (Set.mem_range_self x)
  have hHausdorff (n : ℕ) :
      Metric.hausdorffDist (Set.range (iₙ n)) (Set.range (i n)) ≤ 2 * δ n := by
    apply Metric.hausdorffDist_le_of_mem_dist (by positivity)
    · rintro _ ⟨x, rfl⟩
      refine ⟨i n (f n x), Set.mem_range_self _, ?_⟩
      rw [hmove]
      linarith [hδpos n]
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, hx⟩ := isDenseWithin_range_iff.mp (hdense n) y (Set.mem_univ y)
      refine ⟨iₙ n x, Set.mem_range_self _, ?_⟩
      rw [dist_comm]
      calc
        dist (iₙ n x) (i n y) ≤ dist (iₙ n x) (i n (f n x)) + dist (i n (f n x)) (i n y) :=
          dist_triangle _ _ _
        _ = δ n + dist (f n x) y := by rw [hmove, (hi n).dist_eq]
        _ ≤ 2 * δ n := by linarith [hεle n]
  have hHausdorff₀ :
      Tendsto (fun n => Metric.hausdorffDist (Set.range (iₙ n)) (Set.range (i n))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hδ.const_mul (2 : ℝ)) (fun _ => Metric.hausdorffDist_nonneg) hHausdorff
  obtain ⟨W, mW, hW, F, E, hF, hE, hcross, hlimit⟩ :=
    compactGluing iₙ i hiₙ hi hHausdorff₀
  let _ := mW
  let _ := hW
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  have hpush : Tendsto (fun n => ((mₙ n).map (f n)).map E) atTop (𝓝 (m.map E)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlaws hE.continuous
  have hcompose (n : ℕ) : ((mₙ n).map (f n)).map E = (mₙ n).map (E ∘ f n) := by
    apply Subtype.ext
    exact Measure.map_map hE.continuous.measurable (hf n)
  simp only [hcompose] at hpush
  refine ⟨W, mW, hW, inferInstance, inferInstance, F, E, hF, hE, hlimit, ?_⟩
  apply (tendsto_iff_of_close_maps mₙ F (fun n => E ∘ f n) δ
    (fun n => (hF n).continuous.measurable)
    (fun n => hE.continuous.measurable.comp (hf n)) hδ ?_ (m.map E)).mpr hpush
  intro n x
  change dist (F n x) (E (f n x)) ≤ δ n
  rw [hcross, hmove]

/-- Compact measured Gromov–Hausdorff convergence in a common compact
space is equivalent to convergence by Borel approximation maps. -/
theorem measuredGH_iff : Specs.Geo05.measuredGH_iff.{u} := by
  intro Xₙ X _ _ _ _ _ _ _ _ mₙ m
  exact ⟨measuredApproximationMaps_of_commonMeasuredRealization,
    commonMeasuredRealization_of_measuredApproximationMaps⟩

end Geo05
