import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ArithmeticExtraction
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PhaseCorrections
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Topology.ContinuousMap.Bounded.Normed

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace ArithmeticShiftLaws.ArithmeticExtraction

open CoreSpec ShiftLawSpec PhaseClassSpec PhaseCorrectionsSpec ResidueSpecs
open ArithmeticExtractionSpec (coordinateTest PhaseIndex Observation Joining localApproximant
  HasExtraction observation)
open ComplexShiftLimits.PowerCorrectionSpec
open ShiftLimits.ProcessSpec (shiftedRow)

noncomputable section

set_option synthInstance.maxSize 256

private theorem coordinateTest_bound {r : ℕ} (i : Fin r) (x : Fin r → ℂ) :
    ‖coordinateTest i x‖ ≤ 1 := by
  rw [coordinateTest, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact (div_le_one (by positivity)).2 (by linarith)

private def boundedCoordinate {r : ℕ} (i : Fin r) : BoundedContinuousFunction (Fin r → ℂ) ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (coordinateTest i)
    ((continuous_apply i).div
      (Complex.continuous_ofReal.comp (continuous_const.add (continuous_apply i).norm))
      (fun x => by exact_mod_cast (show (1 + ‖x i‖ : ℝ) ≠ 0 by positivity)))
    1 (coordinateTest_bound i)

private def decode (z : ℂ) : ℂ := z / ((1 - ‖z‖ : ℝ) : ℂ)

private theorem measurable_decode : Measurable decode := by
  unfold decode
  fun_prop

private theorem decode_coordinateTest {r : ℕ} (i : Fin r) (x : Fin r → ℂ) :
    decode (coordinateTest i x) = x i := by
  unfold decode coordinateTest
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hn : (1 + ‖x i‖ : ℝ) ≠ 0 := by positivity
  rw [show 1 - ‖x i‖ / (1 + ‖x i‖) = 1 / (1 + ‖x i‖) by field_simp; ring]
  push_cast
  have hnc : ((1 + ‖x i‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [one_div, div_inv_eq_mul]
  exact div_mul_cancel₀ _ (by push_cast at hnc; exact hnc)

private theorem error_bound {m : ℕ} (z : ℂ) (hz : ‖z‖ ≤ 1)
    (c : Fin m → ℂ) (w : Fin m → Circle) :
    ‖z - ∑ b, c b * (w b : ℂ)‖ ≤ 1 + ∑ b, ‖c b‖ := by
  refine (norm_sub_le _ _).trans (add_le_add hz ((norm_sum_le _ _).trans ?_))
  simp

private theorem error_change {m : ℕ} (z : ℂ) (c C : Fin m → ℂ) (w : Fin m → Circle) :
    ‖z - ∑ b, C b * (w b : ℂ)‖ ≤
      ‖z - ∑ b, c b * (w b : ℂ)‖ + ∑ b, ‖c b - C b‖ := by
  calc
    _ = ‖(z - ∑ b, c b * (w b : ℂ)) + ∑ b, (c b - C b) * (w b : ℂ)‖ := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      congr 1
      abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right (by
      simpa only [norm_mul, Circle.norm_coe, mul_one] using
        (norm_sum_le Finset.univ (fun b => (c b - C b) * (w b : ℂ)))) _)

private theorem coordinate_error_bounds {r m : ℕ} (i : Fin r)
    (N : ℕ → ℕ+) (X : ℕ → ℕ → Fin r → ℂ)
    (c : ℕ → Fin m → ℂ) (v : ℕ → Fin m → Phase)
    (hc : ∀ j b, ‖c j b‖ ≤ (m : ℝ)) :
    ∀ j, prefixAverage (N j) (fun n =>
      ‖coordinateTest i (X j n) - ∑ b, c j b * (v j b n : ℂ)‖)
      ∈ Set.Icc (0 : ℝ) (1 + ∑ _ : Fin m, (m : ℝ)) := by
  intro j
  rw [prefixAverage_eq_integral (N j) (N j).pos]
  refine ⟨integral_nonneg (fun _ => norm_nonneg _), ?_⟩
  calc
    _ ≤ ∫ _ : ℕ, (1 + ∑ _ : Fin m, (m : ℝ)) ∂(uniformPrefix (N j) (N j).pos : Measure ℕ) :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (integrable_const _) (Eventually.of_forall fun n =>
    (error_bound _ (coordinateTest_bound _ _) _ _).trans
      (add_le_add_right (Finset.sum_le_sum fun b _ => hc j b) _))
    _ = _ := by simp

private theorem summable_errors_tendsto {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (f : ℕ → S → ℝ) (hf : ∀ k, Measurable (f k))
    (hn : ∀ k x, 0 ≤ f k x) (hi : ∀ k, Integrable (f k) μ)
    (he : ∀ k, (∫ x, f k x ∂μ) ≤ (1 / 2 : ℝ) ^ k) :
    ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (𝓝 0) := by
  let g k x := ENNReal.ofReal (f k x)
  have hm k : Measurable (g k) := (hf k).ennreal_ofReal
  have ht : (∫⁻ x, ∑' k, g k x ∂μ) ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := 2) (by norm_num)
    rw [lintegral_tsum (fun k => (hm k).aemeasurable), ← ENNReal.tsum_geometric_two]
    apply ENNReal.tsum_le_tsum
    intro k
    rw [show (∫⁻ x, g k x ∂μ) = ENNReal.ofReal (∫ x, f k x ∂μ) from
      (ofReal_integral_eq_lintegral_ofReal (hi k) (Eventually.of_forall (hn k))).symm]
    apply (ENNReal.ofReal_le_ofReal (he k)).trans
    rw [ENNReal.ofReal_pow (by norm_num)]
    rw [show ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num [one_div]]
  filter_upwards [ae_lt_top (Measurable.tsum hm) ht] with x hx
  have hh := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne)
  simpa [Function.comp_def, g, ENNReal.toReal_ofReal (hn _ _), hn] using hh

private theorem measurable_recovery {r : ℕ} {S D : Type*} [MeasurableSpace S] [MeasurableSpace D]
    (μ : Measure S) (Y : S → ℤ → Fin r → ℂ) (W : ℤ → S → D)
    (g : Fin r → ℕ → D → ℂ) (hg : ∀ i k, Measurable (g i k))
    (h : ∀ i (j : ℤ), ∀ᵐ x ∂μ,
      Tendsto (fun k => g i k (W j x)) atTop (𝓝 (coordinateTest i (Y x j)))) :
    ∃ Ψ : D → Fin r → ℂ, Measurable Ψ ∧
      ∀ᵐ x ∂μ, ∀ j, Y x j = Ψ (W j x) := by
  let Ψ (z : D) (i : Fin r) := decode (limUnder atTop (fun k => g i k z))
  refine ⟨Ψ, Measurable.of_eval (fun i => measurable_decode.comp
    (StronglyMeasurable.limUnder (l := atTop) fun k => (hg i k).stronglyMeasurable).measurable), ?_⟩
  filter_upwards [ae_all_iff.2 (fun j : ℤ => ae_all_iff.2 (fun i => h i j))] with x hx
  intro j
  funext i
  simp only [Ψ, (hx j i).limUnder_eq, decode_coordinateTest]

private theorem probability_map_map {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C]
    (μ : ProbabilityMeasure A) {f : A → B} {g : B → C} (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  apply Subtype.ext
  change (((μ.map f).map g) : Measure C) = (μ.map (g ∘ f) : Measure C)
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hg hf]

private def originalError {r : ℕ} {M : Fin r × ℕ → ℕ} (a : Fin r × ℕ)
    (C : PhaseIndex M → ℂ) (h : ℤ) (x : Joining M) : ℝ :=
  ‖coordinateTest a.1 (x.1.1.1.2 h) - ∑ b : Fin (M a), C ⟨a, b⟩ *
    (x.1.2.2.1 ⟨a, b⟩ h : ℂ)‖

private theorem originalError_continuous {r : ℕ} {M : Fin r × ℕ → ℕ} (a : Fin r × ℕ)
    (C : PhaseIndex M → ℂ) (h : ℤ) : Continuous (originalError a C h) := by
  unfold originalError
  apply Continuous.norm
  apply Continuous.sub
  · exact (boundedCoordinate a.1).continuous.comp ((continuous_apply h).comp
      continuous_fst.fst.fst.snd)
  · apply continuous_finsetSum
    intro b _
    exact continuous_const.mul (continuous_subtype_val.comp
      ((continuous_apply h).comp ((continuous_apply (⟨a, b⟩ : PhaseIndex M)).comp
        continuous_fst.snd.snd.fst)))

private theorem originalError_bound {r : ℕ} {M : Fin r × ℕ → ℕ} (a : Fin r × ℕ)
    (C : PhaseIndex M → ℂ) (h : ℤ) (x : Joining M) :
    ‖originalError a C h x‖ ≤ 1 + ∑ b : Fin (M a), ‖C ⟨a, b⟩‖ := by
  rw [Real.norm_of_nonneg (show 0 ≤ originalError a C h x from norm_nonneg _)]
  exact error_bound _ (coordinateTest_bound _ _) _ _

private theorem centre_error_integral {r m : ℕ} (i : Fin r) (d : Fin r → ℂ)
    (N : ℕ+) (X : ℕ → Fin r → ℂ) (c : Fin m → ℂ) (v : Fin m → Phase) :
    (∫ n : ℕ,
      ‖coordinateTest i (signedExtension d X n) - ∑ b, c b *
        ↑(signedExtension (1 : Circle) (v b) n)‖ ∂(uniformPrefix N N.pos : Measure ℕ)) =
    prefixAverage N (fun n => ‖coordinateTest i (X n) - ∑ b, c b * (v b n : ℂ)‖) := by
  rw [← prefixAverage_eq_integral]
  unfold prefixAverage
  apply congrArg (fun t : ℝ => t / (N : ℕ))
  apply Finset.sum_congr rfl
  intro n hn
  have hp : 0 < n := (Finset.mem_Icc.mp hn).1
  simp [CoreSpec.signedExtension, hp]

set_option maxHeartbeats 750000 in
private theorem transfer_error {r : ℕ} {M : Fin r × ℕ → ℕ}
    (N : ℕ → ℕ+) (X : ℕ → ℕ → Fin r → ℂ) (d : Fin r → ℂ)
    (v : ℕ → PhaseIndex M → Phase) (c : ℕ → PhaseIndex M → ℂ)
    (C : PhaseIndex M → ℂ) (μ : ProbabilityMeasure (Joining M))
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hC : ∀ b, Tendsto (fun j => c j b) atTop (𝓝 (C b)))
    (hμ : Tendsto (fun j => (uniformPrefix (N j) (N j).pos).map (fun n : ℕ =>
      (((observation d (X j) (N j) n, (n : profiniteIntValue)),
        phaseReadings (v j) n), c j))) atTop (𝓝 μ))
    (a : Fin r × ℕ) (h : ℤ) (ε : ℝ)
    (he : ∀ᶠ j in atTop, prefixAverage (N j) (fun n =>
      ‖coordinateTest a.1 (X j n) - ∑ b : Fin (M a), c j ⟨a, b⟩ *
        (v j ⟨a, b⟩ n : ℂ)‖) ≤ ε) :
    (∫ x, originalError a C h x ∂(μ : Measure (Joining M))) ≤ ε := by
  let K : ℝ := 1 + ∑ b : Fin (M a), ‖C ⟨a, b⟩‖
  let test := BoundedContinuousFunction.ofNormedAddCommGroup (originalError a C h)
    (originalError_continuous a C h) K (originalError_bound a C h)
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ test
  let f (j : ℕ) (z : ℤ) := ‖coordinateTest a.1 (signedExtension d (X j) z) -
    ∑ b : Fin (M a), C ⟨a, b⟩ * ↑(signedExtension (1 : Circle) (v j ⟨a, b⟩) z)‖
  have hi : Tendsto (fun j => ∫ n : ℕ, f j ((n : ℤ) + h)
      ∂(uniformPrefix (N j) (N j).pos : Measure ℕ)) atTop
      (𝓝 (∫ x, originalError a C h x ∂(μ : Measure (Joining M)))) := by
    refine ht.congr' (Eventually.of_forall fun j => ?_)
    rw [ProbabilityMeasure.toMeasure_map, integral_map (measurable_of_countable _).aemeasurable
      test.continuous.measurable.aestronglyMeasurable]
    rfl
  have hcast : Tendsto (fun j => ((N j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hend : Tendsto (fun j => 2 * (h.natAbs : ℝ) * K / (N j : ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hcast
  let δ (j : ℕ) := ∑ b : Fin (M a), ‖c j ⟨a, b⟩ - C ⟨a, b⟩‖
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using tendsto_finsetSum Finset.univ (fun b : Fin (M a) => fun _ =>
      ((hC ⟨a, b⟩).sub (tendsto_const_nhds (x := C ⟨a, b⟩))).norm)
  apply le_of_tendsto_of_tendsto hi (show Tendsto
    (fun j => ε + δ j + 2 * (h.natAbs : ℝ) * K / (N j : ℕ)) atTop (𝓝 ε) by
      simpa only [add_zero] using (tendsto_const_nhds.add hδ).add hend)
  filter_upwards [he] with j hj
  let P := (uniformPrefix (N j) (N j).pos : Measure ℕ)
  let e (n : ℕ) := ‖coordinateTest a.1 (signedExtension d (X j) n) -
    ∑ b : Fin (M a), c j ⟨a, b⟩ * ↑(signedExtension (1 : Circle) (v j ⟨a, b⟩) n)‖
  have hK z : ‖f j z‖ ≤ K := by
    rw [Real.norm_of_nonneg (show 0 ≤ f j z from norm_nonneg _)]
    exact error_bound _ (coordinateTest_bound _ _) _ _
  have hs := ShiftLimits.uniformPrefix_translation_bound (N j) h (f j) K hK
  have hs' : (∫ n : ℕ, f j ((n : ℤ) + h) ∂P) ≤
      (∫ n : ℕ, f j n ∂P) + 2 * (h.natAbs : ℝ) * K / (N j : ℕ) := by
    apply sub_le_iff_le_add'.mp
    have hb := (le_abs_self _).trans (show _ ≤ _ from hs)
    exact hb
  change _ ≤ ε + δ j + 2 * (h.natAbs : ℝ) * K / (N j : ℕ)
  refine hs'.trans (add_le_add_left ?_ _)
  have he_int : Integrable e P := by
    apply Integrable.of_bound (measurable_of_countable e).aestronglyMeasurable
      (1 + ∑ b : Fin (M a), ‖c j ⟨a, b⟩‖)
    exact Eventually.of_forall fun n => by
      rw [Real.norm_of_nonneg (show 0 ≤ e n from norm_nonneg _)]
      exact error_bound _ (coordinateTest_bound _ _) _ _
  calc
    _ ≤ ∫ n : ℕ, (e n + δ j) ∂P :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (he_int.add (integrable_const _)) (Eventually.of_forall fun n =>
          error_change _ _ _ _)
    _ = (∫ n : ℕ, e n ∂P) + δ j := by rw [integral_add he_int (integrable_const _)]; simp [P]
    _ ≤ _ := add_le_add_left ((centre_error_integral a.1 d (N j) (X j)
      (fun b => c j ⟨a, b⟩) (fun b => v j ⟨a, b⟩)).trans_le hj) _

set_option maxHeartbeats 1100000 in
private theorem extract_along {r : ℕ} (d : Fin r → ℂ) (X : ℕ → ℕ → Fin r → ℂ)
    (N : ℕ → ℕ+) (ν : MarkedLaw (Fin r → ℂ))
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hν : Tendsto (fun j => markedEmpiricalLaw d (X j) (N j)) atTop (𝓝 ν))
    (ha : ∀ a : Fin r × ℕ, ∃ (m : ℕ) (c : ℕ → Fin m → ℂ) (v : ℕ → Fin m → Phase),
      (∀ j b, ‖c j b‖ ≤ (m : ℝ)) ∧ (∀ j b, IsMultiplicative (v j b)) ∧
      limsup (fun j => prefixAverage (N j) (fun n =>
        ‖coordinateTest a.1 (X j n) - ∑ b, c j b * (v j b n : ℂ)‖)) atTop <
          (1 / 2 : ℝ) ^ a.2) :
    HasExtraction d X N ν := by
  classical
  choose M ca va hca hva he using ha
  let c (j : ℕ) (b : PhaseIndex M) := ca b.1 j b.2
  let v (j : ℕ) (b : PhaseIndex M) := va b.1 j b.2
  have hc j (b : PhaseIndex M) : ‖c j b‖ ≤ (M b.1 : ℝ) := hca b.1 j b.2
  have hv j (b : PhaseIndex M) : IsMultiplicative (v j b) := hva b.1 j b.2
  let reorder (x : profiniteIntValue × Observation r) : Observation r × profiniteIntValue :=
    (x.2, x.1)
  let restore (x : Observation r × profiniteIntValue) : profiniteIntValue × Observation r :=
    (x.2, x.1)
  have hreorder : Continuous reorder := continuous_snd.prodMk continuous_fst
  have hrestore : Continuous restore := continuous_snd.prodMk continuous_fst
  have hlim : Tendsto (fun j => (uniformPrefix (N j) (N j).pos).map
      (fun n : ℕ => (observation d (X j) (N j) n, (n : profiniteIntValue)))) atTop
      (𝓝 (ν.map reorder)) := by
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν hreorder).congr' ?_
    exact Eventually.of_forall fun j => probability_map_map _
      (measurable_of_countable _) hreorder.measurable
  obtain ⟨φ, V, C, μ, hφ, hV, hC, hμ, hproj, hcoeff⟩ :=
    PhaseCorrections.commonExtraction N (fun j => observation d (X j) (N j)) v c
      (ν.map reorder) (fun b => ⟨M b.1, fun j => hc j b⟩) hlim
  have hmarks : μ.map (fun x => (x.1.1.2, x.1.1.1.1, x.1.1.1.2)) = ν := by
    change μ.map (restore ∘ fun x => x.1.1) = ν
    rw [← probability_map_map _ measurable_fst.fst hrestore.measurable, hproj,
      probability_map_map _ hreorder.measurable hrestore.measurable]
    change ν.map id = ν
    apply Subtype.ext
    change ((ν.map id) : Measure (profiniteIntValue × Observation r)) =
      (ν : Measure (profiniteIntValue × Observation r))
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_id]
  have hdrop : Tendsto (fun j => (uniformPrefix (N (φ j)) (N (φ j)).pos).map
      (fun n : ℕ => ((observation d (X (φ j)) (N (φ j)) n, (n : profiniteIntValue)),
        phaseReadings (v (φ j)) n))) atTop (𝓝 (μ.map Prod.fst)) := by
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ continuous_fst).congr' ?_
    exact Eventually.of_forall fun j =>
      probability_map_map _ (measurable_of_countable _) measurable_fst
  obtain ⟨hm, _, hident⟩ := PhaseCorrections.jointReconstruction (N ∘ φ)
    (fun j => observation d (X (φ j)) (N (φ j))) (v ∘ φ) V (μ.map Prod.fst)
    (hN.comp hφ.tendsto_atTop) (fun j => hv (φ j)) hV hdrop
  have hid : ∀ᵐ x ∂(μ : Measure (Joining M)), ∀ b h,
      (x.1.2.2.1 b h : ℂ) = (x.1.2.1 b h : ℂ) *
        residueCorrection (limitingCorrection (V b)) (translateValue h x.1.1.2) := by
    rw [ProbabilityMeasure.toMeasure_map] at hident
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hident] with x hx
    exact hx.1
  let W (h : ℤ) (x : Joining M) := (translateValue h x.1.1.2, fun b => x.1.2.1 b h)
  have hWeq (a : Fin r × ℕ) (h : ℤ) : (fun x => ‖coordinateTest a.1 (x.1.1.1.2 h) -
      localApproximant a V C (W h x)‖) =ᵐ[(μ : Measure (Joining M))] originalError a C h := by
    filter_upwards [hid] with x hx
    unfold localApproximant originalError
    simp only [W, hx]
  have horiginal a h : (∫ x, originalError a C h x ∂(μ : Measure (Joining M))) ≤
      (1 / 2 : ℝ) ^ a.2 := by
    apply transfer_error (N ∘ φ) (X ∘ φ) d (v ∘ φ) (c ∘ φ) C μ
      (hN.comp hφ.tendsto_atTop) hC hμ
    have hub := coordinate_error_bounds a.1 N X (ca a) (va a) (hca a)
    have hbdd : atTop.IsBoundedUnder (· ≤ ·) (fun j => prefixAverage (N j) (fun n =>
        ‖coordinateTest a.1 (X j n) - ∑ b, ca a j b * (va a j b n : ℂ)‖)) :=
      ⟨_, eventually_map.2 (Eventually.of_forall fun j => (hub j).2)⟩
    exact ((eventually_lt_of_limsup_lt (he a) hbdd).filter_mono hφ.tendsto_atTop).mono
      (fun _ hj => hj.le)
  have herror a h : (∫ x, ‖coordinateTest a.1 (x.1.1.1.2 h) -
      localApproximant a V C (W h x)‖ ∂(μ : Measure (Joining M))) ≤ (1 / 2 : ℝ) ^ a.2 :=
    (integral_congr_ae (hWeq a h)).trans_le (horiginal a h)
  have hloc a : Measurable (localApproximant a V C) := by
    unfold localApproximant
    apply Finset.measurable_sum
    intro b _
    exact measurable_const.mul
      ((continuous_subtype_val.measurable.comp ((measurable_pi_apply (⟨a, b⟩ : PhaseIndex M)).comp measurable_snd)).mul
        ((hm ⟨a, b⟩).comp measurable_fst))
  have hT i h : ∀ᵐ x ∂(μ : Measure (Joining M)), Tendsto
      (fun k => localApproximant (i, k) V C (W h x)) atTop
      (𝓝 (coordinateTest i (x.1.1.1.2 h))) := by
    have hi k : Integrable (originalError (i, k) C h) (μ : Measure (Joining M)) :=
      Integrable.of_bound (originalError_continuous _ _ _).measurable.aestronglyMeasurable _
        (Eventually.of_forall (originalError_bound _ _ _))
    have ht := summable_errors_tendsto (μ : Measure (Joining M))
      (fun k => originalError (i, k) C h)
      (fun k => (originalError_continuous _ _ _).measurable)
      (fun k x => show 0 ≤ originalError (i, k) C h x from norm_nonneg _)
      hi (fun k => horiginal (i, k) h)
    filter_upwards [ht, ae_all_iff.2 (fun k : ℕ => hWeq (i, k) h)] with x hx heq
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [dist_comm _ (coordinateTest i (x.1.1.1.2 h)), dist_eq_norm, heq] using hx
  obtain ⟨Ψ, hΨ, hread⟩ := measurable_recovery (μ : Measure (Joining M))
    (fun x => x.1.1.1.2) W (fun i k => localApproximant (i, k) V C)
    (fun i k => hloc (i, k)) hT
  exact ⟨M, v, c, φ, V, C, μ, Ψ, hφ, hc, hv,
    fun j b => (PhaseCorrections.completePart_spec (v j b) (hv j b)).1,
    he, hV, hC, hμ, hmarks, hcoeff, hm, hid, herror, hΨ, hread⟩

theorem markedExtraction : ArithmeticExtractionSpec.markedExtractionStatement := by
  intro r d X N _ ν hphase hmarked
  obtain ⟨θ, hθ, hN, hν⟩ := hmarked
  refine ⟨θ, hθ, ⟨hN, hν⟩, extract_along d (X ∘ θ) (N ∘ θ) ν hN hν ?_⟩
  intro a
  obtain ⟨m, c, v, hc, hv, he⟩ := (hphase.2 (boundedCoordinate a.1)).2
    ((1 / 2 : ℝ) ^ a.2) (by positivity)
  let err (j : ℕ) := prefixAverage (N j) (fun n =>
        ‖coordinateTest a.1 (X j n) - ∑ b, c j b * (v j b n : ℂ)‖)
  have hub := coordinate_error_bounds a.1 N X c v hc
  have hbdd : atTop.IsBoundedUnder (· ≤ ·) err :=
    ⟨_, eventually_map.2 (Eventually.of_forall fun j => (hub j).2)⟩
  have hbelow : (map θ atTop).IsCoboundedUnder (· ≤ ·) err := by
    apply IsBoundedUnder.isCoboundedUnder_le
    exact ⟨0, eventually_map.2 (eventually_map.2 (Eventually.of_forall fun j => (hub (θ j)).1))⟩
  exact ⟨m, c ∘ θ, v ∘ θ, fun j => hc _, fun j => hv _,
    (hθ.tendsto_atTop.limsup_comp_le_limsup hbelow hbdd).trans_lt he⟩

theorem ordinaryExtraction : ArithmeticExtractionSpec.ordinaryExtractionStatement := by
  intro r d X N hN ν hphase hν
  obtain ⟨ν', hν', hproj⟩ := ArithmeticShiftLaws.Extract.markedExtraction d X N ν hν
  obtain ⟨θ, hθ, halong, h⟩ := markedExtraction r d X N hN ν' hphase hν'
  exact ⟨ν', θ, hθ, halong, hproj, h⟩

end
end ArithmeticShiftLaws.ArithmeticExtraction
