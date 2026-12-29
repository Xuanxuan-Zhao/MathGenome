import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C06_08
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C06_07
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace FourVolumes.EQ01
open private shiftCell intCell from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.IntervalNets
open Translation
universe u v w
section
variable {T : {t : ℝ // 0 < t}} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {B : Type v} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (i : X →L[ℝ] B) (j : B →L[ℝ] Y)
  {F : Set (Lp X p (Time.timeMeasure T))}

private lemma compactIntegrals (hi : IsCompactOperator i) (hf : Bornology.IsBounded F) :
    Nets.Interior T p (i.compLp '' F) := by
  intro a b ha _ hb
  let μ := (volume.restrict (Ioo a b) : Measure ℝ)
  let A := fun u : Lp X p (Time.timeMeasure T) => ∫ t, u t ∂μ
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp hf
  let C := μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)
  have hC : C ≠ ∞ := by
    apply (ENNReal.rpow_lt_top_of_nonneg _ (measure_ne_top μ univ)).ne
    by_cases hp : p = ∞
    · simp [hp]
    have h := ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
    simp at h
    simp
    simpa using one_div_le_one_div_of_le zero_lt_one h
  have hA : Bornology.IsBounded (A '' F) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨(ENNReal.ofReal M * C).toReal, ?_⟩
    rintro _ ⟨u,hu,rfl⟩
    rw [← toReal_enorm]
    apply ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC)
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hs : AEStronglyMeasurable u μ := (intCell u ha.le hb.le).aestronglyMeasurable
    erw [← eLpNorm_one_eq_lintegral_enorm hs]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ p) hs).trans ?_
    apply mul_le_mul_left
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono (Ioo_subset_Ioo ha.le hb.le) le_rfl)).trans ?_
    erw [← Lp.enorm_def u, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM u hu)
  apply (hi.isCompact_closure_image_of_bounded hA).of_isClosed_subset isClosed_closure
  apply closure_mono
  rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
  refine ⟨A u, mem_image_of_mem A hu, ?_⟩
  unfold A
  erw [← i.integral_comp_comm (intCell u ha.le hb.le)]
  exact integral_congr_ae ((EventuallyEq.symm (i.coeFn_compLp u)).filter_mono
    (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo ha.le hb.le) le_rfl)))

omit [CompleteSpace X] in
private lemma mapShift (u : Lp X p (Time.timeMeasure T)) {h : ℝ} (hh : 0 < h) :
    Translation.translationNorm T p (i.compLp u) h =
      eLpNorm (i ∘ Translation.translationDifference u h) p
        (volume.restrict (Translation.translationInterval T h)) := by
  apply eLpNorm_congr_ae
  have ha := i.coeFn_compLp u
  have hs := shiftCell 0 (T.val-h) h
  have h1 := ha.filter_mono (ae_mono (Measure.restrict_mono
    (Ioo_subset_Ioo (le_refl (0 : ℝ)) (show T.val-h ≤ T.val by linarith)) le_rfl))
  have h2 := hs.quasiMeasurePreserving.ae_eq_comp (ha.filter_mono (ae_mono
    (Measure.restrict_mono (Ioo_subset_Ioo (by linarith) (by linarith)) le_rfl)))
  filter_upwards [h1,h2] with t ht ht'
  simp only [Function.comp_apply] at ht ht'
  simp only [Function.comp_apply, Translation.translationDifference, ht, ht', map_sub]

private lemma transfer (hij : Translation.IsCompactInclusionChain i j)
    (hf : Bornology.IsBounded F) (hs : Nets.Small T p ((j.comp i).compLp '' F)) :
    Nets.Small T p (i.compLp '' F) := by
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp hf
  let K := ENNReal.ofReal M + ENNReal.ofReal M
  have hk : K ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  refine ENNReal.tendsto_nhds_zero.mpr fun δ hd => ?_
  have hd2 := ENNReal.half_pos hd.ne'
  have ht := ENNReal.Tendsto.const_mul (a := K)
    (ENNReal.tendsto_ofReal (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))) (Or.inr hk)
  rw [ENNReal.ofReal_zero, mul_zero] at ht
  obtain ⟨ε,hε,he⟩ := ((ENNReal.tendsto_nhds_zero.mp ht _ hd2).and self_mem_nhdsWithin).exists
  change 0 < ε at he
  obtain ⟨C,hC,hE⟩ := ehrling i j hij ε he
  unfold Nets.Small at hs
  have hy := ENNReal.Tendsto.const_mul (a := ‖C‖ₑ) hs (Or.inr enorm_ne_top)
  rw [mul_zero] at hy
  filter_upwards [self_mem_nhdsWithin, ENNReal.tendsto_nhds_zero.mp hy _ hd2] with h hh hY
  change 0 < h at hh
  refine iSup_le fun v => iSup_le fun hv => ?_
  obtain ⟨u,hu,rfl⟩ := hv
  let μ := (volume.restrict (Translation.translationInterval T h) : Measure ℝ)
  let d := Translation.translationDifference u h
  have dm : StronglyMeasurable d :=
    ((Lp.stronglyMeasurable u).comp_measurable (measurable_id.add measurable_const)).sub
      (Lp.stronglyMeasurable u)
  have hm : eLpNorm u p (Time.timeMeasure T) ≤ ENNReal.ofReal M := by
    rw [← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM u hu)
  have hdK : eLpNorm d p μ ≤ K := by
    change eLpNorm ((⇑u) ∘ (fun t => t+h) - ⇑u) p μ ≤ K
    refine (eLpNorm_sub_le (Fact.out : 1 ≤ p)).trans (add_le_add ?_ ?_)
    · erw [eLpNorm_comp_measurePreserving (Lp.stronglyMeasurable u).aestronglyMeasurable
        (shiftCell 0 (T.val - h) h)]
      exact (eLpNorm_mono_measure _ (Measure.restrict_mono
        (Ioo_subset_Ioo (by linarith) (by linarith)) le_rfl)).trans hm
    · exact (eLpNorm_mono_measure _ (Measure.restrict_mono
        (Ioo_subset_Ioo le_rfl (by linarith)) le_rfl)).trans hm
  rw [mapShift i u hh]
  let g := (j.comp i) ∘ d
  have hg : StronglyMeasurable g := (j.comp i).continuous.comp_stronglyMeasurable dm
  have H : eLpNorm (i ∘ d) p μ ≤ eLpNorm
      (ε • (fun t => ‖d t‖) + C • (fun t => ‖g t‖)) p μ := by
    apply eLpNorm_mono (i.continuous.comp_stronglyMeasurable dm).aestronglyMeasurable
    intro t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    exact (hE (d t)).trans (le_abs_self _)
  refine H.trans ((eLpNorm_add_le (Fact.out : 1 ≤ p)).trans ?_)
  rw [eLpNorm_const_smul, eLpNorm_const_smul, eLpNorm_norm _ dm.aestronglyMeasurable,
    eLpNorm_norm _ hg.aestronglyMeasurable]
  refine (add_le_add ?_ ?_).trans (ENNReal.add_halves δ).le
  · refine (mul_le_mul_right hdK _).trans ?_
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos he, mul_comm]
    exact hε
  · apply le_trans _ hY
    apply mul_le_mul_right
    apply le_iSup₂_of_le ((j.comp i).compLp u) (mem_image_of_mem _ hu)
    exact (mapShift (j.comp i) u hh).ge
end

theorem aubinLionsSimon : Simon.compactness.{u,v,w} := by
  intro T p inst X _ _ _ B _ _ _ Y _ _ _ i j hij F hf hs
  have hi := compactIntegrals i hij.2.1 hf
  have ht := transfer i j hij hf hs
  refine ⟨intervalCriterionSufficient T p _ hi ht, ?_⟩
  rintro rfl
  obtain ⟨R,hR,hr⟩ := intervalCriterionContinuousFamily T _ hi ht
  let A : F → ↥(i.compLp '' F) := fun u => ⟨_, mem_image_of_mem _ u.property⟩
  refine ⟨R ∘ A, hR.of_isClosed_subset isClosed_closure
    (closure_mono (range_comp_subset_range _ _)), fun u => ?_⟩
  have hu := (ae_restrict_iff' measurableSet_Ioo).mp (i.coeFn_compLp u.val)
  filter_upwards [hr (A u),hu] with t h1 h2 ht
  exact (h1 ht).trans (h2 ht)

private def wave (T : ℝ) (n : ℕ) (t : ℝ) :=
  Real.sin (2 * Real.pi * (n + 1 : ℝ) * t / T)

private lemma cosZero {T : ℝ} (hT : 0 < T) {k : ℤ} (hk : k ≠ 0) :
    (∫ t in (0 : ℝ)..T, Real.cos ((k * Real.pi / T) * t)) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [intervalIntegral.integral_comp_mul_left Real.cos (by positivity), integral_cos,
    div_mul_cancel₀ _ hT.ne', Real.sin_int_mul_pi]
  simp

private lemma waveEnergy (T : {t : ℝ // 0 < t}) {n m : ℕ} (hne : n ≠ m) :
    (∫ t, (wave T.val n t - wave T.val m t)^2 ∂Time.timeMeasure T) = T.val := by
  let c := fun (k : ℤ) (t : ℝ) => Real.cos ((k * Real.pi / T.val) * t)
  let a : ℤ := 4 * (n + 1 : ℤ)
  let b : ℤ := 4 * (m + 1 : ℤ)
  let d : ℤ := 2 * ((n : ℤ) - m)
  let e : ℤ := 2 * ((n : ℤ) + m + 2)
  have h : (fun t => (wave T.val n t - wave T.val m t)^2) =
      fun t => (1 : ℝ) - c a t / 2 - c b t / 2 - c d t + c e t := by
    funext t
    let x := 2 * Real.pi * (n + 1 : ℝ) * t / T.val
    let y := 2 * Real.pi * (m + 1 : ℝ) * t / T.val
    have ha : c a t = Real.cos (x+x) := by
      unfold c a x
      congr 1
      push_cast
      ring
    have hb : c b t = Real.cos (y+y) := by
      unfold c b y
      congr 1
      push_cast
      ring
    have hd : c d t = Real.cos (x-y) := by
      unfold c d x y
      congr 1
      push_cast
      ring
    have he : c e t = Real.cos (x+y) := by
      unfold c e x y
      congr 1
      push_cast
      ring
    rw [ha,hb,hd,he]
    have hx := Real.two_mul_sin_mul_sin x x
    have hy := Real.two_mul_sin_mul_sin y y
    simp only [sub_self, Real.cos_zero] at hx hy
    change (Real.sin x - Real.sin y)^2 = _
    linarith only [hx,hy,Real.two_mul_sin_mul_sin x y]
  unfold Time.timeMeasure Time.timeInterval
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le T.property.le, h]
  have hc (k : ℤ) : Continuous (c k) := by unfold c; fun_prop
  have hz (k : ℤ) (hk : k ≠ 0) : (∫ t in (0 : ℝ)..T.val, c k t) = 0 :=
    cosZero T.property hk
  have ia := ((hc a).div_const 2).intervalIntegrable (0 : ℝ) T.val (μ := volume)
  have ib := ((hc b).div_const 2).intervalIntegrable (0 : ℝ) T.val (μ := volume)
  have id' := (hc d).intervalIntegrable (0 : ℝ) T.val (μ := volume)
  have ie := (hc e).intervalIntegrable (0 : ℝ) T.val (μ := volume)
  have io : IntervalIntegrable (fun _ => (1 : ℝ)) volume 0 T.val := intervalIntegrable_const
  rw [intervalIntegral.integral_add (((io.sub ia).sub ib).sub id') ie,
    intervalIntegral.integral_sub ((io.sub ia).sub ib) id',
    intervalIntegral.integral_sub (io.sub ia) ib, intervalIntegral.integral_sub io ia,
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    hz a (by unfold a; omega), hz b (by unfold b; omega),
    hz d (by unfold d; omega), hz e (by unfold e; omega), intervalIntegral.integral_const]
  simp

theorem sineCounterexample : Simon.oscillations.{u,v} := by
  intro T X _ _ _ B _ _ _ i hi x hx
  let μ := Time.timeMeasure T
  let : IsFiniteMeasure μ := by
    unfold μ Time.timeMeasure Time.timeInterval
    infer_instance
  let f := fun (n : ℕ) (t : ℝ) => wave T.val n t • x
  let g := fun n => i ∘ f n
  have cf (n) : Continuous (f n) := by unfold f wave; fun_prop
  have cg (n) : Continuous (g n) := i.continuous.comp (cf n)
  have hb (n) (t : ℝ) : ‖wave T.val n t‖ ≤ 1 := Real.abs_sin_le_one _
  have bg (n t) : ‖g n t‖ ≤ ‖i x‖ := by
    simp only [g, Function.comp_apply, f, map_smul, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb n t)
  have mg (n) (q : ℝ≥0∞) : MemLp (g n) q μ :=
    MemLp.of_bound (cg n).aestronglyMeasurable _ (Eventually.of_forall (bg n))
  have energy (n m) (hn : n ≠ m) :
      (∫ t, ‖(g n - g m) t‖ ^ 2 ∂μ) = T.val * ‖i x‖ ^ 2 := by
    calc
      _ = ∫ t, (wave T.val n t - wave T.val m t)^2 * ‖i x‖^2 ∂μ := by
        apply integral_congr_ae
        filter_upwards with t
        simp only [Pi.sub_apply,g,Function.comp_apply,f,map_smul,← sub_smul,
          norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      _ = _ := by rw [integral_mul_const, waveEnergy T hn]
  refine ⟨fun n => ?_, fun n m hnm => ?_, ?_⟩
  · have H : ∀ᵐ t ∂μ, ‖f n t‖ ≤ ‖x‖ := by
      filter_upwards with t
      rw [show f n t = wave T.val n t • x from rfl, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb n t)
    change MemLp (f n) ∞ μ ∧ eLpNorm (f n) ∞ μ ≤ _
    rw [eLpNorm_exponent_top (cf n).aestronglyMeasurable]
    exact ⟨MemLp.of_bound (cf n).aestronglyMeasurable _ H, eLpNormEssSup_le_of_ae_bound H⟩
  · change eLpNorm (g n - g m) 2 μ = _
    rw [((mg n 2).sub (mg m 2)).eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, energy n m hnm, ← one_div,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul T.property.le, Real.sqrt_sq (norm_nonneg _)]
  · let V := fun n => (mg n 1).toLp (g n)
    have hv (n) : ⇑(V n) =ᵐ[μ] g n := (mg n 1).coeFn_toLp
    refine ⟨V,hv,fun h => ?_⟩
    obtain ⟨z,_,φ,hφ,hz⟩ := h.tendsto_subseq (x := V) (fun n => subset_closure (mem_range_self n))
    have hp : 0 < ‖i x‖ := norm_pos_iff.mpr (fun h0 => hx (hi (h0.trans (map_zero i).symm)))
    have ht := T.property
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq (T.val * ‖i x‖ / 2) (by positivity)
    let n := φ N
    let m := φ (N+1)
    have hnm : n ≠ m := (hφ (Nat.lt_succ_self N)).ne
    have hd : dist (V n) (V m) < T.val * ‖i x‖ / 2 :=
      hN N le_rfl (N+1) (Nat.le_succ N)
    have h1 := ((mg n 1).sub (mg m 1)).integrable le_rfl
    rw [Lp.dist_def, eLpNorm_congr_ae ((hv n).sub (hv m)),
      eLpNorm_one_eq_lintegral_enorm h1.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_enorm h1.aestronglyMeasurable] at hd
    have h2 : MemLp (g n - g m) (↑(2 : ℕ)) μ := (mg n _).sub (mg m _)
    have hle : (∫ t, ‖(g n - g m) t‖ ^ 2 ∂μ) ≤
        ∫ t, (2 * ‖i x‖) * ‖(g n - g m) t‖ ∂μ := by
      apply integral_mono (h2.integrable_norm_pow (by decide)) (h1.norm.const_mul _)
      intro t
      simp only [Pi.sub_apply, sq]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
        (by rw [two_mul]; exact add_le_add (bg n t) (bg m t))) (norm_nonneg _)
    rw [energy n m hnm, integral_const_mul] at hle
    nlinarith only [hle, mul_lt_mul_of_pos_left hd hp]

end FourVolumes.EQ01
