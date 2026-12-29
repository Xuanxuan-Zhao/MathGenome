import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.FormContinuity
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.FormResolvent
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.TimeSmoothing
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
noncomputable section
namespace FourVolumes.EQ01.FormContinuity
open Forms Triple OperatorForm Time
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : {t : ℝ // 0 < t}}
local notation "νT" => timeMeasure T

private lemma solution (i : HilbertTriple ℝ V H) (a : Form ℝ V V)
    {α : ℝ} (hα : 0 < α) (hc : ∀ v, α * ‖v‖ ^ 2 ≤ a v v) :
    ∃ P : H →L[ℝ] V, ∀ h v, a v = j i h ↔ v = P h := by
  choose p hp using fun h => C07_01.lax_milgram ℝ V a α hα hc (j i h)
  let L : H →ₗ[ℝ] V := {
    toFun := p
    map_add' := fun x y => ((hp _).2.2 _ (by rw [map_add, (hp x).1, (hp y).1, map_add])).symm
    map_smul' := fun c x => ((hp _).2.2 _ (by simp only [RingHom.id_apply, map_smul, (hp x).1])).symm }
  refine ⟨L.mkContinuous (α⁻¹ * ‖j i‖) (fun h => (hp h).2.1.trans ?_), ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((j i).le_opNorm h) (by positivity)
  · exact fun h v => ⟨(hp h).2.2 v, fun e => e.symm ▸ (hp h).1⟩

private lemma closedTime :
    νT = volume.restrict (Icc 0 T.val) :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc

private lemma sqInt {w : ℝ → H} (hw : Continuous w) :
    Integrable (fun t => ‖w t‖ ^ 2) νT := by
  rw [closedTime]
  exact (hw.norm.pow 2).integrableOn_Icc

private lemma square {w : ℝ → H} (hw : Continuous w) :
    (∫ t, ‖w t‖ ^ 2 ∂νT) = (eLpNorm w 2 νT).toReal ^ 2 := by
  have h : MemLp w 2 νT :=
    (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mpr (sqInt hw)
  rw [← Lp.norm_toLp w h, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with t ht
  rw [ht, real_inner_self_eq_norm_sq]

private lemma energy (P : H →L[ℝ] V) (L : H →L[ℝ] H)
    (hs : ∀ x y, ⟪L x, y⟫_ℝ = ⟪L y, x⟫_ℝ)
    (α : ℝ) (hc : ∀ x, α * ‖P x‖ ^ 2 ≤ ⟪L x, x⟫_ℝ)
    {w : ℝ → H} (hw : ContDiff ℝ ∞ w) {t : ℝ} (ht : t ∈ Icc 0 T.val) :
    T.val * (α * ‖P (w t)‖ ^ 2) ≤
      ‖L‖ * (eLpNorm w 2 νT).toReal ^ 2 +
      T.val * ((eLpNorm w 2 νT).toReal ^ 2 + (eLpNorm (L ∘ deriv w) 2 νT).toReal ^ 2) := by
  let d := L ∘ deriv w
  have hd : Continuous d := L.continuous.comp (hw.continuous_deriv (by simp))
  let D := fun x => 2 * ⟪d x, w x⟫_ℝ
  have hD : Continuous D := continuous_const.mul (hd.inner hw.continuous)
  let E := fun x => ⟪L (w x), w x⟫_ℝ
  have hE (x : ℝ) : HasDerivAt E (D x) x := by
    have h := (hw.differentiable (by simp) x).hasDerivAt
    have k := HasDerivAt.inner ℝ (L.hasFDerivAt.comp_hasDerivAt x h) h
    simp only [Function.comp_apply, hs (w x) (deriv w x), ← two_mul] at k
    exact k
  let C := (∫ x, ‖w x‖ ^ 2 ∂νT) + ∫ x, ‖d x‖ ^ 2 ∂νT
  have step (s : ℝ) (hs' : s ∈ Icc 0 T.val) :
      α * ‖P (w t)‖ ^ 2 ≤ ‖L‖ * ‖w s‖ ^ 2 + C := by
    have hb : E t - E s ≤ C := by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hE x)
        (hD.intervalIntegrable s t)]
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
      have sub : uIoc s t ⊆ Icc 0 T.val := fun x hx =>
        ⟨(le_min hs'.1 ht.1).trans hx.1.le, hx.2.trans (max_le hs'.2 ht.2)⟩
      have int : Integrable (fun x => ‖D x‖) νT := by
        rw [closedTime]
        exact hD.norm.integrableOn_Icc
      calc
        _ ≤ ∫ x, ‖D x‖ ∂νT := by
          rw [closedTime] at int ⊢
          exact setIntegral_mono_set int (ae_of_all _ fun _ => norm_nonneg _)
            (ae_of_all _ sub)
        _ ≤ C := by
          unfold C
          rw [← integral_add (sqInt hw.continuous) (sqInt hd)]
          apply integral_mono int ((sqInt hw.continuous).add (sqInt hd))
          intro x
          change ‖2 * ⟪d x, w x⟫_ℝ‖ ≤ ‖w x‖ ^ 2 + ‖d x‖ ^ 2
          rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
          nlinarith [norm_inner_le_norm (𝕜 := ℝ) (d x) (w x), sq_nonneg (‖d x‖ - ‖w x‖)]
    have hi : E s ≤ ‖L‖ * ‖w s‖ ^ 2 := by
      rw [sq, ← mul_assoc]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (L.le_opNorm _) (norm_nonneg _))
    exact (hc _).trans (show E t ≤ _ by linarith)
  have mass : (νT).real univ = T.val := by
    rw [closedTime]
    simp [Measure.real, T.property.le]
  have h := integral_mono_ae (integrable_const (μ := νT) (α * ‖P (w t)‖ ^ 2))
    (((sqInt hw.continuous).const_mul ‖L‖).add (integrable_const C)) (by
      filter_upwards [ae_restrict_mem (show MeasurableSet (timeInterval T) from measurableSet_Ioo)]
        with s hs'
      exact step s ⟨hs'.1.le, hs'.2.le⟩)
  simp only [Pi.add_apply] at h
  rw [integral_const, integral_add ((sqInt hw.continuous).const_mul ‖L‖) (integrable_const C),
    integral_const_mul, integral_const, mass, smul_eq_mul, smul_eq_mul] at h
  unfold C at h
  rw [square hw.continuous, square hd] at h
  exact h

private lemma differences {v : ℕ → ℝ → H} {f : ℝ → H}
    (h : Tendsto (fun n => eLpNorm (v n - f) 2 νT) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => (eLpNorm (v p.1 - v p.2) 2 νT).toReal ^ 2)
      atTop (𝓝 0) := by
  have h' : Tendsto (fun p : ℕ × ℕ => eLpNorm (v p.1 - v p.2) 2 νT)
      atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    have b := (h.comp (tendsto_fst (g := (atTop : Filter ℕ)))).add (h.comp tendsto_snd)
    rw [zero_add] at b
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b
      (fun _ => bot_le) (fun p => ?_)
    change eLpNorm _ 2 νT ≤ eLpNorm (v p.1 - f) 2 νT + eLpNorm (v p.2 - f) 2 νT
    rw [← sub_sub_sub_cancel_right (v p.1) (v p.2) f]
    exact eLpNorm_sub_le (by norm_num)
  simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h').pow 2

universe v w
theorem continuity : Spec.continuityType.{v,w} := by
  intro V _ _ _ H _ _ _ i a ha T u f hu hf hg
  obtain ⟨hs, α, hα, hc⟩ := ha
  obtain ⟨P,hP⟩ := solution i a hα hc
  let L := i.val.comp P
  have eq : L ∘ f =ᵐ[timeMeasure T] u := by
    filter_upwards [hg] with t ht
    obtain ⟨v, hv, he⟩ := (mem_part_graph i a _ _).mp ht
    rw [(hP _ _).mp he] at hv
    exact hv
  have pair (x y : H) : ⟪L x, y⟫_ℝ = a (P y) (P x) := by
    rw [(hP y _).mpr rfl]
    rfl
  have sym (x y : H) : ⟪L x, y⟫_ℝ = ⟪L y, x⟫_ℝ := by rw [pair, pair, hs]
  have co (x : H) : α * ‖P x‖ ^ 2 ≤ ⟪L x, x⟫_ℝ := by rw [pair]; exact hc _
  obtain ⟨_,g,hg',hd⟩ := hu
  have hd' : HasTimeDeriv T (L ∘ f) g := by
    refine ⟨hd.1.congr eq.symm, hd.2.1, fun η hη => ?_⟩
    rw [← hd.2.2 η hη]
    congr 1
    apply integral_congr_ae
    filter_upwards [eq] with t ht
    rw [ht]
  obtain ⟨z,hz,hf',hdz⟩ := timeSmoothing T L f g hf hg' hd'
  let F := fun n => P ∘ z n
  have c : UniformCauchySeqOn F atTop (Icc 0 T.val) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε he
    have a1 := differences hf'
    have a2 := differences hdz
    have b := (a1.const_mul ‖L‖).add ((a1.add a2).const_mul T.val)
    simp only [zero_add, mul_zero] at b
    have ht := T.property
    obtain ⟨⟨l,k⟩,h⟩ := eventually_atTop.1 (b.eventually
      (gt_mem_nhds (show 0 < T.val * (α * ε ^ 2) by positivity)))
    refine ⟨max l k, fun m hm n hn t ht' => ?_⟩
    have r := h (m,n) ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hn⟩
    have e := energy (w := z m - z n) P L sym α co ((hz m).sub (hz n)) ht'
    have de : L ∘ deriv (z m - z n) = L ∘ deriv (z m) - L ∘ deriv (z n) := by
      ext x
      simp only [Function.comp_apply, Pi.sub_apply,
        deriv_sub ((hz m).differentiable (by simp) x) ((hz n).differentiable (by simp) x), map_sub]
    rw [de, Pi.sub_apply, map_sub] at e
    rw [dist_eq_norm]
    by_contra! hle
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hle 2) hα.le) ht.le)) (e.trans_lt r)
  let r := fun t => limUnder atTop (fun n => F n t)
  have hr : ∀ t ∈ Icc 0 T.val, Tendsto (fun n => F n t) atTop (𝓝 (r t)) :=
    fun t ht => tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (c.cauchySeq ht))
  refine ⟨r, (c.tendstoUniformlyOn_of_tendsto hr).continuousOn
    (Eventually.frequently (Eventually.of_forall fun n =>
      (P.continuous.comp (hz n).continuous).continuousOn)), ?_⟩
  obtain ⟨k,hk,hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hf').exists_seq_tendsto_ae
  filter_upwards [eq, hae, ae_restrict_mem (show MeasurableSet (Time.timeInterval T)
    from measurableSet_Ioo)] with t he ht hm
  have e : r t = P (f t) := tendsto_nhds_unique
    ((hr t ⟨hm.1.le, hm.2.le⟩).comp hk.tendsto_atTop) (P.continuous.continuousAt.tendsto.comp ht)
  rw [e]
  exact he

end FourVolumes.EQ01.FormContinuity
