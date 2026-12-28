import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.TransportPotential
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.TransportGauge
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D02_08

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace FourVolumeAnalysis.AN09
open FreeTransportSpec WaveSpec TransportPotentialSpec
namespace Potential
theorem sq (f : Space) : (∫ x, ‖f x‖ ^ 2) = ‖f‖ ^ 2 := by
  apply Complex.ofReal_injective
  have he := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f
  rw [L2.inner_def] at he
  rw [← integral_complex_ofReal, Complex.ofReal_pow]
  refine Eq.trans ?_ he
  exact integral_congr_ae (Eventually.of_forall fun x => by
    dsimp only; rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl)

variable {v : ℝ → ℝ}

theorem energy_of_translation (hv : Continuous v) (hc : HasCompactSupport v)
    (B : operatorType) (k : SymmetricSpec.selfAdjoint B) (F : Space →L[ℂ] Space)
    (h : ∀ t (f : Space), ∀ᵐ x ∂volume,
      ‖F (waveEvolutionValue B k (-t) f) x‖ ^ 2 = |v x| * ‖f (x-t)‖ ^ 2) :
    energy v B k F := by
  intro f
  let g := fun t x : ℝ => |v x| * ‖f (x-t)‖ ^ 2
  have e (t : ℝ) : ‖F (waveEvolutionValue B k (-t) f)‖ ^ 2 = ∫ x, g t x :=
    (sq _).symm.trans (integral_congr_ae (h t f))
  have fi : Integrable (fun x => ‖f x‖ ^ 2) volume :=
    MemLp.integrable_norm_pow (p := 2) (by simpa using Lp.memLp f) (by decide)
  have gi (x : ℝ) : (∫ t, g t x) = |v x| * ‖f‖ ^ 2 := by
    unfold g
    rw [integral_const_mul, integral_sub_left_eq_self (fun x => ‖f x‖ ^ 2), sq]
  have gm : Measurable (Function.uncurry g) :=
    (hv.abs.measurable.comp measurable_snd).mul
      (((Lp.stronglyMeasurable f).measurable.comp (measurable_snd.sub measurable_fst)).norm.pow_const (2 : ℕ))
  have ig : Integrable (Function.uncurry g) (volume.prod volume) := by
    apply (integrable_prod_iff' gm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun x => (fi.comp_sub_left x).const_mul |v x|, ?_⟩
    have hn (x t : ℝ) : ‖Function.uncurry g (t,x)‖ = g t x :=
      Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))
    simp_rw [hn, gi]
    exact (hv.integrable_of_hasCompactSupport hc).abs.mul_const _
  simp_rw [e]
  refine ⟨ig.integral_prod_left, ?_⟩
  rw [integral_integral_swap ig]
  simp_rw [gi, integral_mul_const]

theorem noncompact (hv : Continuous v) (V : Space →L[ℂ] Space)
    (hV : ∀ f, ⇑(V f) =ᵐ[volume] fun x => (v x : ℂ) * f x)
    (hne : v ≠ 0) : ¬ IsCompactOperator V := by
  intro h
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
  obtain ⟨c,hc,hcx⟩ := exists_between (abs_pos.mpr (show v x ≠ 0 from hx))
  obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_lt continuous_const hv.abs).mem_nhds hcx)
  obtain ⟨u,hu,hi,_⟩ := exists_seq_strictMono_tendsto' (ha.trans hb)
  let s := fun n => Ioo (u n) (u (n+1))
  have test (n : ℕ) : ∃ f : Space, ‖f‖ = 1 ∧ ∀ᵐ y ∂volume, y ∉ s n → f y = 0 := by
    have ht : volume (s n) ≠ ⊤ := measure_Ioo_lt_top.ne
    let g : Space := indicatorConstLp 2 (show MeasurableSet (s n) from measurableSet_Ioo) ht 1
    have hg : 0 < ‖g‖ := by
      have hp : 0 < volume.real (s n) := by
        unfold s
        rw [Real.volume_real_Ioo]
        exact lt_max_of_lt_left (sub_pos.mpr (hu (Nat.lt_succ_self n)))
      unfold g
      rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
      exact mul_pos (by simp) (Real.rpow_pos_of_pos hp _)
    refine ⟨‖g‖⁻¹ • g, by rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hg.ne'], ?_⟩
    have he : ∀ᵐ y ∂volume, y ∉ s n → g y = 0 := indicatorConstLp_coeFn_notMem
    filter_upwards [he, Lp.coeFn_smul ‖g‖⁻¹ g] with y hy hz
    intro hn
    simp [hz,hy hn]
  choose f hf hz using test
  have sep (i j : ℕ) (hij : i < j) : c ≤ dist (V (f i)) (V (f j)) := by
    rw [dist_eq_norm]
    have le : ‖c • f i‖ ≤ ‖V (f i) - V (f j)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [Lp.coeFn_smul c (f i), Lp.coeFn_sub (V (f i)) (V (f j)),
        hV (f i), hV (f j), hz i, hz j] with y h1 h2 h3 h4 h5 h6
      rw [h1,h2, Pi.sub_apply, h3,h4, Pi.smul_apply]
      by_cases hy : y ∈ s i
      · have hj : y ∉ s j := fun hh => (hy.2.trans_le (hu.monotone hij)).not_ge hh.1.le
        have cy : c < |v y| := hs ⟨(hi i).1.trans hy.1,hy.2.trans (hi _).2⟩
        simpa [h6 hj,norm_smul,norm_mul,abs_of_pos hc] using
          mul_le_mul_of_nonneg_right cy.le (norm_nonneg (f i y))
      · simp [h5 hy]; positivity
    simpa [norm_smul, hf, abs_of_pos hc] using le
  obtain ⟨K,hK,hsub⟩ := h.image_closedBall_subset_compact 1
  obtain ⟨_,_,φ,hφ,ht⟩ := hK.tendsto_subseq (x := fun n => V (f n))
    (fun n => hsub ⟨f n,by simp [Metric.mem_closedBall,hf],rfl⟩)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq c hc
  exact (sep _ _ (hφ (Nat.lt_succ_self N))).not_gt (hN N le_rfl (N+1) (Nat.le_succ N))

def signed (r : ℝ) := Real.sign r * Real.sqrt |r|

lemma signed_abs (r : ℝ) : |signed r| = Real.sqrt |r| := by
  rcases lt_trichotomy r 0 with h|h|h
  · simp [signed, Real.sign_of_neg h, abs_of_nonneg (Real.sqrt_nonneg _)]
  · simp [signed,h]
  · simp [signed, Real.sign_of_pos h, abs_of_nonneg (Real.sqrt_nonneg _)]

lemma signed_mul (r : ℝ) : signed r * Real.sqrt |r| = r := by
  rw [signed, mul_assoc, ← pow_two, Real.sq_sqrt (abs_nonneg _)]
  rcases lt_trichotomy r 0 with h|h|h
  · simp [Real.sign_of_neg h, abs_of_neg h]
  · simp [h]
  · simp [Real.sign_of_pos h, abs_of_pos h]

theorem factor (V F G : Space →L[ℂ] Space)
    (hV : ∀ f, ⇑(V f) =ᵐ[volume] fun x => (v x : ℂ) * f x)
    (hF : ∀ f, ⇑(F f) =ᵐ[volume] fun x => (Real.sqrt |v x| : ℂ) * f x)
    (hG : ∀ f, ⇑(G f) =ᵐ[volume] fun x => (signed (v x) : ℂ) * f x) :
    (ContinuousLinearMap.adjoint G).comp F = V := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro g
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF f, hG g, hV f] with x hf hg hv
  simp only [RCLike.inner_apply, hf, hg, hv, map_mul, Complex.conj_ofReal]
  have e : (signed (v x) : ℂ) * Real.sqrt |v x| = (v x : ℂ) := by
    rw [← Complex.ofReal_mul, signed_mul]
  linear_combination (g x * (starRingEnd ℂ) (f x)) * e

theorem smooth {B : operatorType} {k : SymmetricSpec.selfAdjoint B} {F : Space →L[ℂ] Space}
    (h : energy v B k F) : D02_08Spec.smooth B k F (Real.sqrt (∫ x, |v x|)) := by
  intro x
  rw [Real.sq_sqrt (integral_nonneg fun y => abs_nonneg (v y))]
  exact ⟨(h x).1, (h x).2.le⟩

end Potential
open Potential

theorem transportPotential : TransportPotentialSpec.statement := by
  intro v hv hc V hV
  have cv := hv.continuous
  refine ⟨noncompact cv V hV, ?_⟩
  intro A h k graph
  obtain ⟨c, bound⟩ := hc.exists_bound_of_continuous cv
  have rb (x : ℝ) : Real.sqrt |v x| ≤ Real.sqrt c :=
    Real.sqrt_le_sqrt (by simpa using bound x)
  have rm : Measurable (fun x => Real.sqrt |v x|) := cv.abs.sqrt.measurable
  have sm : Measurable (fun x => Real.sign (v x)) := by
    unfold Real.sign
    exact Measurable.ite (measurableSet_lt cv.measurable measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const cv.measurable)
        measurable_const measurable_const)
  obtain ⟨F,hF⟩ := Gauge.mult (fun x => (Real.sqrt |v x| : ℂ))
    ⟨Complex.measurable_ofReal.comp rm, Real.sqrt c, fun x => by
      simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using rb x⟩
  obtain ⟨G,hG⟩ := Gauge.mult (fun x => (signed (v x) : ℂ))
    ⟨Complex.measurable_ofReal.comp (sm.mul rm), Real.sqrt c, fun x => by
      simpa [signed_abs] using rb x⟩
  have fac := factor V F G hV hF hG
  have ef : energy v operatorValue k F := by
    apply energy_of_translation cv hc
    intro t f
    filter_upwards [hF (waveEvolutionValue operatorValue k (-t) f),
      freeTransportTranslation k t f] with x hx ht
    simp [hx,ht,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
      Real.sq_sqrt (abs_nonneg _)]
  have eg : energy v A h G := by
    obtain ⟨M,hm,hs⟩ := Gauge.unit cv hc
    have eq : A = Gauge.A M := by
      apply LinearPMap.eq_of_eq_graph
      apply SetLike.ext
      rintro ⟨f,g⟩
      exact (graph f g).trans (Gauge.identity M V hs hV cv hc f g).symm
    subst A
    apply energy_of_translation cv hc
    intro t f
    have e : waveEvolutionValue (Gauge.A M) h (-t) f =
        M (Gauge.T t (M.symm f)) := Gauge.group M (-t) f
    rw [e]
    filter_upwards [hG (M (Gauge.T t (M.symm f))), hm (Gauge.T t (M.symm f)),
      Gauge.translated M hs t f] with x hx hy hz
    simp [hx,hy,hz,TransportGaugeSpec.phase,Complex.norm_exp,
      signed_abs,mul_pow,Real.sq_sqrt (abs_nonneg _)]
  refine ⟨F,G,hF,hG,fac,ef,eg,?_⟩
  have dom : A.domain = operatorValue.domain := by
    ext f
    rw [LinearPMap.mem_domain_iff, LinearPMap.mem_domain_iff]
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨_, (graph f g).mp hg⟩
    · rintro ⟨g,hg⟩
      exact ⟨g + V f, (graph f _).mpr (by simpa using hg)⟩
  apply completeWavesOfSmooth A h operatorValue k G F _ _ dom _
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (smooth eg) (smooth ef)
  rw [fac]
  intro x
  apply (graph _ _).mpr
  simp

end FourVolumeAnalysis.AN09
