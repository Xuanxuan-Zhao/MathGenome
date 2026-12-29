import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWeightedDensity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTConfinement
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SmoothConvolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.UniformIntegrable

noncomputable section
open MeasureTheory Filter Topology Metric A056.Smoothing
open scoped ENNReal ContDiff RealInnerProductSpace
namespace A056.OT
variable {d : ℕ}
private abbrev moll {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E d → F) := smooth (byFunction Set.univ g)

private lemma moll_reg {g : E d → ℝ} {G : E d → E d} (h : WeakGradientL2Loc g G)
    {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (moll g t) ∧ gradient (moll g t) = moll G t := by
  have hg : LocallyIntegrable g := locallyIntegrable_iff.mpr fun s hs => by
    haveI : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hs.measure_lt_top.ne
    exact (h.1 s hs).1.integrable (by norm_num)
  have hG : LocallyIntegrable G := locallyIntegrable_iff.mpr fun s hs => by
    haveI : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hs.measure_lt_top.ne
    exact (h.1 s hs).2.integrable (by norm_num)
  have hr := (functionSmooth Set.univ g isOpen_univ (hg.locallyIntegrableOn _)).1 t ht
  constructor
  · simpa [inside, moll, contDiffOn_univ] using hr.1
  funext x
  apply ext_inner_right ℝ
  intro v
  let φ := fun y => scaledMollifier d t (x-y)
  have hs := (scaledMollifier_properties d t ht).1
  have hp : ContDiff ℝ ∞ φ := hs.comp (contDiff_const.sub contDiff_id)
  have hc : HasCompactSupport φ := (isCompact_closedBall x t).of_isClosed_subset
    (isClosed_tsupport _) (kernel_support ht x)
  have hi := hG.integrable_smul_left_of_hasCompactSupport hp.continuous hc
  rw [inner_gradient_left]
  change diff [v] (moll g t) x = _
  rw [hr.2 [v] x (Set.subset_univ _), real_inner_comm v]
  simp only [moll, smooth, byFunction, Measure.restrict_univ]
  change _ = innerSL ℝ v (∫ y, φ y • G y)
  rw [← (innerSL ℝ v).integral_comp_comm hi]
  simp only [map_smul, innerSL_apply_apply, ← real_inner_comm v, smul_eq_mul, h.2 v φ hp hc]
  have hd := congrFun (diff_reflect [v] hs x)
  simp only [diff, List.length_cons, List.length_nil, zero_add, pow_one, neg_one_mul] at hd
  simp [φ, diff, hd]


private def cut (d n : ℕ) : ContDiffBump (0 : E d) :=
  ⟨n + 1, 2 * (n + 1), by positivity, by linarith [Nat.cast_nonneg (α := ℝ) n]⟩

private lemma cut_bound (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n x,
    ‖gradient (cut d n) x‖ ≤ (1 / ((n : ℝ) + 1)) * C := by
  let b := cut d 0
  have hb : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨C,hC⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hb.continuous_fderiv (by simp))
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun n x => ?_⟩
  let a := 1 / ((n : ℝ) + 1)
  have ha : 0 < a := by unfold a; positivity
  have he : (cut d n : E d → ℝ) = fun y => b (a • y) := by
    funext y
    have hr : (2 * ((n : ℝ) + 1)) / (n + 1) = 2 := mul_div_cancel_right₀ _ (by positivity)
    simp [ContDiffBump.apply,b,cut,hr,a,one_div]
  rw [gradient, LinearIsometryEquiv.norm_map, he]
  have hd := ((hb.differentiable (by simp) (a • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul a))
  erw [hd.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_comm a C]
  exact mul_le_mul (hC _) (mul_le_of_le_one_right ha.le
    (ContinuousLinearMap.norm_id_le)) (by positivity) ((norm_nonneg _).trans (hC 0))

private lemma cut_tail {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure (E d)} [IsFiniteMeasure μ] {f : E d → F} (hf : MemLp f 2 μ) :
    Tendsto (fun n => eLpNorm ((cut d n : E d → ℝ) • f - f) 2 μ) atTop (𝓝 0) := by
  let s := fun n : ℕ => (closedBall (0 : E d) ((n : ℝ)+1))ᶜ
  have hs (n) : MeasurableSet (s n) := measurableSet_closedBall.compl
  have hmono : Antitone s := fun i j hij => Set.compl_subset_compl.mpr
    (closedBall_subset_closedBall (by gcongr))
  have he : (⋂ n, s n) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt (dist x 0)
    exact Set.mem_iInter.mp hx n (mem_closedBall.mpr (by linarith))
  have ht := tendsto_measure_iInter_atTop (μ := μ) (s := s)
    (fun i => (hs i).nullMeasurableSet) hmono ⟨0,measure_ne_top _ _⟩
  rw [he,measure_empty] at ht
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,h⟩ := hf.eLpNorm_indicator_le (by norm_num) (by simp) hε
  filter_upwards [ENNReal.tendsto_nhds_zero.mp ht δ hδ] with n hn
  refine le_trans (eLpNorm_mono (((cut d n).continuous.aestronglyMeasurable.smul
    hf.aestronglyMeasurable).sub hf.aestronglyMeasurable) ?_) (h (s n) (hs n).nullMeasurableSet hn)
  intro x
  change ‖cut d n x • f x - f x‖ ≤ _
  by_cases hx : x ∈ s n
  · rw [Set.indicator_of_mem hx, show cut d n x • f x - f x = (cut d n x - 1) • f x by rw [sub_smul, one_smul], norm_smul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(cut d n).nonneg' x, (cut d n).le_one (x := x)]
  · rw [(cut d n).one_of_mem_closedBall (by exact not_not.mp hx), one_smul, sub_self,
      norm_zero]
    exact norm_nonneg _

private lemma weighted_local {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : E d → F}
    (hf : ∀ s, IsCompact s → MemLp f 2 (volume.restrict s))
    {μ : Measure (E d)} {c : ℝ≥0∞} (hc : c ≠ ⊤) (hμ : μ ≤ c • volume)
    {s : Set (E d)} (hs : IsCompact s) :
    Tendsto (fun t => eLpNorm (moll f t - f) 2 (μ.restrict s)) (𝓝[>] 0) (𝓝 0) := by
  have h := localLp Set.univ f 2 isOpen_univ (by norm_num) (by simp)
    (fun K hK _ => hf K hK) s hs (Set.subset_univ _)
  have hm : μ.restrict s ≤ c • volume.restrict s := by
    rw [← Measure.restrict_smul]
    exact Measure.restrict_mono Set.Subset.rfl hμ
  have ht := ENNReal.Tendsto.const_mul (a := c ^ (1 / (2 : ℝ≥0∞)).toReal) h
    (.inr (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hc))
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun _ => eLpNorm_le_of_measure_le_smul hm)

private lemma cut_conv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure (E d)} [IsFiniteMeasure μ] {f : E d → F} (hf : MemLp f 2 μ)
    {u : ℕ → E d → F} (hu : ∀ n, Continuous (u n))
    (ht : Tendsto (fun n => eLpNorm (u n - f) 2 (μ.restrict (tsupport (cut d n))))
      atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((cut d n : E d → ℝ) • u n - f) 2 μ) atTop (𝓝 0) := by
  have h := ht.add (cut_tail hf)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) fun n => ?_
  let b : E d → ℝ := cut d n
  have he : b • u n - f = b • (u n - f) + (b • f - f) := by rw [smul_sub]; abel
  change eLpNorm (b • u n - f) 2 μ ≤ _
  rw [he]
  refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ le_rfl)
  have ha : AEStronglyMeasurable (b • (u n - f)) μ :=
    (cut d n).continuous.aestronglyMeasurable.smul
      ((hu n).aestronglyMeasurable.sub hf.aestronglyMeasurable)
  have hs : Function.support (b • (u n - f)) ⊆ tsupport b := by
    intro x hx
    apply subset_tsupport
    intro hz
    exact hx (show b x • (u n - f) x = 0 by rw [hz,zero_smul])
  rw [← eLpNorm_restrict_eq_of_support_subset ha hs]
  refine eLpNorm_mono ha.restrict fun x => ?_
  change ‖cut d n x • (u n - f) x‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (cut d n).nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) (cut d n).le_one

private lemma cut_deriv {μ : Measure (E d)} {f : E d → ℝ} (hf : MemLp f 2 μ)
    {u : ℕ → E d → ℝ} (hu : ∀ n, Continuous (u n))
    (ht : Tendsto (fun n => eLpNorm (u n - f) 2 (μ.restrict (tsupport (cut d n))))
      atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (u n • gradient (cut d n)) 2 μ) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := cut_bound d
  have ha := ENNReal.tendsto_ofReal
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const C)
  rw [zero_mul, ENNReal.ofReal_zero] at ha
  have h := ENNReal.Tendsto.mul ha (Or.inr (show 0 + eLpNorm f 2 μ ≠ ⊤ by
    rw [zero_add]; exact hf.ne)) (ht.add_const (eLpNorm f 2 μ)) (Or.inr (by simp))
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) fun n => ?_
  let b : E d → ℝ := cut d n
  have hc : ContDiff ℝ ∞ b := (cut d n).contDiff
  have hg : Continuous (gradient b) :=
    (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp (hc.continuous_fderiv (by simp))
  have hm : AEStronglyMeasurable (u n • gradient b) μ :=
    ((hu n).smul hg).aestronglyMeasurable
  have hs : Function.support (u n • gradient b) ⊆ tsupport b := by
    intro x hx
    apply tsupport_fderiv_subset ℝ
    apply subset_tsupport
    intro hz
    apply hx
    change u n x • gradient b x = 0
    rw [gradient,hz,map_zero,smul_zero]
  change eLpNorm (u n • gradient b) 2 μ ≤ _
  rw [← eLpNorm_restrict_eq_of_support_subset hm hs]
  have he : ∀ᵐ x ∂μ.restrict (tsupport b),
      ‖(u n • gradient b) x‖ ≤ 1 / ((n : ℝ) + 1) * C * ‖u n x‖ := by
    apply ae_of_all
    intro x
    change ‖u n x • gradient b x‖ ≤ _
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hb n x) (norm_nonneg _)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm.restrict he 2).trans
    (mul_le_mul_of_nonneg_left ?_ bot_le)
  calc
    _ = eLpNorm (u n - f + f) 2 (μ.restrict (tsupport b)) := by rw [sub_add_cancel]
    _ ≤ _ := (eLpNorm_add_le (by norm_num)).trans
      (add_le_add le_rfl (eLpNorm_restrict_le _ _ _ _))

theorem weightedDensity : Spec.weightedDensity := by
  intro d K hK V hV hc h₀ hfin γ g G hw hg hG
  obtain ⟨C,hC⟩ := quadraticLowerBound hK hV hc
  let c := (gibbsMass V)⁻¹ * ENNReal.ofReal (Real.exp C)
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr h₀.ne') ENNReal.ofReal_ne_top
  have hγ : γ ≤ c • volume := by
    have hle : (euclideanVolume d).withDensity (fun x => ENNReal.ofReal (Real.exp (-V x))) ≤
        ENNReal.ofReal (Real.exp C) • euclideanVolume d := by
      rw [← withDensity_const]
      apply withDensity_mono
      refine ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      linarith [hC x, show 0 ≤ K / 4 * ‖x‖ ^ 2 by positivity]
    unfold c
    rw [mul_smul]
    intro s
    exact mul_le_mul_of_nonneg_left (hle s) bot_le
  let ε := fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let ν := fun n => γ.restrict (tsupport (cut d n))
  have hex (n : ℕ) : ∃ t : ℝ, 0 < t ∧ eLpNorm (moll g t - g) 2 (ν n) ≤ ε n ∧
      eLpNorm (moll G t - G) 2 (ν n) ≤ ε n := by
    have hs : IsCompact (tsupport (cut d n)) := (cut d n).hasCompactSupport
    have hp : 0 < ε n := by unfold ε; positivity
    exact (eventually_mem_nhdsWithin.and
      ((ENNReal.tendsto_nhds_zero.mp (weighted_local (fun s h => (hw.1 s h).1) hct hγ hs)
        _ hp).and (ENNReal.tendsto_nhds_zero.mp
          (weighted_local (fun s h => (hw.1 s h).2) hct hγ hs) _ hp))).exists
  choose t ht h1 h2 using hex
  let u := fun n => moll g (t n)
  have hu (n) : ContDiff ℝ ∞ (u n) := (moll_reg hw (ht n)).1
  have hgrad (n) : gradient (u n) = moll G (t n) := (moll_reg hw (ht n)).2
  have hgu (n) : Continuous (gradient (u n)) :=
    (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
      ((hu n).continuous_fderiv (by simp))
  have hgg : Tendsto (fun n => eLpNorm (u n - g) 2 (ν n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => bot_le) h1
  have hGG : Tendsto (fun n => eLpNorm (gradient (u n) - G) 2 (ν n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => bot_le)
      (fun n => by rw [hgrad]; exact h2 n)
  have hb (n) : ContDiff ℝ ∞ (cut d n) := (cut d n).contDiff
  refine ⟨fun n => (cut d n : E d → ℝ) * u n,
    fun n => ⟨(hb n).mul (hu n), (cut d n).hasCompactSupport.mul_right⟩,
    cut_conv hg (fun n => (hu n).continuous) hgg, ?_⟩
  have h := (cut_conv hG hgu hGG).add (cut_deriv hg (fun n => (hu n).continuous) hgg)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) fun n => ?_
  have he : gradient ((cut d n : E d → ℝ) * u n) - G =
      ((cut d n : E d → ℝ) • gradient (u n) - G) + u n • gradient (cut d n) := by
    funext x
    apply ext_inner_right ℝ
    intro v
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply', inner_sub_left, inner_add_left,
      real_inner_smul_left, inner_gradient_left, fderiv_mul
        ((hb n).differentiable (by simp) x) ((hu n).differentiable (by simp) x),
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [he]
  exact eLpNorm_add_le (by norm_num)

end A056.OT
