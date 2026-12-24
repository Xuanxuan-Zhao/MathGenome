import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.InverseCollapse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ContinuousField
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M131
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MInverseRadius
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section

open D12Complex Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.M131
open private component_nonconstant pullback_eqOn_of_eqOn pullback_id from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws
open private chart_deriv_ne_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M131

private theorem eventually_small_positive {p : ℝ → Prop}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), p t) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ → p t := by
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  exact ⟨δ, hδ, fun t ht htδ => hsub ⟨ht, htδ⟩⟩

private theorem lebesgue_point_mem_julia {c : ℂ} {μ : ℂ → ℂ} {x : ℂ}
    (hμ : LineFieldOn (J c) μ) (hx : IsLebesguePoint μ x) (hunit : ‖μ x‖ = 1) :
    x ∈ J c := by
  by_contra h
  have hxF : x ∈ Fatou c := by
    simpa only [J, Specs.YeChenExp.Julia.J, mem_compl_iff, not_not] using h
  obtain ⟨R, hR, hRF⟩ := Metric.mem_nhds_iff.mp ((fatou_isOpen c).mem_nhds hxF)
  obtain ⟨δ, hδ, herror⟩ := eventually_small_positive
    (hx.2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  let t := min R δ / 2
  have ht : 0 < t := half_pos (lt_min hR hδ)
  have htR : t < R := (half_lt_self (lt_min hR hδ)).trans_le (min_le_left _ _)
  have htδ : t < δ := (half_lt_self (lt_min hR hδ)).trans_le (min_le_right _ _)
  obtain ⟨_, E, hE, _, _, hmod⟩ := hμ
  have hz : (fun y => ‖μ y - μ x‖) =ᵐ[planeArea.restrict (disk x t)] fun _ => (1 : ℝ) := by
    apply (ae_restrict_iff' isOpen_ball.measurableSet).2
    filter_upwards [hmod] with y hy hyt
    have hyF := hRF (ball_subset_ball htR.le hyt)
    have hnE : y ∉ E := fun hyE => (hE hyE) hyF
    have hy0 : μ y = 0 := norm_eq_zero.mp (hy.trans (indicator_of_notMem hnE _))
    rwa [hy0, zero_sub, norm_neg]
  have harea : planeArea.real (disk x t) = Real.pi * t ^ 2 := by
    change volume.real (ball x t) = _
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal ht.le]
    rw [mul_comm]
    rfl
  have he := herror t ht htδ
  change (∫ y in disk x t, ‖μ y - μ x‖ ∂planeArea) / (Real.pi * t ^ 2) < 1 / 2 at he
  rw [integral_congr_ae hz, integral_const, smul_eq_mul, mul_one] at he
  simp only [Measure.real, Measure.restrict_apply_univ] at he harea
  rw [harea, div_self (by positivity)] at he
  norm_num at he

private theorem uniform_disk_error_at_constant_mark {μ : ℂ → ℂ} {x : ℂ}
    (hx : IsLebesguePoint μ x) : UniformDiskError μ (fun _ => x) := by
  intro ε hε
  obtain ⟨R, hR, hInt⟩ := hx.1
  obtain ⟨δ, hδ, herror⟩ := eventually_small_positive (hx.2.eventually (gt_mem_nhds hε))
  refine ⟨min R δ, lt_min hR hδ, fun _ t ht htδ => ?_⟩
  have hsub : disk x t ⊆ disk x R := ball_subset_ball (htδ.le.trans (min_le_left _ _))
  have hInt' : Integrable (fun z => ‖μ z - μ x‖) (planeArea.restrict (disk x t)) :=
    ((hInt.mono_set hsub).sub (integrableOn_const (measure_ball_lt_top (μ := planeArea)).ne)).norm
  have he := herror t ht (htδ.trans_le (min_le_right _ _))
  change (∫ z in disk x t, ‖μ z - μ x‖ ∂planeArea) / (Real.pi * t ^ 2) < ε at he
  have hlt := (div_lt_iff₀ (show 0 < Real.pi * t ^ 2 by positivity)).mp he
  rw [mul_comm ε] at hlt
  simp only [← ofReal_norm, ← ofReal_integral_eq_lintegral_ofReal hInt'
    (Eventually.of_forall fun _ => norm_nonneg _)]
  exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 hlt

/-- On a marked inverse disk, the coefficient pulled back through the branch
agrees almost everywhere with the original invariant coefficient. -/
private theorem inverse_pullback_ae {c x : ℂ} {μ g : ℂ → ℂ} {m : ℕ} {r : ℝ}
    (hc : c ≠ 0) (hμ : InvariantCoefficient (f c) μ)
    (hg : IsMarkedInverseBranch c m x r g) :
    pullback g μ =ᵐ[planeArea.restrict (disk ((f c)^[m] x) r)] μ := by
  let U := disk ((f c)^[m] x) r
  have hf := (iterate_conformal hc 1)
  have hf' : HolomorphicOn univ (f c) := by simpa using hf.1
  have hdf' : ∀ z ∈ (univ : Set ℂ), deriv (f c) z ≠ 0 := by simpa using hf.2
  have hinv := invariant_pullback_iterate univ (f c) μ hf'
    (component_nonconstant isOpen_univ hdf') (mapsTo_univ _ _)
    (by rw [Measure.restrict_univ]; exact hμ) m
  rw [Measure.restrict_univ] at hinv
  have hgeq := pullback_congr_ae U univ g _ _ hg.1.1
    (component_nonconstant isOpen_ball (fun _ hz => chart_deriv_ne_zero hg.1 hz))
    MeasurableSet.univ.nullMeasurableSet (mapsTo_univ _ _) (by simpa using hinv)
  have hcomp := pullback_comp U univ g ((f c)^[m]) μ hg.1.1
    (iterate_conformal hc m).1 (mapsTo_univ _ _)
  have hid : EqOn ((f c)^[m] ∘ g) id U := hg.2.1
  apply hgeq.symm.trans
  apply (ae_restrict_iff' isOpen_ball.measurableSet).2
  exact Eventually.of_forall fun z hz =>
    (hcomp hz).symm.trans ((pullback_eqOn_of_eqOn isOpen_ball hid hz).trans (pullback_id μ z))

private theorem no_fixed_inverse_disks {c x w : ℂ} {μ : ℂ → ℂ}
    {m : ℕ → ℕ} {g : ℕ → ℂ → ℂ} {r : ℝ}
    (hc : c ≠ 0) (hμ : InvariantLineFieldOn (f c) (J c) μ)
    (hx : IsLebesguePoint μ x) (hunit : ‖μ x‖ = 1)
    (hm : Tendsto m atTop atTop)
    (ha : Tendsto (fun j => (f c)^[m j] x) atTop (𝓝 w))
    (hr : 0 < r) (hg : ∀ j, IsMarkedInverseBranch c (m j) x r (g j)) : False := by
  let a : ℕ → ℂ := fun j => (f c)^[m j] x
  let O : ℕ → Set ℂ := fun j => disk (a j) r
  let V := disk w (r / 2)
  have hV : IsDomain V :=
    ⟨⟨w, mem_ball_self (half_pos hr)⟩, isOpen_ball, (convex_ball w _).isPreconnected⟩
  have hw : w ∈ V := mem_ball_self (half_pos hr)
  have hinc : ∀ᶠ j in atTop, V ⊆ O j := by
    filter_upwards [ha.eventually (ball_mem_nhds w (half_pos hr))] with j hj z hz
    change dist (a j) w < r / 2 at hj
    change dist z w < r / 2 at hz
    change dist z (a j) < r
    have hdist := dist_triangle z w (a j)
    rw [dist_comm w (a j)] at hdist
    linarith
  have hmark : ∀ j, g j (a j) = x := fun j => (hg j).2.2
  have hJulia := lebesgue_point_mem_julia hμ.1 hx hunit
  have hData : ChartPullbackData atTop c O V g a w m μ := by
    refine ⟨hc, hV, hw, fun K _ hK => hinc.mono fun _ hi => hK.trans hi,
      Eventually.of_forall fun j => (hg j).1, ha, Eventually.of_forall fun j => ?_,
      ⟨‖x‖, Eventually.of_forall fun j => ?_⟩,
      ⟨V, isOpen_ball, hw, Or.inr ⟨hm, ?_⟩⟩, hμ.1.1, fun j => ?_, ?_⟩
    · rw [hmark]
      exact hJulia
    · rw [hmark]
    · filter_upwards [hinc] with j hj
      have he : EqOn ((f c)^[m j] ∘ g j) id V := fun z hz => (hg j).2.1 (hj hz)
      refine ⟨⟨isOpen_ball, fun z hz => ?_⟩, fun y hy z hz hyz => ?_⟩
      · have hlocal : ((f c)^[m j] ∘ g j) =ᶠ[𝓝 z] id :=
          Eventually.mono (isOpen_ball.mem_nhds hz) fun _ hy => he hy
        exact differentiableAt_id.congr_of_eventuallyEq hlocal
      · change ((f c)^[m j] ∘ g j) y = ((f c)^[m j] ∘ g j) z at hyz
        rwa [he hy, he hz] at hyz
    · rwa [hmark]
    · simpa only [hmark] using uniform_disk_error_at_constant_mark hx
  obtain ⟨φ, Q, ω, _, _, _, hQ, _, _, hω, hL1⟩ :=
    lebesgue_chart_pullback_subsequence c O V g a w m μ hData
  let K := closedBall w (r / 4)
  have hKV : K ⊆ V := closedBall_subset_ball (by linarith)
  let ν := limitCoefficient Q ω
  obtain ⟨hνInt, hInt, hlim⟩ := hL1 (isCompact_closedBall w (r / 4)) hKV
  have hEq : ∀ᶠ j in atTop, K ⊆ O (φ j) ∧
      pullback (g (φ j)) μ =ᵐ[planeArea.restrict K] μ := by
    filter_upwards [hInt] with j hj
    exact ⟨hj.1, ae_mono (Measure.restrict_mono hj.1 le_rfl)
      (inverse_pullback_ae hc hμ.2 (hg (φ j)))⟩
  have hμInt : IntegrableOn μ K planeArea := by
    obtain ⟨j, hj, he⟩ := (hInt.and hEq).exists
    exact hj.2.congr he.2
  have hconst : (fun j => ∫ z in K, ‖pullback (g (φ j)) μ z - ν z‖ ∂planeArea)
      =ᶠ[atTop] fun _ => ∫ z in K, ‖μ z - ν z‖ ∂planeArea := by
    filter_upwards [hEq] with j hj
    exact integral_congr_ae (hj.2.mono fun z hz => congrArg (fun v : ℂ => ‖v - ν z‖) hz)
  have hzero : (∫ z in K, ‖μ z - ν z‖ ∂planeArea) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hconst)
  have heq : μ =ᵐ[planeArea.restrict K] ν := by
    have he := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => norm_nonneg _) (hμInt.sub hνInt).norm).mp hzero
    exact he.mono fun _ hz => sub_eq_zero.mp (norm_eq_zero.mp hz)
  have hD : disk w (r / 4) ⊆ V := ball_subset_ball (by linarith)
  have hd : ContinuousOn (deriv Q) V :=
    ((show DifferentiableOn ℂ Q V from fun z hz =>
      (hQ.1.2 z hz).differentiableWithinAt).deriv isOpen_ball).continuousOn
  have hnd : ∀ z ∈ V, deriv Q z ≠ 0 := fun _ => chart_deriv_ne_zero hQ
  have hν : ContinuousOn ν V := continuousOn_const.mul
    ((Complex.continuous_conj.continuousOn.comp hd (mapsTo_univ _ _)).div hd hnd)
  apply no_continuous_line_field_on_disk c hc μ hμ w (r / 4) (by positivity)
  refine ⟨ν, hν.mono hD, fun z hz => ?_, ae_mono (Measure.restrict_mono ball_subset_closedBall le_rfl)
    heq.symm⟩
  exact (norm_pullback Q (fun _ => ω) z (hnd z (hD hz))).trans hω

theorem inverse_radius_tendsto_zero :
    Specs.YeChenExp.InverseCollapse.inverse_radius_tendsto_zero_type := by
  change ∀ c : ℂ, c ≠ 0 → ∀ μ : ℂ → ℂ, InvariantLineFieldOn (f c) (J c) μ →
    ∀ x : ℂ, IsLebesguePoint μ x → ‖μ x‖ = 1 → ∀ n : ℕ → ℕ,
      Tendsto n atTop atTop → Bornology.IsBounded (range fun j => (f c)^[n j] x) →
      Tendsto (fun j => inverseRadius c (n j) x) atTop (𝓝 0) ∧
        Tendsto (fun j => truncatedInverseRadius c (n j) x) atTop (𝓝 0)
  intro c hc μ hμ x hx hunit n hn hb
  suffices h : Tendsto (fun j => inverseRadius c (n j) x) atTop (𝓝 0) by
    exact ⟨h, tendsto_const_nhds.squeeze h (fun _ => bot_le) (fun _ => min_le_right _ _)⟩
  by_contra h
  rw [ENNReal.tendsto_nhds_zero] at h
  push Not at h
  obtain ⟨ε, hε, hbad⟩ := h
  obtain ⟨ψ, hψ, hψbad⟩ := extraction_of_frequently_atTop hbad
  let a : ℕ → ℂ := fun j => (f c)^[n (ψ j)] x
  obtain ⟨w, _, φ, hφ, ha⟩ := (hb.isCompact_closure).tendsto_subseq
    (x := a) (fun j => subset_closure (mem_range_self (ψ j)))
  let m : ℕ → ℕ := n ∘ ψ ∘ φ
  have hm : Tendsto m atTop atTop := hn.comp (hψ.tendsto_atTop.comp hφ.tendsto_atTop)
  let r := (min ε 1).toReal
  have hfin : min ε 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hr : 0 < r := ENNReal.toReal_pos (ne_of_gt (lt_min hε zero_lt_one)) hfin
  have hre : ENNReal.ofReal r ≤ ε := by
    rw [ENNReal.ofReal_toReal hfin]
    exact min_le_left _ _
  have hex (j : ℕ) : ∃ g, IsMarkedInverseBranch c (m j) x r g := by
    have hi := hre.trans_lt (hψbad (φ j))
    change ENNReal.ofReal r < inverseRadius c (m j) x at hi
    rw [inverseRadius, lt_sSup_iff] at hi
    obtain ⟨_, ⟨s, ⟨hspos, g, hg⟩, rfl⟩, hs⟩ := hi
    have hrs : r ≤ s := ((ENNReal.ofReal_lt_ofReal_iff hspos).mp hs).le
    have hsub : disk ((f c)^[m j] x) r ⊆ disk ((f c)^[m j] x) s := ball_subset_ball hrs
    refine ⟨g, ⟨⟨isOpen_ball, fun z hz => hg.1.1.2 z (hsub hz)⟩, hg.1.2.mono hsub⟩,
      fun z hz => hg.2.1 (hsub hz), hg.2.2⟩
  choose g hg using hex
  exact no_fixed_inverse_disks hc hμ hx hunit hm ha hr hg

end YeChenExp
