import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M131
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MChartShrink
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPullback
import Batteries.Tactic.OpenPrivate

noncomputable section

open D12Complex Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.M131
open private pullback_chart_bound from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPullRegular

private theorem chart_deriv_ne_zero {O : Set ℂ} {I : ℂ → ℂ} (hI : UnivalentOn O I)
    {z : ℂ} (hz : z ∈ O) : deriv I z ≠ 0 := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hI.1.1.mem_nhds hz)
  exact UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero (ball z r) I
    ⟨⟨z, mem_ball_self hr⟩, isOpen_ball, (convex_ball z r).isPreconnected⟩
    ⟨isOpen_ball, fun w hw => hI.1.2 w (hsub hw)⟩ (hI.2.mono hsub) z (mem_ball_self hr)

private theorem eventually_mark_mem {l : Filter ℕ} {O : ℕ → Set ℂ} {V : Set ℂ}
    {a : ℕ → ℂ} {v : ℂ} (hV : IsOpen V) (hv : v ∈ V) (ha : Tendsto a l (𝓝 v))
    (hO : ∀ K : Set ℂ, IsCompact K → K ⊆ V → ∀ᶠ n in l, K ⊆ O n) :
    ∀ᶠ n in l, a n ∈ O n := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hv)
  have hsub := (closedBall_subset_ball (half_lt_self hr)).trans hs
  filter_upwards [ha.eventually (closedBall_mem_nhds v (half_pos hr)),
    hO _ (isCompact_closedBall v (r / 2)) hsub] with n hn hkn
  exact hkn hn

private theorem normalized_chart_properties {O : ℕ → Set ℂ} {I : ℕ → ℂ → ℂ}
    {a : ℕ → ℂ} {n : ℕ} (hI : UnivalentOn (O n) (I n)) (ha : a n ∈ O n) :
    chartScale I a n ≠ 0 ∧ UnivalentOn (O n) (normalizedChart I a n) ∧
      normalizedChart I a n (a n) = 0 ∧ deriv (normalizedChart I a n) (a n) = 1 := by
  have hd := chart_deriv_ne_zero hI ha
  refine ⟨hd, ⟨⟨hI.1.1, fun z hz => ((hI.1.2 z hz).sub_const _).div_const _⟩, ?_⟩,
    by simp, ?_⟩
  · intro x hx y hy hxy
    apply hI.2 hx hy
    exact sub_left_inj.mp ((div_left_inj' hd).mp hxy)
  · have h := (((hI.1.2 (a n) ha).hasDerivAt.sub_const (I n (a n))).div_const
      (chartScale I a n)).deriv
    exact h.trans (div_self hd)

private theorem phase_norm {I : ℕ → ℂ → ℂ} {a : ℕ → ℂ} {μ : ℂ → ℂ} {n : ℕ}
    (hμ : ‖μ (I n (a n))‖ = 1) (hd : chartScale I a n ≠ 0) :
    ‖chartPhase I a μ n‖ = 1 := by
  simp [chartPhase, hμ, norm_ne_zero_iff.mpr hd]

private def affineChart (x γ z : ℂ) : ℂ := x + γ * z

private theorem affineChart_deriv (x γ z : ℂ) : deriv (affineChart x γ) z = γ := by
  exact ((hasDerivAt_id z).const_mul γ |>.const_add x).deriv.trans (mul_one γ)

private theorem affineChart_holomorphic (x γ : ℂ) (U : Set ℂ) (hU : IsOpen U) :
    HolomorphicOn U (affineChart x γ) :=
  ⟨hU, fun z _ => ((differentiableAt_id (x := z)).const_mul γ).const_add x⟩

/-- The coefficient error on a rescaled compact set is bounded by the
disk error divided by the Jacobian of the affine chart. -/
private theorem affine_error_bound {x γ : ℂ} {μ : ℂ → ℂ} {C : ℝ} {K : Set ℂ}
    (hγ : γ ≠ 0) (hK : IsCompact K) (hKC : K ⊆ ball 0 C)
    (hμ : IntegrableOn (fun z => μ z - μ x) (ball x (C * ‖γ‖)) planeArea) :
    IntegrableOn (pullback (affineChart x γ) (fun z => μ z - μ x)) K planeArea ∧
    (∫ z in K, ‖pullback (affineChart x γ) (fun y => μ y - μ x) z‖ ∂planeArea) ≤
      (‖γ‖ ^ 2)⁻¹ * ∫ y in ball x (C * ‖γ‖), ‖μ y - μ x‖ ∂planeArea := by
  refine pullback_chart_bound (U := ball 0 C)
    ⟨affineChart_holomorphic x γ _ isOpen_ball, ?_⟩ hK.measurableSet hKC
    isOpen_ball.measurableSet ?_ (norm_pos_iff.mpr hγ) (fun z _ => by rw [affineChart_deriv]) hμ
  · intro y _ z _ hyz
    exact mul_left_cancel₀ hγ (add_left_cancel hyz)
  · intro z hz
    rw [mem_ball, dist_eq_norm, sub_zero] at hz
    rw [mem_ball, dist_eq_norm, affineChart, add_sub_cancel_left, norm_mul, mul_comm C]
    exact mul_lt_mul_of_pos_left hz (norm_pos_iff.mpr hγ)

private theorem affine_pullbacks_converge {l : Filter ℕ} {I : ℕ → ℂ → ℂ} {a : ℕ → ℂ}
    {μ : ℂ → ℂ} {ω : ℂ} (hμ : AEMeasurable μ planeArea)
    (hmean : UniformDiskError μ (fun n => I n (a n)))
    (hne : ∀ᶠ n in l, chartScale I a n ≠ 0)
    (hzero : Tendsto (chartScale I a) l (𝓝 0))
    (hω : Tendsto (chartPhase I a μ) l (𝓝 ω)) :
    LocallyL1ConvergesOn l (fun _ => univ) univ
      (fun n => pullback (affineChart (I n (a n)) (chartScale I a n)) μ) (fun _ => ω) := by
  intro K hK _
  let γ := chartScale I a
  let x (n : ℕ) := I n (a n)
  let A (n : ℕ) := affineChart (x n) (γ n)
  let p := chartPhase I a μ
  let E (n : ℕ) := pullback (A n) (fun z => μ z - μ (x n))
  have heq (n : ℕ) (z : ℂ) : pullback (A n) μ z = E n z + p n := by
    change μ (A n z) * _ = (μ (A n z) - μ (x n)) * _ + p n
    rw [affineChart_deriv]
    change _ = _ + μ (x n) * _
    rw [← add_mul, sub_add_cancel]
  obtain ⟨C₀, hC₀⟩ := hK.isBounded.subset_closedBall 0
  let C := max C₀ 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hKC : K ⊆ ball 0 C :=
    hC₀.trans (closedBall_subset_ball (lt_of_le_of_lt (le_max_left _ _)
      (lt_add_one _)))
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in l,
      IntegrableOn (E n) K planeArea ∧
        (∫ z in K, ‖E n z‖ ∂planeArea) < Real.pi * C ^ 2 * ε := by
    obtain ⟨δ, hδ, hδμ⟩ := hmean ε hε
    have hr : Tendsto (fun n => C * ‖γ n‖) l (𝓝 0) := by
      simpa using hzero.norm.const_mul C
    filter_upwards [hne, hr.eventually_lt_const hδ] with n hn hrad
    let r := C * ‖γ n‖
    have hnorm : 0 < ‖γ n‖ := norm_pos_iff.mpr hn
    have hμn := hδμ n r (mul_pos hC hnorm) hrad
    change (∫⁻ z in ball (x n) r, ‖μ z - μ (x n)‖ₑ ∂planeArea) <
      ENNReal.ofReal (Real.pi * r ^ 2 * ε) at hμn
    have hi : IntegrableOn (fun z => μ z - μ (x n)) (ball (x n) r) planeArea :=
      ⟨(hμ.mono_measure Measure.restrict_le_self).aestronglyMeasurable.sub
          aestronglyMeasurable_const,
        hasFiniteIntegral_iff_enorm.mpr (hμn.trans_le le_top)⟩
    obtain ⟨hE, hbound⟩ := affine_error_bound hn hK hKC hi
    have hreal : (∫ z in ball (x n) r, ‖μ z - μ (x n)‖ ∂planeArea) <
        Real.pi * r ^ 2 * ε := by
      have hm := (ENNReal.toReal_lt_toReal (hμn.trans_le le_top).ne ENNReal.ofReal_ne_top).mpr hμn
      rw [← ofReal_integral_norm_eq_lintegral_enorm hi,
        ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _),
        ENNReal.toReal_ofReal (by positivity)] at hm
      exact hm
    refine ⟨hE, hbound.trans_lt ?_⟩
    calc
      _ < (‖γ n‖ ^ 2)⁻¹ * (Real.pi * r ^ 2 * ε) :=
        mul_lt_mul_of_pos_left hreal (by positivity)
      _ = Real.pi * C ^ 2 * ε := by dsimp [r]; field_simp
  have hEint := (hsmall 1 zero_lt_one).mono fun _ hn => hn.1
  have hωint : IntegrableOn (fun _ : ℂ => ω) K planeArea :=
    integrableOn_const hK.measure_lt_top.ne
  refine ⟨hωint, ?_, ?_⟩
  · filter_upwards [hEint] with n hn
    exact ⟨subset_univ _, (hn.add (integrableOn_const hK.measure_lt_top.ne)).congr
      (Eventually.of_forall fun z => (heq n z).symm)⟩
  · have he : Tendsto (fun n => ∫ z in K, ‖E n z‖ ∂planeArea) l (𝓝 0) := by
      refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n =>
        hb.trans_le (integral_nonneg fun _ => norm_nonneg _), fun b hb => ?_⟩
      have hcoef : 0 < Real.pi * C ^ 2 := by positivity
      filter_upwards [hsmall (b / (Real.pi * C ^ 2)) (div_pos hb hcoef)] with n hn
      simpa only [mul_div_cancel₀ _ hcoef.ne'] using hn.2
    have hp : Tendsto (fun n => (planeArea K).toReal * ‖p n - ω‖) l (𝓝 0) := by
      simpa using (hω.sub (tendsto_const_nhds (x := ω))).norm.const_mul (planeArea K).toReal
    have hsum := he.add hp
    rw [zero_add] at hsum
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    · exact Eventually.of_forall fun n => integral_nonneg fun _ => norm_nonneg _
    · filter_upwards [hEint] with n hn
      have hc : IntegrableOn (fun _ : ℂ => ‖p n - ω‖) K planeArea :=
        integrableOn_const hK.measure_lt_top.ne
      calc
        _ ≤ ∫ z in K, (‖E n z‖ + ‖p n - ω‖) ∂planeArea := by
          apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hn.norm.add hc)
          exact Eventually.of_forall fun z => by
            change ‖pullback (A n) μ z - ω‖ ≤ ‖E n z‖ + ‖p n - ω‖
            rw [heq, add_sub_assoc]
            exact norm_add_le _ _
        _ = _ := by
          rw [integral_add hn.norm hc, integral_const, smul_eq_mul]
          simp [Measure.real]

private theorem pullback_converges_of_normalized {l : Filter ℕ} [l.NeBot]
    {O : ℕ → Set ℂ} {V : Set ℂ} {I : ℕ → ℂ → ℂ} {a : ℕ → ℂ}
    {μ Q : ℂ → ℂ} {ω : ℂ} (hQ : UnivalentOn V Q)
    (hconv : HolomorphicConvergesOn l O V (normalizedChart I a) Q)
    (hμ : AEMeasurable μ planeArea) (hmean : UniformDiskError μ (fun n => I n (a n)))
    (hne : ∀ᶠ n in l, chartScale I a n ≠ 0)
    (hzero : Tendsto (chartScale I a) l (𝓝 0))
    (hω : Tendsto (chartPhase I a μ) l (𝓝 ω)) :
    LocallyL1ConvergesOn l O V (fun n => pullback (I n) μ) (limitCoefficient Q ω) := by
  let A (n : ℕ) := affineChart (I n (a n)) (chartScale I a n)
  let L (n : ℕ) := pullback (normalizedChart I a n) (pullback (A n) μ)
  have hL : LocallyL1ConvergesOn l O V L (limitCoefficient Q ω) :=
    pullback_locallyL1_of_conformal l O (fun _ => univ) V univ (normalizedChart I a) Q
      (fun n => pullback (A n) μ) (fun _ => ω) hconv
      (fun _ hz => chart_deriv_ne_zero hQ hz) isOpen_univ (mapsTo_univ _ _)
      (affine_pullbacks_converge hμ hmean hne hzero hω)
  have hEq : ∀ᶠ n in l, EqOn (L n) (pullback (I n) μ) (O n) := by
    filter_upwards [hne, hconv.2.1] with n hn hh
    have hcomp : A n ∘ normalizedChart I a n = I n := by
      funext z
      change I n (a n) + chartScale I a n * ((I n z - I n (a n)) / chartScale I a n) = _
      rw [mul_div_cancel₀ _ hn]
      abel
    have h := pullback_comp (O n) univ (normalizedChart I a n) (A n) μ hh
      (affineChart_holomorphic _ _ univ isOpen_univ) (mapsTo_univ _ _)
    rw [hcomp] at h
    exact h.symm
  intro K hK hKV
  obtain ⟨hint, he, ht⟩ := hL hK hKV
  refine ⟨hint, ?_, ht.congr' ?_⟩
  · filter_upwards [he, hEq] with n hn hEqn
    exact ⟨hn.1, hn.2.congr ((ae_restrict_mem hK.measurableSet).mono fun z hz => hEqn (hn.1 hz))⟩
  · filter_upwards [he, hEq] with n hn hEqn
    exact integral_congr_ae ((ae_restrict_mem hK.measurableSet).mono fun z hz => by
      change ‖L n z - limitCoefficient Q ω z‖ = _
      rw [hEqn (hn.1 hz)])

private theorem normalized_eventually {l : Filter ℕ} {O : ℕ → Set ℂ} {V : Set ℂ}
    {I : ℕ → ℂ → ℂ} {a : ℕ → ℂ} {v : ℂ} (hV : IsDomain V) (hv : v ∈ V)
    (ha : Tendsto a l (𝓝 v)) (hI : ∀ᶠ n in l, UnivalentOn (O n) (I n))
    (hO : ∀ K : Set ℂ, IsCompact K → K ⊆ V → ∀ᶠ n in l, K ⊆ O n) :
    ∀ᶠ n in l, chartScale I a n ≠ 0 ∧ UnivalentOn (O n) (normalizedChart I a n) ∧
      normalizedChart I a n (a n) = 0 ∧ deriv (normalizedChart I a n) (a n) = 1 := by
  filter_upwards [hI, eventually_mark_mem hV.2.1 hv ha hO] with n hin han
  exact normalized_chart_properties hin han

private theorem filter_le_atTop_of_shrinking {l : Filter ℕ} {γ : ℕ → ℂ}
    (hne : ∀ᶠ n in l, γ n ≠ 0) (hzero : Tendsto γ l (𝓝 0)) : l ≤ atTop := by
  change Tendsto id l atTop
  apply Filter.tendsto_atTop.mpr
  intro k
  induction k with
  | zero => exact Eventually.of_forall (fun n => Nat.zero_le n)
  | succ k ih =>
    have havoid : ∀ᶠ n in l, n ≠ k := by
      by_cases hk : γ k = 0
      · exact hne.mono fun n hn he => hn (he.symm ▸ hk)
      · have ht := hzero.eventually (Metric.ball_mem_nhds 0 (norm_pos_iff.mpr hk))
        filter_upwards [ht] with n hn he
        have hlt : ‖γ n‖ < ‖γ k‖ := mem_ball_zero_iff.mp hn
        exact (lt_irrefl _ (he ▸ hlt))
    exact (ih.and havoid).mono fun n hn => lt_of_le_of_ne hn.1 (Ne.symm hn.2)

private theorem normalized_limit_geometry {l : Filter ℕ} [l.NeBot] {O : ℕ → Set ℂ}
    {V : Set ℂ} {I : ℕ → ℂ → ℂ} {a : ℕ → ℂ} {v : ℂ} {Q : ℂ → ℂ}
    (hV : IsDomain V) (hv : v ∈ V) (ha : Tendsto a l (𝓝 v))
    (hnorm : ∀ᶠ n in l, chartScale I a n ≠ 0 ∧ UnivalentOn (O n) (normalizedChart I a n) ∧
      normalizedChart I a n (a n) = 0 ∧ deriv (normalizedChart I a n) (a n) = 1)
    (hzero : Tendsto (chartScale I a) l (𝓝 0))
    (hconv : CompactConvergesOn l O V (normalizedChart I a) Q) :
    UnivalentOn V Q ∧ Q v = 0 ∧ deriv Q v = 1 := by
  obtain ⟨u, hu⟩ := Filter.exists_ultrafilter_le l
  let U : FreeUltrafilter :=
    ⟨u, hu.trans (filter_le_atTop_of_shrinking (hnorm.mono fun _ h => h.1) hzero)⟩
  have hU : freeFilter U ≤ l := hu
  let : (freeFilter U).NeBot := u.neBot
  obtain ⟨P, hP, hP0, hP1, hPc⟩ :=
    koebe_normalized_ultralimit U O V (normalizedChart I a) a v hV hv (ha.mono_left hU)
      (hU (hnorm.mono fun _ h => h.2)) (fun K hK hKV => hU (hconv hK hKV).1)
  have heq : EqOn Q P V := by
    intro z hz
    have hs := singleton_subset_iff.mpr hz
    have hl := ((hconv isCompact_singleton hs).2.tendsto_at (mem_singleton z)).mono_left hU
    have hr := (hPc.2.2 isCompact_singleton hs).2.tendsto_at (mem_singleton z)
    exact tendsto_nhds_unique hl hr
  have hloc (z : ℂ) (hz : z ∈ V) : Q =ᶠ[𝓝 z] P :=
    (show ∀ᶠ w in 𝓝 z, w ∈ V from hV.2.1.mem_nhds hz).mono fun _ hw => heq hw
  refine ⟨⟨⟨hV.2.1, fun z hz => (hP.1.2 z hz).congr_of_eventuallyEq (hloc z hz)⟩, ?_⟩,
    (heq hv).trans hP0, (hloc v hv).deriv_eq.trans hP1⟩
  intro z hz w hw hzw
  apply hP.2 hz hw
  exact (heq hz).symm.trans (hzw.trans (heq hw))

/-- Pullback at moving Lebesgue points, with convergence along the specified filter. -/
theorem lebesgue_chart_pullback : Specs.YeChenExp.M131.lebesgue_chart_pullback_type := by
  intro l _ c O V I a v m μ h
  obtain ⟨hc, hV, hv, hO, hI, ha, hx, hb, hm, hμ, hunit, hmean⟩ := h
  have hzero := chart_deriv_tendsto_zero l O I a m hc hV hv hO hI ha hx hb hm
  have hnorm := normalized_eventually hV hv ha hI hO
  refine ⟨hzero, fun Q ω hconv hω => ?_⟩
  obtain ⟨hQ, hQ0, hQ1⟩ := normalized_limit_geometry hV hv ha hnorm hzero hconv
  have hωunit : ‖ω‖ = 1 :=
    isClosed_singleton.mem_of_tendsto hω.norm (hnorm.mono fun n hn =>
      mem_singleton_iff.mpr (phase_norm (hunit n) hn.1))
  refine ⟨hQ, hQ0, hQ1, hωunit, pullback_converges_of_normalized hQ
    ⟨hQ.1, hnorm.mono (fun _ hn => hn.2.1.1), hconv⟩ hμ hmean
    (hnorm.mono fun _ hn => hn.1) hzero hω⟩

/-- The map and the phase have simultaneous limits along every prescribed
free ultrafilter for which the hypotheses hold. -/
theorem lebesgue_chart_pullback_ultralimit :
    Specs.YeChenExp.M131.lebesgue_chart_pullback_ultralimit_type := by
  intro U c O V I a v m μ h
  let : (freeFilter U).NeBot := U.1.neBot
  have hc := (lebesgue_chart_pullback (freeFilter U) c O V I a v m μ h)
  obtain ⟨_, hV, hv, hO, hI, ha, _, _, _, _, hunit, _⟩ := h
  have hnorm := normalized_eventually hV hv ha hI hO
  obtain ⟨Q, _, _, _, hQ⟩ := koebe_normalized_ultralimit U O V (normalizedChart I a) a v
    hV hv ha (hnorm.mono fun _ hn => hn.2) hO
  have hp : ∀ᶠ n in freeFilter U, chartPhase I a μ n ∈ sphere (0 : ℂ) 1 :=
    hnorm.mono fun n hn => mem_sphere_zero_iff_norm.mpr (phase_norm (hunit n) hn.1)
  obtain ⟨ω, _, hω⟩ := (isCompact_sphere (0 : ℂ) 1).ultrafilter_le_nhds'
    (U.1.map (chartPhase I a μ)) hp
  exact ⟨Q, ω, hQ.2.2, hω, hc.2 Q ω hQ.2.2 hω⟩

/-- Both limits can be obtained on one ordinary subsequence. -/
theorem lebesgue_chart_pullback_subsequence :
    Specs.YeChenExp.M131.lebesgue_chart_pullback_subsequence_type := by
  intro c O V I a v m μ h
  obtain ⟨hc, hV, hv, hO, hI, ha, hx, hb, hm, hμ, hunit, hmean⟩ := h
  have hzero := chart_deriv_tendsto_zero atTop O I a m hc hV hv hO hI ha hx hb hm
  have hnorm := normalized_eventually hV hv ha hI hO
  obtain ⟨φ, Q, hφ, hQ, hQ0, hQ1, hQc⟩ :=
    koebe_normalized_subsequence O V (normalizedChart I a) a v hV hv ha
      (hnorm.mono fun _ hn => hn.2) hO
  have hp : ∀ᶠ n in atTop, (chartPhase I a μ ∘ φ) n ∈ sphere (0 : ℂ) 1 :=
    hφ.tendsto_atTop.eventually (hnorm.mono fun n hn =>
      mem_sphere_zero_iff_norm.mpr (phase_norm (hunit n) hn.1))
  obtain ⟨ω, hωunit, ψ, hψ, hω⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq' hp.frequently
  let σ := φ ∘ ψ
  have hσ : StrictMono σ := hφ.comp hψ
  have hconv : HolomorphicConvergesOn atTop (O ∘ σ) V
      (normalizedChart (I ∘ σ) (a ∘ σ)) Q := by
    refine ⟨hQc.1, hψ.tendsto_atTop.eventually hQc.2.1, ?_⟩
    intro K hK hKV
    obtain ⟨hinc, hu⟩ := hQc.2.2 hK hKV
    refine ⟨hψ.tendsto_atTop.eventually hinc, ?_⟩
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact hψ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hu ε hε)
  refine ⟨σ, Q, ω, hσ, hconv.2.2, hω, hQ, hQ0, hQ1,
    mem_sphere_zero_iff_norm.mp hωunit, ?_⟩
  exact pullback_converges_of_normalized hQ hconv hμ
    (fun ε hε => by
      obtain ⟨δ, hδ, hh⟩ := hmean ε hε
      exact ⟨δ, hδ, fun n => hh (σ n)⟩)
    (hσ.tendsto_atTop.eventually (hnorm.mono fun _ hn => hn.1))
    (hzero.comp hσ.tendsto_atTop) hω

end YeChenExp
