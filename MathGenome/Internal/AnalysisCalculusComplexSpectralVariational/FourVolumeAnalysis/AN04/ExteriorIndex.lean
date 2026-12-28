import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.ExteriorIndex
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C01_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C02_04

open Set D12Complex D12Complex.Rouche D12Complex.IndexOperationsHomotopy
open scoped Topology
noncomputable section
namespace FourVolumeAnalysis.AN04.ExteriorIndex

private lemma largeCircle (g : ℂ → ℂ) (b : ℕ → ℂ)
    (hs : ∀ z : ℂ, 1 < ‖z‖ →
      HasSum (fun n : ℕ => b (n+1) / z^(n+1)) (g z - (z + b 0)))
    (r : ℝ) (a : ℂ) :
    ∃ R : ℝ, r < R ∧ ∀ z : ℂ, ‖z‖ = R → ‖g z - a - z‖ < ‖z‖ := by
  obtain ⟨M, hM⟩ := (hs 2 (by norm_num)).summable.norm
  obtain ⟨R, hR⟩ := exists_gt (max (max r 2) (M + ‖b 0 - a‖))
  obtain ⟨h, hB⟩ := max_lt_iff.mp hR
  obtain ⟨hr, h2⟩ := max_lt_iff.mp h
  refine ⟨R, hr, fun z hz => ?_⟩
  have hz2 : 2 < ‖z‖ := hz.symm ▸ h2
  have hle := (hs z (by linarith)).norm_le_of_bounded hM (by
    intro i
    simp only [norm_div, norm_pow, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_left₀ (by norm_num) hz2.le _))
  rw [show g z - a - z = g z - (z + b 0) + (b 0 - a) by ring]
  exact (norm_add_le _ _).trans_lt ((add_le_add_left hle _).trans_lt (hz.symm ▸ hB))

private lemma circleInt (r : ℝ) (f : ℂ → ℂ) :
    (positiveCircle 0 r).integral f = (DiskCauchyFormula.circlePath 0 r).integral f := by
  change IntegralChain.integral (Finsupp.single _ 1) f = _
  simp [IntegralChain.integral]

private lemma inner (g : ℂ → ℂ) (r : ℝ) (a : ℂ) (hr : 0 < r)
    (hg : AnalyticOnNhd ℂ g (Metric.sphere 0 r))
    (ha : ∀ z ∈ Metric.sphere (0 : ℂ) r, g z - a ≠ 0) :
    (positiveCircle 0 r).integral (logDeriv (fun z => g z - a)) =
      ∫ t in (0 : ℝ)..2 * Real.pi, deriv (fun s => g (circleMap 0 r s)) t /
        (g (circleMap 0 r t) - a) := by
  have hc : ContinuousOn (logDeriv (fun z => g z - a)) (Metric.sphere 0 r) := by
    intro z hz
    exact (((hg z hz).sub analyticAt_const).deriv.continuousAt.div
      ((hg z hz).sub analyticAt_const).continuousAt (ha z hz)).continuousWithinAt
  rw [circleInt, DiskCauchyFormula.integral_eq_circleIntegral 0 r _ hr.le hc]
  unfold circleIntegral
  apply intervalIntegral.integral_congr
  intro t _
  have hd := ((hg _ (circleMap_mem_sphere 0 hr.le t)).differentiableAt.hasDerivAt.comp t
    (differentiable_circleMap 0 r t).hasDerivAt).deriv
  simp only [Function.comp_def] at hd
  simp only [hd, logDeriv_apply, deriv_sub_const, smul_eq_mul]
  ring

private lemma count (Ω : Set ℂ) (f : ℂ → ℂ) (Γ : IntegralCycle)
    (hf : HolomorphicOn Ω f) (hi : InjOn f Ω)
    (ht : Γ.trace ⊆ Ω) (hiΩ : ∀ z, Γ.index z ≠ 0 → z ∈ Ω)
    (hn : ∀ z ∈ Γ.trace, f z ≠ 0)
    (hw : ∀ z, Γ.index z ≠ 0 → f z = 0 → Γ.index z = 1) :
    Γ.integral (logDeriv f) / (2 * Real.pi * Complex.I : ℂ) = 0 ∨
    Γ.integral (logDeriv f) / (2 * Real.pi * Complex.I : ℂ) = 1 := by
  obtain ⟨_, _, hsum⟩ := holomorphic_argument_principle Ω Γ f hf ht hiΩ hn
  rw [hsum]
  let W := fun z => Γ.index z * (analyticOrderNatAt f z : ℂ)
  have supp (z : ℂ) (h : W z ≠ 0) : Γ.index z ≠ 0 ∧ z ∈ Ω ∧ f z = 0 := by
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
    exact ⟨h₁, hiΩ z h₁, apply_eq_zero_of_analyticOrderNatAt_ne_zero
      (fun he => h₂ (by simp [he]))⟩
  by_cases h : ∃ z, W z ≠ 0
  · right
    obtain ⟨z,hz⟩ := h
    obtain ⟨hidx,hzΩ,hfz⟩ := supp z hz
    have only (x : ℂ) (hne : x ≠ z) : W x = 0 := by
      by_contra h'
      obtain ⟨_,hxΩ,hfx⟩ := supp x h'
      exact hne (hi hxΩ hzΩ (hfx.trans hfz.symm))
    refine (finsum_eq_single W z only).trans ?_
    obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp hf.1 z hzΩ
    have hm := Metric.mem_ball_self (x := z) hε
    have hd := C01_05.univalentDeriv (Metric.ball z ε) f
      ⟨⟨z,hm⟩, Metric.isOpen_ball, (convex_ball z ε).isPreconnected⟩
      ⟨Metric.isOpen_ball, fun x hx => hf.2 x (hs hx)⟩ (hi.mono hs) z hm
    have han := (show DifferentiableOn ℂ f Ω from
      fun x hx => (hf.2 x hx).differentiableWithinAt).analyticOnNhd hf.1 z hzΩ
    simp [W, hw z hidx hfz, analyticOrderNatAt,
      han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hfz hd]
  · left
    push Not at h
    change ∑ᶠ x, W x = 0
    simp [h]

private def diffCycle (A B : IntegralCycle) : IntegralCycle :=
  ⟨A.chain - B.chain, by
    classical
    intro γ hγ
    rcases Finset.mem_union.mp (Finsupp.support_sub hγ) with h|h
    · exact A.property γ h
    · exact B.property γ h⟩

private lemma outer (R : ℝ) (hR : 0 < R) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (positiveCircle 0 R).trace)
    (hb : ∀ z ∈ (positiveCircle 0 R).trace, ‖f z - z‖ < ‖z‖) :
    (positiveCircle 0 R).integral (logDeriv f) / (2 * Real.pi * Complex.I : ℂ) = 1 := by
  rw [← logDeriv_integral_eq id f _ (fun _ _ => analyticAt_id) hf hb]
  have he : logDeriv (id : ℂ → ℂ) = fun z => 1 / (z - 0) := by
    ext z
    simp [logDeriv_apply]
  rw [he, div_eq_inv_mul, ← IntegralCycle.index_eq_integral _ _ (by
    rw [positiveCircle_trace 0 R hR]
    simp [hR.ne]),
    circle_index_indicator 0 R hR, ite_eq_left (Metric.mem_ball_self hR)]

private lemma annulus (r R : ℝ) (hr : 1 < r) (hrR : r < R) (f : ℂ → ℂ)
    (hf : HolomorphicOn {z | 1 < ‖z‖} f) (hi : InjOn f {z | 1 < ‖z‖})
    (ho : ∀ z ∈ (positiveCircle 0 R).trace, f z ≠ 0)
    (hi' : ∀ z ∈ (positiveCircle 0 r).trace, f z ≠ 0) :
    let A := positiveCircle 0 R
    let B := positiveCircle 0 r
    let v := (A.integral (logDeriv f) - B.integral (logDeriv f)) /
      (2 * Real.pi * Complex.I : ℂ)
    v = 0 ∨ v = 1 := by
  classical
  intro A B v
  let Γ := diffCycle A B
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hR := hr0.trans hrR
  have tr : Γ.trace ⊆ A.trace ∪ B.trace := by
    change (A.chain - B.chain).trace ⊆ _
    rw [sub_eq_add_neg]
    have ht := add_trace_subset A.chain (-B.chain)
    rw [neg_trace] at ht
    exact ht
  have ht : Γ.trace ⊆ {z | 1 < ‖z‖} := by
    apply tr.trans
    dsimp only [A,B]
    rw [positiveCircle_trace 0 R hR, positiveCircle_trace 0 r hr0]
    intro z hz
    simp only [mem_union, Metric.mem_sphere, dist_zero_right] at hz
    change 1 < ‖z‖
    rcases hz with h|h <;> linarith
  have idx (z : ℂ) (ha : z ∉ A.trace) (hb : z ∉ B.trace) :
      Γ.index z = (if ‖z‖ < R then 1 else 0) - (if ‖z‖ < r then 1 else 0) := by
    change (A.chain - B.chain).index z = _
    rw [chain_index_sub A.chain B.chain z ha hb]
    change A.index z - B.index z = _
    dsimp only [A,B]
    rw [circle_index_indicator 0 R hR, circle_index_indicator 0 r hr0]
    simp [Metric.mem_ball]
  have hΩ (z : ℂ) (hne : Γ.index z ≠ 0) : z ∈ {z | 1 < ‖z‖} := by
    change 1 < ‖z‖
    by_contra! hz
    have he := idx z (by
      rw [positiveCircle_trace 0 R hR]
      simp [(hz.trans_lt (hr.trans hrR)).ne]) (by
      rw [positiveCircle_trace 0 r hr0]
      simp [(hz.trans_lt hr).ne])
    exact hne (by simpa [hz.trans_lt hr, hz.trans_lt (hr.trans hrR)] using he)
  have hw (z : ℂ) (hne : Γ.index z ≠ 0) (hz : f z = 0) : Γ.index z = 1 := by
    have he := idx z (fun h => ho z h hz) (fun h => hi' z h hz)
    rw [he] at hne ⊢
    split_ifs at * <;> first | norm_num at *; done | linarith
  have hc := count _ f Γ hf hi ht hΩ
    (fun z hz => (tr hz).elim (ho z) (hi' z)) hw
  have he : Γ.integral (logDeriv f) =
      A.integral (logDeriv f) - B.integral (logDeriv f) := by
    change (A.chain - B.chain).integral _ = _
    rw [sub_eq_add_neg, chain_integral_add, chain_integral_neg, sub_eq_add_neg]
    rfl
  rw [he] at hc
  exact hc

theorem nonnegative : Specs.FourVolumeAnalysis.AN04.ExteriorIndex.nonnegative_type := by
  intro g b hg hi hs r hr a w ha
  obtain ⟨R,hrR,hb⟩ := largeCircle g b hs r a
  let f := fun z => g z - a
  let A := positiveCircle 0 R
  let B := positiveCircle 0 r
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hR := hr0.trans hrR
  have hop : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have han := hg.analyticOnNhd hop
  have hf : HolomorphicOn {z | 1 < ‖z‖} f :=
    ⟨hop, fun z hz => (han z hz).differentiableAt.sub_const a⟩
  have hfi : InjOn f {z | 1 < ‖z‖} :=
    fun _ hx _ hy he => hi hx hy (sub_left_inj.mp he)
  have ht (z : ℂ) (hz : z ∈ A.trace) : ‖z‖ = R := by
    rw [positiveCircle_trace 0 R hR] at hz
    simpa using hz
  have hbound : ∀ z ∈ A.trace, ‖f z - z‖ < ‖z‖ := fun z hz => hb z (ht z hz)
  have hA := outer R hR f (fun z hz =>
    (han z (show 1 < ‖z‖ by rw [ht z hz]; exact hr.trans hrR)).sub analyticAt_const) hbound
  have havoid (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) r) : g z - a ≠ 0 := by
    rw [← DiskCauchyFormula.circlePath_trace 0 r hr0.le] at hz
    change z ∈ circleMap 0 r '' Icc 0 (2 * Real.pi) at hz
    obtain ⟨t,ht',rfl⟩ := hz
    exact fun he => ha ⟨t,ht',sub_eq_zero.mp he⟩
  have hB := inner g r a hr0 (han.mono (by
    intro z hz
    change 1 < ‖z‖
    rwa [show ‖z‖ = r by simpa using hz])) havoid
  have hc := annulus r R hr hrR f hf hfi
    (trace_nonzero (f := id) (g := f) hbound).2 (by
      rw [positiveCircle_trace 0 r hr0]
      exact havoid)
  change ∃ n : ℕ, (∫ t in (0 : ℝ)..2 * Real.pi,
    deriv (fun s => g (circleMap 0 r s)) t / (g (circleMap 0 r t) - a)) /
    (2 * Real.pi * Complex.I : ℂ) = (n : ℂ)
  rw [← hB]
  dsimp only at hc
  rw [sub_div, hA] at hc
  rcases hc with h|h
  · exact ⟨1, by rw [Nat.cast_one]; exact (sub_eq_zero.mp h).symm⟩
  · exact ⟨0, by rw [Nat.cast_zero]; exact sub_eq_self.mp h⟩

end FourVolumeAnalysis.AN04.ExteriorIndex
