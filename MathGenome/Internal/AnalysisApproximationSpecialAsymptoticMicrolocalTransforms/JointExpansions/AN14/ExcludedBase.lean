import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ExcludedBase
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

noncomputable section
open Filter Topology
namespace JointExpansions.AN14.Painleve.ExcludedBase

private lemma denom (x : ℂ) : 1 + x.sqrt ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re, Complex.sqrt,
    Complex.cpow_inv_two_re] at h'
  linarith [Real.sqrt_nonneg ((‖x‖ + x.re) / 2)]

private lemma rootSq (x : ℂ) : x.sqrt ^ 2 = x := by simp [Complex.sqrt]

private lemma analytic {x : ℂ} (hx : x ∈ Complex.slitPlane) : AnalyticAt ℂ y x := by
  have h := Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds hx)
  exact h.div (analyticAt_const.add h) (denom x)

private lemma first {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    x * deriv y x = y x * (1 - y x) / 2 := by
  have h := (Complex.differentiableAt_sqrt hx).hasDerivAt
  have hs := (h.pow 2).unique (show HasDerivAt (fun t : ℂ => t.sqrt ^ 2) 1 x by
    simpa only [rootSq] using hasDerivAt_id' x)
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hs
  have hd := denom x
  have hy : HasDerivAt y _ x := h.div ((hasDerivAt_const x (1 : ℂ)).add h) hd
  rw [hy.deriv]
  change x * ((deriv Complex.sqrt x * (1 + x.sqrt) - x.sqrt * (0 + deriv Complex.sqrt x)) /
    (1 + x.sqrt)^2) = _
  unfold y lift
  field_simp
  linear_combination 2 * deriv Complex.sqrt x * (rootSq x).symm + x.sqrt * hs

private lemma dataV {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    y x ≠ 0 ∧ y x ≠ 1 := by
  have hd := denom x
  constructor
  · apply div_ne_zero _ hd
    intro he
    exact Complex.slitPlane_ne_zero hx (by rw [← rootSq x, he]; norm_num)
  · intro he
    have hh := (div_eq_iff hd).mp he
    exact one_ne_zero (show (1 : ℂ) = 0 by linear_combination -hh)

private lemma second {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    deriv (deriv y) x = rhs .V params x (y x) (deriv y x) := by
  have ha := analytic hx
  have hy := ha.differentiableAt.hasDerivAt
  have hl := (hasDerivAt_id' x).mul ha.deriv.differentiableAt.hasDerivAt
  have hr := (hy.mul ((hasDerivAt_const x (1 : ℂ)).sub hy)).div_const 2
  have he := hl.unique (hr.congr_of_eventuallyEq (by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hx] with t ht using first ht))
  have h0 := Complex.slitPlane_ne_zero hx
  obtain ⟨hy0, hy1⟩ := dataV hx
  have hn := sub_ne_zero.mpr hy1
  have hz := (eq_div_iff h0).mpr (show deriv y x * x = y x * (1-y x)/2 by
    rw [mul_comm, first hx])
  simp only [one_mul, zero_sub, Pi.sub_apply] at he
  rw [hz] at he ⊢
  simp only [rhs, A, B, C, params, zero_div, zero_mul, add_zero]
  apply mul_left_cancel₀ h0
  rw [show x * deriv (deriv y) x = _ from eq_sub_of_add_eq' he]
  field_simp
  ring

private lemma energy {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    EnergyRow.V₀.E params x (y x) (deriv y x) = 0 := by
  have h0 := Complex.slitPlane_ne_zero hx
  obtain ⟨hy0, hy1⟩ := dataV hx
  have hn := sub_ne_zero.mpr hy1
  have hz := (eq_div_iff h0).mpr (show deriv y x * x = y x * (1-y x)/2 by
    rw [mul_comm, first hx])
  rw [hz]
  simp only [EnergyRow.E, EnergyRow.m, EnergyRow.n, EnergyRow.c, EnergyRow.equation,
    params, zero_mul, add_zero]
  field_simp
  ring

private lemma onCover (t : ℂ) (ht : 0 < t.re) : y (t^2) = lift t :=
  congrArg lift (Complex.sq_cpow_two_inv ht)

private lemma noExtension :
    ¬ ∃ g : ℂ → ℂ, MeromorphicAt g 0 ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, g r = y r := by
  rintro ⟨g, hg, hagree⟩
  have hsq : AnalyticAt ℂ (fun t : ℂ => t^2) 0 := by fun_prop
  have hg' : MeromorphicAt g ((0 : ℂ)^2) := by simpa using hg
  have hm : MeromorphicAt (fun t : ℂ => g (t^2) * (1+t) - t) 0 :=
    ((hg'.comp_analyticAt (g := fun t : ℂ => t^2) hsq).mul (analyticAt_const.add analyticAt_id).meromorphicAt).sub
      analyticAt_id.meromorphicAt
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hp.mono fun r hr => Complex.ofReal_ne_zero.mpr hr.ne'⟩
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rcases hm.eventually_eq_zero_or_eventually_ne_zero with he | he
  · have ht' : Tendsto (fun r : ℝ => -(r : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, hp.mono fun r hr =>
        neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr.ne')⟩
      simpa using (tendsto_nhdsWithin_iff.mp ht).1.neg
    obtain ⟨r, hr, h₁, h₂⟩ := (hp.and ((ht.eventually he).and (ht'.eventually he))).exists
    rw [neg_sq] at h₂
    apply Complex.ofReal_ne_zero.mpr hr.ne'
    linear_combination ((r : ℂ) - 1) / 2 * h₁ + (1 + (r : ℂ)) / 2 * h₂
  · have ht' : Tendsto (fun r : ℝ => r^2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, hp.mono fun r hr => pow_pos hr 2⟩
      have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hi.pow 2
    obtain ⟨r, hr, hn, hy⟩ := (hp.and ((ht.eventually he).and (ht'.eventually hagree))).exists
    rw [Complex.ofReal_pow, onCover _ hr] at hy
    apply hn
    rw [hy]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (by
      intro h
      have hh := congrArg Complex.re h
      simp at hh
      linarith))

private lemma ordinaryV {x : ℂ} (hx : x ∈ Complex.slitPlane) : ordinary .V x (y x) := by
  obtain ⟨h, h'⟩ := dataV hx
  simp [ordinary, base, exceptional, Complex.slitPlane_ne_zero hx, h, h']

theorem excludedBaseV : exampleV := by
  refine ⟨by simp [base], ?_, ?_, onCover, ?_, ?_, noExtension⟩
  · intro x hx
    refine ⟨⟨analytic hx, ?_⟩, first hx,
      ⟨⟨(ordinaryV hx).1, trivial⟩, ordinaryV hx, by simp [EnergyRow.reference]⟩, energy hx⟩
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hx] with t ht
    exact ⟨ordinaryV ht, second ht⟩
  · have hs := Complex.continuousAt_sqrt (z := 0) (Or.inl le_rfl)
    have hc : ContinuousAt y 0 := hs.div (continuousAt_const.add hs) (denom 0)
    simpa [Function.comp_def, y, lift] using! (hc.tendsto.comp
      (show Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝 0) by
        simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))))
  · exact analyticAt_id.div (analyticAt_const.add analyticAt_id) (by simp)
  · have h := hasDerivAt_id' (0 : ℂ)
    simpa [lift, Pi.div_def, Pi.add_def] using!
      h.div ((hasDerivAt_const 0 (1 : ℂ)).add h) (by simp)

end JointExpansions.AN14.Painleve.ExcludedBase
