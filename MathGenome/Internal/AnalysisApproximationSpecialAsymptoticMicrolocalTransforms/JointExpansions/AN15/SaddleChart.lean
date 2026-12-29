import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.SaddleChart
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

open Filter Topology

namespace JointExpansions.AN15

private theorem inverseGerm {f : ℂ → ℂ} {x : ℂ} (h : AnalyticAt ℂ f x)
    (hn : deriv f x ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (f x) ∧ g (f x) = x ∧
      deriv g (f x) = (deriv f x)⁻¹ ∧ (∀ᶠ z in 𝓝 x, g (f z) = z) ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) := by
  have hl := h.hasStrictDerivAt.eventually_left_inverse hn
  exact ⟨_, h.analyticAt_localInverse hn, hl.self_of_nhds,
    (h.hasStrictDerivAt.to_localInverse hn).hasDerivAt.deriv, hl,
    h.hasStrictDerivAt.eventually_right_inverse hn⟩

private theorem secondDerivSlope {Φ : ℂ → ℂ} {a : ℂ}
    (h : AnalyticAt ℂ (dslope Φ a) a) :
    deriv (deriv Φ) a = 2 * deriv (dslope Φ a) a := by
  let g := dslope Φ a
  have he : Φ = fun z => (z - a) * g z + Φ a := by
    ext1 z
    change Φ z = (z - a) • dslope Φ a z + Φ a
    rw [sub_smul_dslope, sub_add_cancel]
  have hd : deriv Φ =ᶠ[𝓝 a] fun z => g z + (z - a) * deriv g z := by
    filter_upwards [h.eventually_analyticAt] with z hz
    conv_lhs => rw [he]
    simpa only [id, one_mul, g] using!
      ((((hasDerivAt_id' z).sub_const a).mul hz.differentiableAt.hasDerivAt).add_const
        (Φ a)).deriv
  rw [hd.deriv_eq]
  simpa [g, two_mul] using! (h.differentiableAt.hasDerivAt.add
    (((hasDerivAt_id' a).sub_const a).mul h.deriv.differentiableAt.hasDerivAt)).deriv

theorem saddleChart :
  ∀ (U : Set ℂ) (Φ : ℂ → ℂ) (a : ℂ), IsOpen U → a ∈ U →
    DifferentiableOn ℂ Φ U → deriv Φ a = 0 → deriv (deriv Φ) a ≠ 0 →
    ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q a ∧ Q a = deriv (deriv Φ) a ∧
      (∀ᶠ z in 𝓝 a, Q z ≠ 0 ∧ (z ≠ a → Q z = 2 * (Φ z - Φ a) / (z - a)^2)) ∧
      (∃ s : ℂ, s^2 = Q a) ∧
      ∀ s : ℂ, s^2 = Q a → ∃ R Z : ℂ → ℂ,
        let W := fun z => (z - a) * R z
        AnalyticAt ℂ R a ∧ R a = s ∧ (∀ᶠ z in 𝓝 a, R z ^ 2 = Q z) ∧
        AnalyticAt ℂ W a ∧ W a = 0 ∧ deriv W a = s ∧
        AnalyticAt ℂ Z 0 ∧ Z 0 = a ∧ deriv Z 0 = s⁻¹ ∧
        (∀ᶠ z in 𝓝 a, Z (W z) = z) ∧
        (∀ᶠ w in 𝓝 (0 : ℂ), Z w ∈ U ∧ W (Z w) = w ∧ Φ (Z w) - Φ a = w^2 / 2) := by
  intro U Φ a hU ha hΦ hc hn
  have hu := hU.mem_nhds ha
  let g := dslope Φ a
  have hg : DifferentiableOn ℂ g U := (Complex.differentiableOn_dslope hu).2 hΦ
  let Q := fun z => 2 * dslope g a z
  have hQ : AnalyticAt ℂ Q a :=
    analyticAt_const.mul (((Complex.differentiableOn_dslope hu).2 hg).analyticAt hu)
  have hQa : Q a = deriv (deriv Φ) a := by
    unfold Q
    rw [dslope_same, secondDerivSlope (hg.analyticAt hu)]
  have hne : Q a ≠ 0 := hQa ▸ hn
  have hfactor (z : ℂ) : (z - a)^2 * Q z = 2 * (Φ z - Φ a) := by
    have h1 : (z - a) * g z = Φ z - Φ a := sub_smul_dslope Φ a z
    have h2 : (z - a) * dslope g a z = g z - g a := sub_smul_dslope g a z
    have h0 : g a = 0 := (dslope_same Φ a).trans hc
    calc
      _ = 2 * ((z - a) * ((z - a) * dslope g a z)) := by unfold Q; ring
      _ = _ := by rw [h2, h0, sub_zero, h1]
  refine ⟨Q, hQ, hQa, ?_, IsAlgClosed.exists_pow_nat_eq _ (by decide), ?_⟩
  · filter_upwards [hQ.continuousAt.eventually_ne hne] with z hz
    refine ⟨hz, fun hza => (eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr hza))).2 ?_⟩
    rw [mul_comm, hfactor]
  intro s hs
  have hs0 : s ≠ 0 := fun e => hne (by rw [← hs, e]; norm_num)
  have hp : AnalyticAt ℂ (fun z : ℂ => z^2) s := analyticAt_id.pow 2
  have hd : deriv (fun z : ℂ => z^2) s ≠ 0 := by
    have d : deriv (fun z : ℂ => z^2) s = 2 * s := by
      simp
    rw [d]
    exact mul_ne_zero two_ne_zero hs0
  have hi := inverseGerm hp hd
  rw [hs] at hi
  obtain ⟨p, hpA, hps, _, _, hpr⟩ := hi
  let R := p ∘ Q
  have hR : AnalyticAt ℂ R a := hpA.comp hQ
  have hr : ∀ᶠ z in 𝓝 a, R z ^ 2 = Q z := hQ.continuousAt.eventually hpr
  let W := fun z => (z - a) * R z
  have hW : AnalyticAt ℂ W a := (analyticAt_id.sub analyticAt_const).mul hR
  have hw : W a = 0 := by simp [W]
  have hdw : deriv W a = s := by
    simpa [W, R, hps] using!
      (((hasDerivAt_id' a).sub_const a).mul hR.differentiableAt.hasDerivAt).deriv
  have hj := inverseGerm hW (hdw.trans_ne hs0)
  rw [hw, hdw] at hj
  obtain ⟨Z, hZ, hz, hdz, hl, hright⟩ := hj
  refine ⟨R, Z, hR, hps, hr, hW, hw, hdw, hZ, hz, hdz, hl, ?_⟩
  have ht : Tendsto Z (𝓝 0) (𝓝 a) := hz ▸ hZ.continuousAt
  filter_upwards [ht.eventually (show ∀ᶠ z in 𝓝 a, z ∈ U from hu), hright, ht.eventually hr]
    with w hmem heq hroot
  refine ⟨hmem, heq, ?_⟩
  conv_rhs => rw [← heq]
  change Φ (Z w) - Φ a = ((Z w - a) * R (Z w))^2 / 2
  rw [mul_pow, hroot, hfactor]
  ring

end JointExpansions.AN15
