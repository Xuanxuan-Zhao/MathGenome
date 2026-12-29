import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.CubicData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.InitialFold
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic.LinearCombination

open Filter Metric
open scoped Topology ComplexConjugate
noncomputable section
namespace JointExpansions.AN15

/-- The restriction to the real axis maps neighborhoods onto neighborhoods. -/
private theorem realInverse {f g : ℂ → ℂ} {a d : ℂ}
    (hf : HasStrictDerivAt f d a) (hd : d ≠ 0)
    (ha : conj a = a) (hr : conj d = d)
    (hreal : ∀ᶠ x in 𝓝 a, conj x = x → conj (f x) = f x)
    (hl : ∀ᶠ x in 𝓝 a, g (f x) = x) :
    ∀ᶠ y in 𝓝 (f a), conj y = y → conj (g y) = g y := by
  have h : HasStrictDerivAt (fun x : ℝ => (f x).re) d.re a.re :=
    HasStrictDerivAt.real_of_complex (by rwa [Complex.conj_eq_iff_re.mp ha])
  have hn : d.re ≠ 0 := by
    intro he
    exact hd (by rw [← Complex.conj_eq_iff_re.mp hr, he, Complex.ofReal_zero])
  have H : ∀ᶠ t : ℝ in 𝓝 (f a).re, conj (g t) = g t := by
    have hm := h.map_nhds_eq hn
    rw [Complex.conj_eq_iff_re.mp ha] at hm
    rw [← hm, eventually_map]
    have ht : Tendsto Complex.ofReal (𝓝 a.re) (𝓝 a) := by
      simpa only [Complex.conj_eq_iff_re.mp ha] using
        (Complex.continuous_ofReal.tendsto a.re)
    filter_upwards [ht.eventually hreal, ht.eventually hl] with x hx he
    rw [Complex.conj_eq_iff_re.mp (hx (Complex.conj_ofReal x)), he, Complex.conj_ofReal]
  filter_upwards [(Complex.continuous_re.tendsto (f a)).eventually H] with y hy e
  rwa [Complex.conj_eq_iff_re.mp e] at hy

/-- Expand through degree three to retain the normalization of the leading term. -/
private theorem factorFold {φ : ℂ × ℂ → ℂ} {c : ℂ} (h : foldInput φ c) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = c^3 ∧
      ∀ᶠ x in 𝓝 0, φ (x, 0) = φ (0, 0) + x^3 * g x / 3 := by
  obtain ⟨hp, h1, h2, _, hc⟩ := h
  have hf : AnalyticAt ℂ (fun x => φ (x, 0)) 0 :=
    hp.comp (f := fun x : ℂ => (x, (0 : ℂ))) (by fun_prop)
  obtain ⟨F, hF, he⟩ := hf.exists_eventuallyEq_sum_add_pow_mul 4
  refine ⟨fun x => c^3 + 3*x*F x, by fun_prop, by simp, ?_⟩
  filter_upwards [he] with x hx
  norm_num [Finset.sum_range_succ, Nat.factorial, iteratedDeriv_one, h1, h2, smul_eq_mul] at hx
  rw [hx, hc]
  ring

private theorem diskLimit {φ : ℂ × ℂ → ℂ} {z X : ℂ → ℂ}
    (hp : AnalyticAt ℂ φ (0, 0)) (hX : AnalyticAt ℂ X 0) (h0 : X 0 = 0)
    (he : ∀ᶠ u in 𝓝 0, z (X u) = u ∧ φ (X u, 0) = φ (0, 0) + u^3 / 3) :
    ∃ r : ℝ, 0 < r ∧ AnalyticOnNhd ℂ X (closedBall 0 r) ∧
      (∀ u ∈ closedBall 0 r, z (X u) = u ∧ φ (X u, 0) = φ (0, 0) + u ^ 3 / 3) ∧
      TendstoUniformlyOn (fun s u => φ (X u, s) - φ (0, 0) - u ^ 3 / 3)
        (fun _ => 0) (𝓝 0) (closedBall 0 r) := by
  have ht : Tendsto (fun u => (X u, (0 : ℂ))) (𝓝 0) (𝓝 (0, 0)) := by
    simpa only [h0] using hX.continuousAt.tendsto.prodMk_nhds (tendsto_const_nhds (x := (0 : ℂ)))
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (he.and (hX.eventually_analyticAt.and (ht.eventually hp.eventually_analyticAt)))
  refine ⟨r, hr, fun u hu => (hs hu).2.1, fun u hu => (hs hu).1, ?_⟩
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall ..)]
  intro U hU u hu
  obtain ⟨⟨_, heq⟩, ha, hb⟩ := hs hu
  let K := fun p : ℂ × ℂ => φ (X p.2, p.1) - φ (0, 0) - p.2^3 / 3
  have hK : ContinuousAt K (0, u) :=
    by
      have hm : ContinuousAt (fun p : ℂ × ℂ => (X p.2, p.1)) (0,u) :=
        (ha.continuousAt.comp (f := Prod.snd) continuousAt_snd).prodMk continuousAt_fst
      have hn : ContinuousAt (fun p : ℂ × ℂ => φ (X p.2, p.1)) (0,u) :=
        hb.continuousAt.comp (f := fun p : ℂ × ℂ => (X p.2, p.1)) hm
      unfold K
      exact (hn.sub continuousAt_const).sub (by fun_prop)
  have he0 : K (0,u) = 0 := by simp [K, heq]
  have htK := hK.tendsto
  rw [he0] at htK
  obtain ⟨v, hv, w, hw, hsub⟩ := mem_nhds_prod_iff.mp (htK (mem_nhds_left 0 hU))
  exact ⟨w, mem_nhdsWithin_of_mem_nhds hw, eventually_of_mem hv
    (fun s h y hy => hsub (show (s,y) ∈ v ×ˢ w from ⟨h, hy⟩))⟩

private theorem cubeBranch {c : ℂ} (hc : c ≠ 0) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b (c^3) ∧ b (c^3) = c ∧
      (∀ᶠ v in 𝓝 (c^3), b v ^ 3 = v) ∧
      (conj c = c → ∀ᶠ v in 𝓝 (c^3), conj v = v → conj (b v) = b v) := by
  let f := fun x : ℂ => x^3
  have ha : AnalyticAt ℂ f c := by unfold f; fun_prop
  have hd : deriv f c = 3*c^2 := by simp [f]
  have hn : deriv f c ≠ 0 := by rw [hd]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hc)
  have hl := ha.hasStrictDerivAt.eventually_left_inverse hn
  refine ⟨_, ha.analyticAt_localInverse hn, hl.self_of_nhds,
    ha.hasStrictDerivAt.eventually_right_inverse hn, fun h =>
      realInverse ha.hasStrictDerivAt hn h ?_ ?_ hl⟩
  · simp [hd, h, map_ofNat]
  · exact Eventually.of_forall fun x hx => by simp [f, hx]

private theorem coordinate {φ : ℂ × ℂ → ℂ} {c : ℂ} (h : foldInput φ c) (hc : c ≠ 0) :
    ∃ z : ℂ → ℂ, z 0 = 0 ∧ HasDerivAt z c 0 ∧ AnalyticAt ℂ z 0 ∧
      (∀ᶠ x in 𝓝 0, φ (x, 0) = φ (0, 0) + z x ^ 3 / 3) ∧
      ((conj c = c ∧ ∀ᶠ x in 𝓝 (0 : ℂ), conj x = x → conj (φ (x, 0)) = φ (x, 0)) →
        ∀ᶠ x in 𝓝 (0 : ℂ), conj x = x → conj (z x) = z x) ∧
      ((∀ᶠ x in 𝓝 (0 : ℂ), φ (-x, 0) = -φ (x, 0)) →
        ∀ᶠ x in 𝓝 (0 : ℂ), z (-x) = -z x) := by
  obtain ⟨g, hg, hg0, he⟩ := factorFold h
  obtain ⟨b, hb, hb0, hi, hr⟩ := cubeBranch hc
  have ht : Tendsto g (𝓝 0) (𝓝 (c^3)) := hg0 ▸ hg.continuousAt.tendsto
  have ha : AnalyticAt ℂ (fun x => b (g x)) 0 :=
    (show AnalyticAt ℂ b (g 0) by rwa [hg0]).comp hg
  refine ⟨fun x => x * b (g x), by simp, ?_, analyticAt_id.mul ha, ?_, ?_, ?_⟩
  · simpa [hg0, hb0] using! (hasDerivAt_id' (0 : ℂ)).mul ha.differentiableAt.hasDerivAt
  · filter_upwards [he, ht.eventually hi] with x hx hy
    rw [hx, mul_pow, hy]
  · rintro ⟨hc', hp⟩
    have h0 := hp.self_of_nhds (map_zero _)
    filter_upwards [he, hp, ht.eventually (hr hc')] with x hx hy hz e
    rw [map_mul, e]
    by_cases hn : x = 0
    · simp [hn]
    congr 1
    apply hz
    have H := hy e
    rw [hx, map_add, h0, map_div₀, map_mul, map_pow, e, map_ofNat] at H
    exact mul_left_cancel₀ (pow_ne_zero 3 hn)
      ((div_left_inj' (by norm_num : (3 : ℂ) ≠ 0)).mp (add_left_cancel H))
  · intro hp
    have h0 := hp.self_of_nhds
    rw [neg_zero] at h0
    have hz : φ (0, 0) = 0 := by linear_combination h0 / 2
    have ht' : Tendsto (fun x : ℂ => -x) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : ℂ))
    filter_upwards [he, hp, ht'.eventually he] with x hx hy hn
    have H : g (-x) = g x := by
      by_cases hx0 : x = 0
      · simp [hx0]
      apply mul_left_cancel₀ (pow_ne_zero 3 hx0)
      rw [hn, hx, hz] at hy
      linear_combination -3 * hy
    rw [H, neg_mul]
/-- Initial cubic coordinate of AN15-D01-FOLD, including the symmetry used in the Bessel transition. -/
theorem initialFold :
  ∀ (φ : ℂ × ℂ → ℂ) (c : ℂ), foldInput φ c →
    ∃ z X : ℂ → ℂ, z 0 = 0 ∧ X 0 = 0 ∧ HasDerivAt z c 0 ∧
      AnalyticAt ℂ z 0 ∧ AnalyticAt ℂ X 0 ∧
      (∀ᶠ x in 𝓝 0, X (z x) = x ∧ φ (x, 0) = φ (0, 0) + z x ^ 3 / 3) ∧
      ((conj c = c ∧ ∀ᶠ x in 𝓝 (0 : ℂ), conj x = x → conj (φ (x, 0)) = φ (x, 0)) →
        ∀ᶠ x in 𝓝 (0 : ℂ), conj x = x → conj (z x) = z x ∧ conj (X x) = X x) ∧
      ((∀ᶠ x in 𝓝 (0 : ℂ), φ (-x, 0) = -φ (x, 0)) →
        ∀ᶠ x in 𝓝 (0 : ℂ), z (-x) = -z x) ∧
      ∃ r : ℝ, 0 < r ∧ AnalyticOnNhd ℂ X (closedBall 0 r) ∧
        (∀ u ∈ closedBall 0 r, z (X u) = u ∧ φ (X u, 0) = φ (0, 0) + u ^ 3 / 3) ∧
        TendstoUniformlyOn (fun s u => φ (X u, s) - φ (0, 0) - u ^ 3 / 3)
          (fun _ => 0) (𝓝 0) (closedBall 0 r) := by
  intro φ c h
  have hc : c ≠ 0 := by
    have hn := div_ne_zero h.2.2.2.1 (by norm_num : (2 : ℂ) ≠ 0)
    rw [← h.2.2.2.2] at hn
    exact fun e => hn (by simp [e])
  obtain ⟨z, hz, hd, ha, he, hr, ho⟩ := coordinate h hc
  have hn : deriv z 0 ≠ 0 := hd.deriv.symm ▸ hc
  let X := ha.hasStrictDerivAt.localInverse _ _ _ hn
  have hl : ∀ᶠ x in 𝓝 0, X (z x) = x := ha.hasStrictDerivAt.eventually_left_inverse hn
  have hi : ∀ᶠ u in 𝓝 0, z (X u) = u := by
    simpa only [hz] using ha.hasStrictDerivAt.eventually_right_inverse hn
  have hX : AnalyticAt ℂ X 0 := by simpa only [hz] using ha.analyticAt_localInverse hn
  have h0 : X 0 = 0 := by simpa only [hz] using hl.self_of_nhds
  refine ⟨z, X, hz, h0, hd, ha, hX, hl.and he, ?_, ho, diskLimit h.1 hX h0 ?_⟩
  · intro H
    have hx := realInverse ha.hasStrictDerivAt hn (map_zero _) (by rw [hd.deriv, H.1])
      (hr H) hl
    rw [hz] at hx
    filter_upwards [hr H, hx] with x h1 h2 e
    exact ⟨h1 e, h2 e⟩
  · have ht : Tendsto X (𝓝 0) (𝓝 0) := by simpa only [h0] using hX.continuousAt.tendsto
    filter_upwards [ht.eventually he, hi] with u hu hv
    exact ⟨hv, by rwa [hv] at hu⟩

end JointExpansions.AN15
