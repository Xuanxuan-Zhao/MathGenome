import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Petals
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Set Asymptotics
open scoped Topology BigOperators

namespace YeChenII.Petals

open PetalSpec

private theorem isOpen_halfPlane (R : ℝ) : IsOpen (rightHalfPlane R) :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem halfPlane_ne_zero {R : ℝ} (hR : 0 < R) {w : ℂ}
    (hw : w ∈ rightHalfPlane R) : w ≠ 0 := by
  intro h
  have : 0 < w.re := hR.trans hw
  simp [h] at this

private noncomputable def scale (l : ℕ) (a : ℂ) : ℂ :=
  -(1 : ℂ) / ((l : ℂ) * a)

private theorem scale_ne_zero {l : ℕ} {a : ℂ} (hl : 0 < l) (ha : a ≠ 0) :
    scale l a ≠ 0 := by simp [scale, ha, hl.ne']

private theorem coordinate_eq (l : ℕ) (a z : ℂ) :
    coordinate l a z = scale l a / z ^ l := by simp [coordinate, scale, div_div]

private theorem pow_eq_div_of_coordinate {l : ℕ} {a z w : ℂ} (hw : w ≠ 0)
    (h : coordinate l a z = w) : z ^ l = scale l a / w := by
  rw [coordinate_eq] at h
  have hz : z ^ l ≠ 0 := by intro hz; simp_all
  apply (eq_div_iff hw).2
  rw [← h, mul_div_cancel₀ _ hz]

private theorem coordinate_of_pow_eq_div {l : ℕ} {a z w : ℂ} (hk : scale l a ≠ 0)
    (hw : w ≠ 0) (h : z ^ l = scale l a / w) : coordinate l a z = w := by
  rw [coordinate_eq, h]
  field_simp

theorem inverse_branch : inverse_branch_type := by
  intro l a R hl ha hR w₀ hw₀ z₀ h₀
  have hlC : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  let Q : ℂ → ℂ := fun w => Complex.exp (-(Complex.log w) / l)
  have hQ {w : ℂ} (hw : w ≠ 0) : Q w ^ l = w⁻¹ := by
    change Complex.exp (-(Complex.log w) / l) ^ l = _
    rw [← Complex.exp_nat_mul]
    have h : (l : ℂ) * (-Complex.log w / l) = -Complex.log w := by field_simp
    rw [h, Complex.exp_neg, Complex.exp_log hw]
  have hw₀' := halfPlane_ne_zero hR hw₀
  have hQ₀ : Q w₀ ≠ 0 := Complex.exp_ne_zero _
  refine ⟨fun w => z₀ / Q w₀ * Q w, ⟨?_, ?_⟩, div_mul_cancel₀ _ hQ₀⟩
  · intro w hw
    have hm : w ∈ Complex.slitPlane := Or.inl (hR.trans hw)
    have hlog := analyticAt_clog hm
    have han : AnalyticAt ℂ (fun w => -(Complex.log w) / l) w := by
      exact hlog.neg.div_const
    exact analyticAt_const.mul (analyticAt_cexp.comp han)
  · intro w hw
    have hw' := halfPlane_ne_zero hR hw
    apply coordinate_of_pow_eq_div (scale_ne_zero hl ha) hw'
    rw [mul_pow, div_pow, hQ hw₀', hQ hw', pow_eq_div_of_coordinate hw₀' h₀]
    field_simp

private theorem analytic_factor_of_bigO {f : ℂ → ℂ} {n : ℕ}
    (hf : AnalyticAt ℂ f 0) (hb : f =O[𝓝 0] (fun z : ℂ => z ^ n)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝 0, f z = z ^ n * g z := by
  suffices hn : (n : ℕ∞) ≤ analyticOrderAt f 0 by
    simpa [smul_eq_mul] using ((natCast_le_analyticOrderAt hf).mp hn)
  by_cases ht : analyticOrderAt f 0 = ⊤
  · simp [ht]
  · rw [← Nat.cast_analyticOrderNatAt ht, ENat.natCast_le_natCast]
    by_contra! h
    let m := analyticOrderNatAt f 0
    have ht' : (fun z : ℂ => z ^ m) =O[𝓝 0] f := by
      simpa [m] using (hf.isTheta_pow_sub ht).symm.isBigO
    have hfreq : ∃ᶠ z : ℂ in 𝓝 0, z ^ m ≠ 0 := by
      have hmem : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ∈ ({0} : Set ℂ)ᶜ := self_mem_nhdsWithin
      exact (hmem.frequently.mono (fun z hz => pow_ne_zero m (by simpa using hz))).filter_mono
        nhdsWithin_le_nhds
    exact isLittleO_irrefl hfreq ((ht'.trans hb).trans_isLittleO (isLittleO_pow_pow h))

private theorem tangent_factor {T : ℂ → ℂ} {l : ℕ} {a : ℂ}
    (hT : TangentReturn T l a) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b 0 ∧ b 0 = a ∧
      ∀ᶠ z in 𝓝 0, T z = z * (1 + z ^ l * b z) := by
  obtain ⟨hTa, hTb⟩ := hT
  have hrem : AnalyticAt ℂ (fun z => T z - z - a * z ^ (l + 1)) 0 := by fun_prop
  obtain ⟨g, hg, heq⟩ := analytic_factor_of_bigO hrem hTb
  refine ⟨fun z => a + z * g z, by fun_prop, by simp, ?_⟩
  filter_upwards [heq] with z hz
  simp only [pow_succ] at hz
  linear_combination hz

private theorem hasDerivAt_coordinate {l : ℕ} {a z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (coordinate l a) (-(l : ℂ) * coordinate l a z / z) z := by
  have h := (hasDerivAt_const z (scale l a)).div ((hasDerivAt_id z).pow l) (pow_ne_zero l hz)
  convert h using 1
  · ext x
    simp [coordinate_eq]
  · rw [coordinate_eq]
    simp only [id_eq, zero_mul, zero_sub, mul_one]
    field_simp
    cases l with
    | zero => simp
    | succ l => simp [pow_succ]; ring

private theorem coordinate_deriv_ne_zero {l : ℕ} {a z : ℂ} (hl : 0 < l) (ha : a ≠ 0)
    (hz : z ≠ 0) : deriv (coordinate l a) z ≠ 0 := by
  rw [(hasDerivAt_coordinate hz).deriv, coordinate_eq]
  simp [hl.ne', scale_ne_zero hl ha, hz]

/-- The coordinate step differs from the translation by a holomorphic germ vanishing at zero. -/
private theorem translated_germ {T : ℂ → ℂ} {l : ℕ} {a : ℂ}
    (hl : 0 < l) (ha : a ≠ 0) (hT : TangentReturn T l a) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E 0 ∧ E 0 = 0 ∧
      ∀ᶠ z in 𝓝 0, z ≠ 0 →
        T z ≠ 0 ∧ coordinate l a (T z) = coordinate l a z + 1 + E z := by
  obtain ⟨b, hb, hb₀, hT_eq⟩ := tangent_factor hT
  let q : ℂ → ℂ := fun z => 1 + z ^ l * b z
  let G : ℂ → ℂ := fun z => ∑ i ∈ Finset.range l, q z ^ i
  have hq : AnalyticAt ℂ q 0 := by dsimp [q]; fun_prop
  have hq₀ : q 0 = 1 := by simp [q, hl.ne']
  have hG : AnalyticAt ℂ G 0 :=
    Finset.analyticAt_fun_sum _ fun i _ => hq.pow i
  have hG₀ : G 0 = l := by simp [G, hq₀]
  let E : ℂ → ℂ := fun z => -scale l a * b z * G z / q z ^ l - 1
  have hE : AnalyticAt ℂ E 0 :=
    (((analyticAt_const.mul hb).mul hG).div (hq.pow l) (by simp [hq₀])).sub analyticAt_const
  have hlC : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  refine ⟨E, hE, ?_, ?_⟩
  · simp only [E, hb₀, hG₀, hq₀, one_pow, div_one, scale]
    field_simp
    ring
  · have hq_ne : ∀ᶠ z in 𝓝 0, q z ≠ 0 :=
      hq.continuousAt.eventually_ne (by simp [hq₀])
    filter_upwards [hT_eq, hq_ne] with z htz hqz hz
    change T z = z * q z at htz
    refine ⟨by rw [htz]; exact mul_ne_zero hz hqz, ?_⟩
    have hg := geom_sum_mul (q z) l
    change G z * (q z - 1) = q z ^ l - 1 at hg
    have hsub : q z - 1 = z ^ l * b z := by simp [q]
    rw [hsub] at hg
    simp only [coordinate_eq, htz, mul_pow, E]
    field_simp
    linear_combination (scale l a) * hg


private theorem norm_coordinate_mul {l : ℕ} {a z : ℂ} (hz : z ≠ 0) :
    ‖coordinate l a z‖ * ‖z‖ ^ l = ‖scale l a‖ := by
  rw [coordinate_eq, norm_div, norm_pow, div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))]

private theorem norm_point_eq {l : ℕ} {a z : ℂ} (hl : 0 < l) (ha : a ≠ 0) (hz : z ≠ 0) :
    ‖z‖ = ‖scale l a‖ ^ (1 / (l : ℝ)) *
      ‖coordinate l a z‖ ^ (-(1 / (l : ℝ))) := by
  have hW : 0 < ‖coordinate l a z‖ := by
    rw [coordinate_eq, norm_div]
    exact div_pos (norm_pos_iff.mpr (scale_ne_zero hl ha)) (norm_pos_iff.mpr (pow_ne_zero _ hz))
  have h : ‖z‖ ^ l = ‖scale l a‖ / ‖coordinate l a z‖ := by
    exact (eq_div_iff hW.ne').2 (by rw [mul_comm, norm_coordinate_mul hz])
  have hlR : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  have he := congrArg (fun x : ℝ => x ^ (1 / (l : ℝ))) h
  change (‖z‖ ^ l) ^ (1 / (l : ℝ)) = _ at he
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z)] at he
  rw [mul_one_div_cancel hlR, Real.rpow_one, Real.div_rpow (norm_nonneg _) hW.le] at he
  rwa [Real.rpow_neg hW.le, ← div_eq_mul_inv]

theorem coordinate_estimates : coordinate_estimates_type := by
  intro T l a hl ha hT
  obtain ⟨E, hE, hE₀, hEq⟩ := translated_germ hl ha hT
  have hB : E =O[𝓝 0] (fun z : ℂ => z) := by
    simpa [hE₀] using hE.differentiableAt.hasDerivAt.isBigO_sub
  obtain ⟨B, hBpos, hB⟩ := hB.exists_pos
  have hDb : ∀ᶠ z in 𝓝 (0 : ℂ), ‖deriv E z‖ < ‖deriv E 0‖ + 1 :=
    (hE.deriv.continuousAt.norm).eventually_lt continuousAt_const (by simp)
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff_ball.mp
    (hEq.and (hB.bound.and (hDb.and hE.eventually_analyticAt)))
  let p : ℝ := 1 / (l : ℝ)
  let K : ℝ := ‖scale l a‖ ^ p
  have hK : 0 < K := Real.rpow_pos_of_pos (norm_pos_iff.mpr (scale_ne_zero hl ha)) _
  have hlR : 1 ≤ (l : ℝ) := by exact_mod_cast hl
  let D : ℝ := ‖deriv E 0‖ + 1
  let C : ℝ := max B D * K
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := mul_pos (hD.trans_le (le_max_right ..)) hK
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro z hz hzd
  have hz' : z ≠ 0 := norm_pos_iff.mp hz
  have hzball : z ∈ Metric.ball (0 : ℂ) δ := by simpa [Metric.mem_ball] using hzd
  obtain ⟨hEqz, hBz, hDbz, hEz⟩ := hnear z hzball
  obtain ⟨hTz, hez⟩ := hEqz hz'
  have hLoc : coordinate l a ∘ T =ᶠ[𝓝 z] (fun u => coordinate l a u + 1 + E u) := by
    filter_upwards [(Metric.isOpen_ball.mem_nhds hzball), (isOpen_ne.mem_nhds hz' :
      {u : ℂ | u ≠ 0} ∈ 𝓝 z)] with u hu hu'
    exact ((hnear u hu).1 hu').2
  have hCoord : AnalyticAt ℂ (coordinate l a) z := by
    simp only [funext (coordinate_eq l a)]
    exact analyticAt_const.div (analyticAt_id.pow l) (pow_ne_zero _ hz')
  have hAn : AnalyticAt ℂ (coordinate l a ∘ T) z :=
    ((hCoord.add analyticAt_const).add hEz).congr hLoc.symm
  have hDer : deriv (coordinate l a ∘ T) z = deriv (coordinate l a) z + deriv E z := by
    have hh := ((hCoord.differentiableAt.hasDerivAt.add_const 1).add
      hEz.differentiableAt.hasDerivAt)
    exact (hh.congr_of_eventuallyEq hLoc).deriv
  have hZnorm : ‖z‖ = K * ‖coordinate l a z‖ ^ (-p) := norm_point_eq hl ha hz'
  have hWnorm : 0 < ‖coordinate l a z‖ := by
    rw [coordinate_eq, norm_div, norm_pow]
    exact div_pos (norm_pos_iff.mpr (scale_ne_zero hl ha)) (pow_pos hz _)
  refine ⟨hTz, hAn, ?_, ?_⟩
  · rw [hez, show coordinate l a z + 1 + E z - coordinate l a z - 1 = E z by ring]
    calc
      ‖E z‖ ≤ B * ‖z‖ := hBz
      _ ≤ max B D * ‖z‖ := mul_le_mul_of_nonneg_right (le_max_left ..) hz.le
      _ = _ := by rw [hZnorm]; simp [C, p, mul_assoc]
  · rw [hDer, add_div, div_self (coordinate_deriv_ne_zero hl ha hz')]
    simp only [add_sub_cancel_left, norm_div, (hasDerivAt_coordinate hz').deriv,
      norm_neg, norm_mul, Complex.norm_natCast]
    rw [div_div_eq_mul_div, mul_comm ‖deriv E z‖, mul_comm (l : ℝ), mul_div_assoc]
    calc
      ‖z‖ * (‖deriv E z‖ / (‖coordinate l a z‖ * l))
          ≤ ‖z‖ * (max B D / ‖coordinate l a z‖) := by
            gcongr
            · exact hDbz.le.trans (le_max_right ..)
            · exact le_mul_of_one_le_right hWnorm.le hlR
      _ = _ := by
        rw [hZnorm, show (-1 - 1 / (l : ℝ)) = -p + -1 by dsimp [p]; ring,
          Real.rpow_add hWnorm, Real.rpow_neg_one]
        simp only [C, div_eq_mul_inv]
        ring


private theorem branch_ne_zero {l : ℕ} {a : ℂ} {r : ℝ} {Z : ℂ → ℂ}
    (hl : 0 < l) (hr : 0 < r) (hZ : InverseBranch l a r Z)
    {w : ℂ} (hw : w ∈ rightHalfPlane r) : Z w ≠ 0 := by
  intro hz
  exact halfPlane_ne_zero hr hw (by simpa [hz, coordinate, hl.ne'] using (hZ.2 w hw).symm)

private theorem branch_derivative {l : ℕ} {a : ℂ} {r : ℝ} {Z : ℂ → ℂ}
    (hl : 0 < l) (hr : 0 < r) (hZ : InverseBranch l a r Z) {w : ℂ}
    (hw : w ∈ rightHalfPlane r) :
    HasDerivAt Z (-Z w / ((l : ℂ) * w)) w := by
  have hz := branch_ne_zero hl hr hZ hw
  have hw' := halfPlane_ne_zero hr hw
  have hd := (hZ.1 w hw).differentiableAt.hasDerivAt
  have hcomp := (hasDerivAt_coordinate (l := l) (a := a) hz).comp w hd
  have he : (coordinate l a ∘ Z) =ᶠ[𝓝 w] (fun u => u) := by
    filter_upwards [(isOpen_halfPlane r).mem_nhds hw] with u hu
    exact hZ.2 u hu
  have hprod := (hcomp.congr_of_eventuallyEq he.symm).unique (hasDerivAt_id w)
  rw [hZ.2 w hw] at hprod
  have hlC : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  convert hd using 1
  symm
  apply (eq_div_iff (mul_ne_zero hlC hw')).2
  field_simp at hprod
  linear_combination -hprod

private theorem pow_inj_near_one {l : ℕ} (hl : 0 < l) :
    ∃ ε : ℝ, 0 < ε ∧ Set.InjOn (fun u : ℂ => u ^ l) (Metric.ball 1 ε) := by
  have hne : ((l : ℂ) * (1 : ℂ) ^ (l - 1)) ≠ 0 := by simp [hl.ne']
  obtain ⟨ε, hε, hInv⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hasStrictDerivAt_pow l (1 : ℂ)).eventually_left_inverse hne)
  exact ⟨ε, hε, fun u hu v hv he => (hInv u hu).symm.trans ((congrArg _ he).trans (hInv v hv))⟩

/-- On the intersection with a radius-two disk, the inverse branch changes by at most
8 / ‖w‖ relative to its value at the center. -/
private theorem branch_variation {l : ℕ} {a : ℂ} {r : ℝ} {Z : ℂ → ℂ}
    (hl : 0 < l) (hr : 0 < r) (hZ : InverseBranch l a r Z)
    {w v : ℂ} (hw : w ∈ rightHalfPlane r) (hv : v ∈ rightHalfPlane r)
    (hw4 : 4 ≤ ‖w‖) (hvw : ‖v - w‖ ≤ 2) :
    ‖Z v / Z w - 1‖ ≤ 8 / ‖w‖ := by
  let s := rightHalfPlane r ∩ Metric.closedBall w 2
  have hs : Convex ℝ s := (convex_halfSpace_re_gt r).inter (convex_closedBall w 2)
  have hws : w ∈ s := ⟨hw, Metric.mem_closedBall_self (by norm_num)⟩
  have hvs : v ∈ s := ⟨hv, by simpa [Metric.mem_closedBall, dist_eq_norm] using hvw⟩
  have hz := branch_ne_zero hl hr hZ hw
  have hzn := norm_pos_iff.mpr hz
  have hwn : 0 < ‖w‖ := by linarith
  have hbnd (u : ℂ) (hu : u ∈ s) : ‖deriv Z u‖ ≤ 4 * ‖Z w‖ / ‖w‖ := by
    have hu2 : ‖u - w‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu.2
    have hwu : ‖w‖ ≤ 2 * ‖u‖ := by
      have hh : ‖w‖ ≤ ‖w - u‖ + ‖u‖ := by
        simpa only [sub_add_cancel] using norm_add_le (w - u) u
      rw [norm_sub_rev] at hh
      linarith
    have hun : 0 < ‖u‖ := by linarith
    have he₁ := norm_coordinate_mul (l := l) (a := a) (branch_ne_zero hl hr hZ hu.1)
    have he₂ := norm_coordinate_mul (l := l) (a := a) hz
    rw [hZ.2 u hu.1] at he₁
    rw [hZ.2 w hw] at he₂
    have hpow : ‖Z u‖ ^ l ≤ (2 * ‖Z w‖) ^ l := by
      rw [mul_pow]
      have htwo : (2 : ℝ) ≤ 2 ^ l := by
        simpa using (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show 1 ≤ l from hl))
      have hle : ‖Z u‖ ^ l ≤ 2 * ‖Z w‖ ^ l := by
        apply le_of_mul_le_mul_left _ hun
        calc
          ‖u‖ * ‖Z u‖ ^ l = ‖w‖ * ‖Z w‖ ^ l := he₁.trans he₂.symm
          _ ≤ (2 * ‖u‖) * ‖Z w‖ ^ l := by gcongr
          _ = _ := by ring
      exact hle.trans (mul_le_mul_of_nonneg_right htwo (by positivity))
    have hZle : ‖Z u‖ ≤ 2 * ‖Z w‖ :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) hl.ne').mp hpow
    rw [(branch_derivative hl hr hZ hu.1).deriv, norm_div, norm_neg, norm_mul,
      Complex.norm_natCast]
    have hlR : 1 ≤ (l : ℝ) := by exact_mod_cast hl
    calc
      ‖Z u‖ / ((l : ℝ) * ‖u‖) ≤ (2 * ‖Z w‖) / (‖w‖ / 2) := by
        gcongr
        exact (by linarith : ‖w‖ / 2 ≤ ‖u‖).trans (le_mul_of_one_le_left hun.le hlR)
      _ = _ := by ring
  have hdiff := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hZ.1 u hu.1).differentiableAt) hbnd hs hws hvs
  have hdiff' : ‖Z v - Z w‖ ≤ (8 / ‖w‖) * ‖Z w‖ := by
    calc
      _ ≤ (4 * ‖Z w‖ / ‖w‖) * 2 := hdiff.trans (mul_le_mul_of_nonneg_left hvw (by positivity))
      _ = _ := by ring
  rwa [show Z v / Z w - 1 = (Z v - Z w) / Z w by rw [sub_div, div_self hz],
    norm_div, div_le_iff₀ hzn]


/-- Linear escape makes the derivative errors summable along the orbit. -/
private theorem product_bound_of_re_growth {W : ℂ → ℂ} {w : ℂ} {p C : ℝ}
    (hp : 0 < p) (hC : 0 < C)
    (hg : ∀ j : ℕ, ((j : ℝ) + 1) / 2 ≤ ‖(W^[j]) w‖)
    (hd : ∀ j : ℕ, ‖deriv W ((W^[j]) w) - 1‖ ≤ C * ‖(W^[j]) w‖ ^ (-1 - p)) :
    ∃ M : ℝ, ∀ n : ℕ, ‖∏ j ∈ Finset.range n, deriv W ((W^[j]) w)‖ ≤ M := by
  let q : ℝ := -1 - p
  let b : ℕ → ℝ := fun j => (C * (1 / 2 : ℝ) ^ q) * ((j : ℝ) + 1) ^ q
  have hs₀ : Summable (fun j : ℕ => (j : ℝ) ^ q) :=
    Real.summable_nat_rpow.mpr (by dsimp [q]; linarith)
  have hs₁ := (summable_nat_add_iff 1).mpr hs₀
  have hs : Summable b := by simpa [b, Nat.cast_add] using hs₁.mul_left (C * (1 / 2 : ℝ) ^ q)
  have hb (j : ℕ) : 0 ≤ b j := by dsimp [b]; positivity
  have hbd (j : ℕ) : ‖deriv W ((W^[j]) w)‖ ≤ 1 + b j := by
    have ht : ‖deriv W ((W^[j]) w)‖ ≤ 1 + ‖deriv W ((W^[j]) w) - 1‖ := by
      have h := norm_add_le (deriv W ((W^[j]) w) - 1) (1 : ℂ)
      rw [sub_add_cancel, norm_one, add_comm] at h
      exact h
    apply ht.trans (add_le_add_right ((hd j).trans ?_) 1)
    have hh := Real.rpow_le_rpow_of_nonpos (show 0 < ((j : ℝ) + 1) / 2 by positivity)
      (hg j) (show q ≤ 0 by dsimp [q]; linarith)
    calc
      _ ≤ C * (((j : ℝ) + 1) / 2) ^ q := mul_le_mul_of_nonneg_left hh hC.le
      _ = b j := by
        rw [div_eq_inv_mul, show (2 : ℝ)⁻¹ = 1 / 2 by ring, Real.mul_rpow (by positivity) (by positivity)]
        simp only [b, mul_assoc]
  refine ⟨Real.exp (∑' j, b j), fun n => ?_⟩
  rw [norm_prod]
  calc
    _ ≤ ∏ j ∈ Finset.range n, (1 + b j) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hbd j)
    _ ≤ Real.exp (∑ j ∈ Finset.range n, b j) := Real.prod_one_add_le_exp_sum _ hb
    _ ≤ _ := Real.exp_le_exp.mpr (hs.sum_le_tsum _ fun j _ => hb j)

theorem attracting_petals : attracting_petals_type := by
  intro T l a hl ha hT
  obtain ⟨δ, C, hδ, hC, hest⟩ := coordinate_estimates T l a hl ha hT
  obtain ⟨ε, hε, hpinj⟩ := pow_inj_near_one hl
  obtain ⟨b, hb, _, hTf⟩ := tangent_factor hT
  have hu₀ : (fun z : ℂ => z ^ l * b z) 0 = 0 := by simp [hl.ne']
  have hu : ContinuousAt (fun z : ℂ => z ^ l * b z) 0 := by
    have := hb.continuousAt
    fun_prop
  have hu_small : ∀ᶠ z : ℂ in 𝓝 0, ‖z ^ l * b z‖ < ε :=
    hu.norm.eventually_lt continuousAt_const (by simpa [hu₀] using hε)
  obtain ⟨η, hη, hnear⟩ := Metric.eventually_nhds_iff_ball.mp (hTf.and hu_small)
  let p : ℝ := 1 / (l : ℝ)
  let K : ℝ := ‖scale l a‖ ^ p
  have hp : 0 < p := by dsimp [p]; positivity
  have hlim := tendsto_rpow_neg_atTop hp
  have hlimK : Tendsto (fun x : ℝ => K * x ^ (-p)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := K)).mul hlim
  have hlimC : Tendsto (fun x : ℝ => C * x ^ (-p)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul hlim
  have hlarge : ∀ᶠ x : ℝ in atTop,
      K * x ^ (-p) < min δ η ∧ C * x ^ (-p) < 1 / 2 :=
    (hlimK.eventually (gt_mem_nhds (lt_min hδ hη))).and
      (hlimC.eventually (gt_mem_nhds (by norm_num)))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hlarge
  let R : ℝ := max R₀ (max 4 (8 / ε))
  have hR4 : 4 ≤ R := (le_max_left ..).trans (le_max_right ..)
  have hRε : 8 / ε ≤ R := (le_max_right ..).trans (le_max_right ..)
  have hR : 0 < R := by linarith
  refine ⟨R, C, hR, hC, ?_⟩
  intro r hRr Z hZ
  dsimp only
  let H := rightHalfPlane r
  let W := step T l a Z
  have hr : 0 < r := hR.trans_le hRr
  have hnormw {w : ℂ} (hw : w ∈ H) : R < ‖w‖ :=
    (hRr.trans_lt hw).trans_le (Complex.re_le_norm w)
  have hnormZ {w : ℂ} (hw : w ∈ H) : ‖Z w‖ = K * ‖w‖ ^ (-p) := by
    simpa [K, p, hZ.2 w hw] using norm_point_eq hl ha (branch_ne_zero hl hr hZ hw)
  have hpoint (w : ℂ) (hw : w ∈ H) :
      AnalyticAt ℂ W w ∧ W w ∈ H ∧ T (Z w) = Z (W w) ∧
      w.re + 1 / 2 ≤ (W w).re ∧
      ‖W w - w - 1‖ ≤ C * ‖w‖ ^ (-p) ∧
      ‖deriv W w - 1‖ ≤ C * ‖w‖ ^ (-1 - p) := by
    have hz := branch_ne_zero hl hr hZ hw
    have hRw := hnormw hw
    have hR₀w : R₀ ≤ ‖w‖ := (le_max_left ..).trans hRw.le
    obtain ⟨hsmall, herr⟩ := hR₀ ‖w‖ hR₀w
    rw [← hnormZ hw] at hsmall
    obtain ⟨_, hAn, hstep, hDer⟩ := hest (Z w) (norm_pos_iff.mpr hz) (lt_min_iff.mp hsmall).1
    rw [hZ.2 w hw] at hstep hDer
    change ‖W w - w - 1‖ ≤ _ at hstep
    have hAnW : AnalyticAt ℂ W w := hAn.comp (hZ.1 w hw)
    have hderW : deriv W w = deriv (coordinate l a ∘ T) (Z w) / deriv (coordinate l a) (Z w) := by
      have hc := (hasDerivAt_coordinate (l := l) (a := a) hz).comp w (branch_derivative hl hr hZ hw)
      have hloc : (coordinate l a ∘ Z) =ᶠ[𝓝 w] (fun u => u) := by
        filter_upwards [(isOpen_halfPlane r).mem_nhds hw] with u hu
        exact hZ.2 u hu
      have hprod := (hc.congr_of_eventuallyEq hloc.symm).unique (hasDerivAt_id w)
      have hdd := (hAn.differentiableAt.hasDerivAt.comp w (branch_derivative hl hr hZ hw)).deriv
      change deriv W w = _ at hdd
      have hinv : -Z w / ((l : ℂ) * w) = 1 / deriv (coordinate l a) (Z w) := by
        apply (eq_div_iff (coordinate_deriv_ne_zero hl ha hz)).2
        rw [(hasDerivAt_coordinate hz).deriv, mul_comm]
        exact hprod
      rw [hdd, hinv, mul_one_div]
    have hreal := (neg_le_abs (W w - w - 1).re).trans (Complex.abs_re_le_norm _)
    simp only [Complex.sub_re, Complex.one_re] at hreal
    have hincr : w.re + 1 / 2 ≤ (W w).re := by linarith
    have hv : W w ∈ H := by
      change r < (W w).re
      have : r < w.re := hw
      linarith
    have hvw : ‖W w - w‖ ≤ 2 := by
      have hh := norm_add_le (W w - w - 1) (1 : ℂ)
      simp only [sub_add_cancel, norm_one] at hh
      linarith
    obtain ⟨hTfact, hTsmall⟩ := hnear (Z w)
      (by simpa [Metric.mem_ball] using (lt_min_iff.mp hsmall).2)
    have hTw : T (Z w) / Z w ∈ Metric.ball (1 : ℂ) ε := by
      rw [Metric.mem_ball, dist_eq_norm, hTfact, mul_comm (Z w), mul_div_cancel_right₀ _ hz,
        add_sub_cancel_left]
      exact hTsmall
    have hZw : Z (W w) / Z w ∈ Metric.ball (1 : ℂ) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      apply (branch_variation hl hr hZ hw hv (hR4.trans hRw.le) hvw).trans_lt
      exact (div_lt_iff₀ (hR.trans hRw)).mpr
        (by nlinarith [(div_lt_iff₀ hε).mp (hRε.trans_lt hRw)])
    -- Both normalized values are in the same injectivity neighborhood of the power map.
    have heqPow : (T (Z w) / Z w) ^ l = (Z (W w) / Z w) ^ l := by
      simp only [div_pow]
      have hWT : coordinate l a (T (Z w)) = W w := rfl
      rw [pow_eq_div_of_coordinate (halfPlane_ne_zero hr hv) hWT,
        pow_eq_div_of_coordinate (halfPlane_ne_zero hr hv) (hZ.2 (W w) hv)]
    have hsame := hpinj hTw hZw heqPow
    exact ⟨hAnW, hv, (div_left_inj' hz).mp hsame, hincr, hstep, by rwa [hderW]⟩
  have hW : MapsTo W H H := fun w hw => (hpoint w hw).2.1
  have hconv : Convex ℝ H := convex_halfSpace_re_gt r
  have hNon : H.Nonempty := ⟨(↑(r + 1) : ℂ), by change r < _; simp⟩
  have hOpen : IsOpen (Z '' H) := by
    rcases hZ.1.is_constant_or_isOpen hconv.isPreconnected with ⟨k, hk⟩ | hOpen
    · obtain ⟨w, hw⟩ := hNon
      have hw₁ : w + 1 ∈ H := by
        change r < (w + 1).re
        have : r < w.re := hw
        simp only [Complex.add_re, Complex.one_re]
        linarith
      have he : Z w = Z (w + 1) := (hk w hw).trans (hk _ hw₁).symm
      have hc := congrArg (coordinate l a) he
      rw [hZ.2 w hw, hZ.2 (w + 1) hw₁] at hc
      exact False.elim (one_ne_zero (by linear_combination -hc : (1 : ℂ) = 0))
    · exact hOpen H Subset.rfl (isOpen_halfPlane r)
  have hgrowth {w : ℂ} (hw : w ∈ H) (n : ℕ) :
      w.re + (n : ℝ) / 2 ≤ ((W^[n]) w).re := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ]
      have hn := (hpoint _ (hW.iterate n hw)).2.2.2.1
      linarith
  refine ⟨hOpen, hNon.image _, ?_, fun w hw => (hpoint w hw).1, ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨W w, hW hw, (hpoint w hw).2.2.1.symm⟩
  · exact fun w hw => (hpoint w hw).2
  · intro w hw
    refine product_bound_of_re_growth hp hC ?_ (fun j => (hpoint _ (hW.iterate j hw)).2.2.2.2.2)
    intro j
    have hwre : r < w.re := hw
    linarith [hgrowth hw j, Complex.re_le_norm ((W^[j]) w)]
  · rintro _ ⟨w, hw, rfl⟩
    have he (n : ℕ) : (T^[n]) (Z w) = Z ((W^[n]) w) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        exact (hpoint _ (hW.iterate n hw)).2.2.1
    have hnorm_tendsto : Tendsto (fun n : ℕ => ‖(W^[n]) w‖) atTop atTop := by
      apply tendsto_atTop_mono (f := fun n : ℕ => w.re + (n : ℝ) / 2)
      · exact fun n => (hgrowth hw n).trans (Complex.re_le_norm _)
      · exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact (hlimK.comp hnorm_tendsto).congr (fun n => by
      rw [he n, hnormZ (hW.iterate n hw)]; rfl)

end YeChenII.Petals
