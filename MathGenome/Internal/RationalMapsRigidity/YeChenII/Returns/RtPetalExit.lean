import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtPetalExit
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Petals
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Julia
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Filter Set Metric Function
open scoped Topology BigOperators
open private scale scale_ne_zero coordinate_eq pow_eq_div_of_coordinate
  coordinate_of_pow_eq_div hasDerivAt_coordinate coordinate_deriv_ne_zero
  norm_point_eq norm_coordinate_mul from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Petals
open private iterate_mem_of_preimage from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Julia

namespace YeChenII.RtPetalExit

open RtPetalExitSpec PetalSpec
open DiskSpec (sphereFinite UnivalentOn)
open RatdefsSpec (Rat ratIterate)
open DynSpec (juliaSet IsPeriodic)

private theorem norm_near_center {w v : ℂ} {r : ℝ} (hv : v ∈ ball w r) :
    ‖w‖ - r < ‖v‖ := by
  have hv' := mem_ball.mp hv
  rw [dist_eq_norm] at hv'
  have h := norm_sub_norm_le w v
  rw [norm_sub_rev] at h
  linarith

private theorem branch_nonzero {m : ℕ} {c z v : ℂ} (hm : 0 < m)
    (hv : v ≠ 0) (he : coordinate m c z = v) : z ≠ 0 := by
  intro hz
  exact hv (by simpa [hz, coordinate, hm.ne'] using he.symm)

private theorem branch_exists {m : ℕ} {c w z : ℂ} (hm : 0 < m) (hc : c ≠ 0)
    (hw : 2 < ‖w‖) (hz : coordinate m c z = w) :
    ∃ Z, DiskBranch m c w Z ∧ Z w = z := by
  have hw₀ : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hm₀ : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  let q : ℂ → ℂ := fun v => Complex.exp (-(Complex.log (v / w)) / m)
  have hslit (v : ℂ) (hv : v ∈ ball w 2) : v / w ∈ Complex.slitPlane := by
    have hh := mem_ball.mp hv
    rw [dist_eq_norm] at hh
    have hsmall : ‖v / w - 1‖ < 1 := by
      rw [← div_self hw₀, ← sub_div, norm_div]
      exact (div_lt_one (norm_pos_iff.mpr hw₀)).mpr (hh.trans hw)
    have h := Complex.abs_re_le_norm (v / w - 1)
    rw [Complex.sub_re, Complex.one_re] at h
    exact Or.inl (by linarith [neg_le_abs ((v / w).re - 1)])
  refine ⟨fun v => z * q v, ⟨?_, ?_⟩, ?_⟩
  · intro v hv
    have hl : AnalyticAt ℂ (fun v => Complex.log (v / w)) v := by
      have hdiv : AnalyticAt ℂ (fun u : ℂ => u / w) v := analyticAt_id.div_const
      exact (analyticAt_clog (hslit v hv)).comp_of_eq hdiv rfl
    exact analyticAt_const.mul (analyticAt_cexp.comp hl.neg.div_const)
  · intro v hv
    have hv₀ : v ≠ 0 := norm_pos_iff.mp (by linarith [norm_near_center hv])
    have hq : q v ^ m = (v / w)⁻¹ := by
      dsimp [q]
      rw [← Complex.exp_nat_mul]
      have he : (m : ℂ) * (-Complex.log (v / w) / m) = -Complex.log (v / w) := by
        field_simp
      rw [he, Complex.exp_neg, Complex.exp_log (div_ne_zero hv₀ hw₀)]
    apply coordinate_of_pow_eq_div (scale_ne_zero hm hc) hv₀
    rw [mul_pow, hq, pow_eq_div_of_coordinate hw₀ hz]
    field_simp
  · simp [q, hw₀]

private theorem branch_hasDerivAt {m : ℕ} {c w v : ℂ} {Z : ℂ → ℂ}
    (hm : 0 < m) (hZ : DiskBranch m c w Z) (hv : v ∈ ball w 2) (hv₀ : v ≠ 0) :
    HasDerivAt Z (-Z v / ((m : ℂ) * v)) v := by
  have hz := branch_nonzero hm hv₀ (hZ.2 v hv)
  have hd := (hZ.1 v hv).differentiableAt.hasDerivAt
  have hcomp := (hasDerivAt_coordinate (l := m) (a := c) hz).comp v hd
  have he : (coordinate m c ∘ Z) =ᶠ[𝓝 v] id := by
    filter_upwards [isOpen_ball.mem_nhds hv] with u hu
    exact hZ.2 u hu
  have hp := (hcomp.congr_of_eventuallyEq he.symm).unique (hasDerivAt_id v)
  rw [hZ.2 v hv] at hp
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  convert hd using 1
  symm
  apply (eq_div_iff (mul_ne_zero hmC hv₀)).2
  field_simp at hp
  linear_combination -hp

private theorem norm_sub_sub_le {F : ℂ → ℂ} {w : ℂ} {r k : ℝ}
    (hF : AnalyticOnNhd ℂ F (ball w r))
    (hd : ∀ v ∈ ball w r, ‖deriv F v - 1‖ ≤ k)
    {x y : ℂ} (hx : x ∈ ball w r) (hy : y ∈ ball w r) :
    ‖F y - F x - (y - x)‖ ≤ k * ‖y - x‖ := by
  have hdiff (v : ℂ) (hv : v ∈ ball w r) :
      HasDerivAt (fun u => F u - u) (deriv F v - 1) v :=
    (hF v hv).differentiableAt.hasDerivAt.sub (hasDerivAt_id v)
  have he := (convex_ball w r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v hv => (hdiff v hv).hasDerivWithinAt) hd hx hy
  convert he using 2
  abel

private theorem injOn_of_deriv_close {F : ℂ → ℂ} {w : ℂ} {r k : ℝ}
    (hF : AnalyticOnNhd ℂ F (ball w r))
    (hd : ∀ v ∈ ball w r, ‖deriv F v - 1‖ ≤ k) (hk : k < 1) :
    InjOn F (ball w r) := by
  intro x hx y hy he
  by_contra hxy
  have he' := norm_sub_sub_le hF hd hx hy
  rw [he, sub_self, zero_sub, norm_neg] at he'
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
  nlinarith

private theorem univalent_of_deriv_close {F : ℂ → ℂ} {w : ℂ} {r k : ℝ}
    (hF : AnalyticOnNhd ℂ F (ball w r))
    (hd : ∀ v ∈ ball w r, ‖deriv F v - 1‖ ≤ k) (hk : k < 1) :
    UnivalentOn (ball w r) F :=
  ⟨⟨isOpen_ball, fun v hv => (hF v hv).differentiableAt⟩,
    injOn_of_deriv_close hF hd hk⟩

private theorem norm_large_imp_small {m : ℕ} {c : ℂ} (hm : 0 < m) (hc : c ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖coordinate m c z‖ → z ≠ 0 ∧ ‖z‖ < δ := by
  let p := 1 / (m : ℝ)
  have hp : 0 < p := by dsimp [p]; positivity
  have ht : Tendsto (fun x : ℝ => ‖scale m c‖ ^ p * x ^ (-p)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ‖scale m c‖ ^ p)).mul (tendsto_rpow_neg_atTop hp)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
  refine ⟨max 1 R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro z hz
  have hn : 0 < ‖coordinate m c z‖ := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).trans_le hz
  have hz₀ := branch_nonzero hm (norm_pos_iff.mp hn) (show coordinate m c z = _ from rfl)
  exact ⟨hz₀, (norm_point_eq hm hc hz₀).trans_lt (hR _ ((le_max_right _ _).trans hz))⟩

private theorem disk_step_analytic {T : ℂ → ℂ} {m : ℕ} {c : ℂ}
    (hm : 0 < m) (hc : c ≠ 0) (hT : TangentReturn T m c) :
    ∃ R C : ℝ, 4 < R ∧ 0 < C ∧ ∀ w : ℂ, R ≤ ‖w‖ →
      ∀ Z, DiskBranch m c w Z →
        AnalyticOnNhd ℂ (step T m c Z) (ball w 2) ∧
        ∀ v ∈ ball w 2,
          T (Z v) ≠ 0 ∧
          ‖step T m c Z v - v - 1‖ ≤ C * ‖v‖ ^ (-(1 / (m : ℝ))) ∧
          ‖deriv (step T m c Z) v - 1‖ ≤ C * ‖v‖ ^ (-1 - 1 / (m : ℝ)) ∧
          ‖deriv (step T m c Z) v - 1‖ ≤ 1 / 2 := by
  obtain ⟨δ, C, hδ, hC, hest⟩ := Petals.coordinate_estimates T m c hm hc hT
  obtain ⟨R₁, hR₁, hsmall⟩ := norm_large_imp_small hm hc hδ
  let p := 1 / (m : ℝ)
  have hp : 0 < 1 + p := by dsimp [p]; positivity
  have ht : Tendsto (fun x : ℝ => C * x ^ (-1 - p)) atTop (𝓝 0) := by
    simpa [neg_add, sub_eq_add_neg, add_comm] using
      (tendsto_const_nhds (x := C)).mul (tendsto_rpow_neg_atTop hp)
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  let R := max 5 (max R₁ R₂ + 2)
  have h4 : 4 < R := (by norm_num : (4 : ℝ) < 5).trans_le (le_max_left _ _)
  refine ⟨R, C, h4, hC, ?_⟩
  intro w hw Z hZ
  have hpoint (v : ℂ) (hv : v ∈ ball w 2) :
      AnalyticAt ℂ (step T m c Z) v ∧ T (Z v) ≠ 0 ∧
      ‖step T m c Z v - v - 1‖ ≤ C * ‖v‖ ^ (-p) ∧
      ‖deriv (step T m c Z) v - 1‖ ≤ C * ‖v‖ ^ (-1 - p) ∧
      ‖deriv (step T m c Z) v - 1‖ ≤ 1 / 2 := by
    have hvR := norm_near_center hv
    have hR1 : R₁ + 2 ≤ ‖w‖ := (add_le_add (le_max_left R₁ R₂) (le_refl 2)).trans
      ((le_max_right _ _).trans hw)
    have hR2 : R₂ + 2 ≤ ‖w‖ := (add_le_add (le_max_right R₁ R₂) (le_refl 2)).trans
      ((le_max_right _ _).trans hw)
    have hv₀ : v ≠ 0 := norm_pos_iff.mp (by linarith)
    obtain ⟨hz, hzδ⟩ := hsmall (Z v) (by rw [hZ.2 v hv]; linarith)
    obtain ⟨hTne, hAn, hs, hd⟩ := hest _ (norm_pos_iff.mpr hz) hzδ
    rw [hZ.2 v hv] at hs hd
    have hD := branch_hasDerivAt hm hZ hv hv₀
    have hinv : -Z v / ((m : ℂ) * v) = 1 / deriv (coordinate m c) (Z v) := by
      apply (eq_div_iff (coordinate_deriv_ne_zero hm hc hz)).2
      have hcomp := (hasDerivAt_coordinate (l := m) (a := c) hz).comp v hD
      have he : (coordinate m c ∘ Z) =ᶠ[𝓝 v] id := by
        filter_upwards [isOpen_ball.mem_nhds hv] with u hu
        exact hZ.2 u hu
      rw [(hasDerivAt_coordinate hz).deriv, mul_comm]
      exact (hcomp.congr_of_eventuallyEq he.symm).unique (hasDerivAt_id v)
    have hh := (hAn.differentiableAt.hasDerivAt.comp v hD).deriv
    change deriv (step T m c Z) v = _ at hh
    rw [hinv, mul_one_div] at hh
    rw [hh]
    exact ⟨hAn.comp (hZ.1 v hv), hTne, hs, hd, hd.trans (hR₂ _ (by linarith)).le⟩
  exact ⟨fun v hv => (hpoint v hv).1, fun v hv => (hpoint v hv).2⟩

theorem disk_steps : disk_steps_type := by
  intro T m c hm hc hT
  obtain ⟨R, C, hR, hC, H⟩ := disk_step_analytic hm hc hT
  refine ⟨R, C, hR, hC, fun w hw => ⟨?_, ?_⟩⟩
  · exact fun z hz => branch_exists hm hc (by linarith) hz
  · intro Z hZ
    obtain ⟨hAn, he⟩ := H w hw Z hZ
    exact ⟨univalent_of_deriv_close hAn (fun v hv => (he v hv).2.2.2) (by norm_num),
      fun v hv => ⟨(he v hv).1, (he v hv).2.1, (he v hv).2.2.1⟩⟩


private theorem coord_increment {T : ℂ → ℂ} {m : ℕ} {c z : ℂ}
    (h : ‖coordinate m c (T z) - coordinate m c z - 1‖ ≤ 1 / 2) :
    (coordinate m c z).re + 1 / 2 ≤ (coordinate m c (T z)).re ∧
      ‖coordinate m c (T z) - coordinate m c z‖ ≤ 2 := by
  have hr := Complex.abs_re_le_norm (coordinate m c (T z) - coordinate m c z - 1)
  simp only [Complex.sub_re, Complex.one_re] at hr
  constructor
  · linarith [neg_le_abs ((coordinate m c (T z)).re - (coordinate m c z).re - 1)]
  · have h' := norm_add_le (coordinate m c (T z) - coordinate m c z - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at h'
    linarith

private theorem large_coordinate_increment {T : ℂ → ℂ} {m : ℕ} {c : ℂ}
    (hm : 0 < m) (hc : c ≠ 0) (hT : TangentReturn T m c) :
    ∃ R : ℝ, 0 < R ∧ ∀ z, R ≤ ‖coordinate m c z‖ →
      (coordinate m c z).re + 1 / 2 ≤ (coordinate m c (T z)).re ∧
        ‖coordinate m c (T z) - coordinate m c z‖ ≤ 2 := by
  obtain ⟨δ, C, hδ, _, hest⟩ := Petals.coordinate_estimates T m c hm hc hT
  obtain ⟨R₁, hR₁, hsmall⟩ := norm_large_imp_small hm hc hδ
  have hp : 0 < 1 / (m : ℝ) := by positivity
  have ht : Tendsto (fun x : ℝ => C * x ^ (-(1 / (m : ℝ)))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul (tendsto_rpow_neg_atTop hp)
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  refine ⟨max R₁ R₂, hR₁.trans_le (le_max_left _ _), fun z hz => ?_⟩
  obtain ⟨hz₀, hzδ⟩ := hsmall z ((le_max_left _ _).trans hz)
  exact coord_increment ((hest z (norm_pos_iff.mpr hz₀) hzδ).2.2.1.trans
    (hR₂ _ ((le_max_right _ _).trans hz)).le)

private theorem sphere_iterate_eq_of_orbit {d l : ℕ} {f : Rat d}
    {a z : ℂ} {T : ℂ → ℂ} {U : Set ℂ}
    (hT : ∀ v ∈ U, ratIterate f l (sphereFinite (a + v)) = sphereFinite (a + T v))
    (n : ℕ) (hU : ∀ j < n, (T^[j]) z ∈ U) :
    ratIterate f (l * n) (sphereFinite (a + z)) = sphereFinite (a + (T^[n]) z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih (fun j hj => hU j (Nat.lt_succ_of_lt hj))
    change (f.val^[l * (n + 1)]) _ = _
    rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply]
    change ratIterate f l (ratIterate f (l * n) _) = _
    rw [h, iterate_succ_apply', hT _ (hU n (Nat.lt_succ_self n))]

private theorem petal_excludes_julia {d l m : ℕ} {f : Rat d} {a c : ℂ} {T : ℂ → ℂ}
    (hd : 2 ≤ d) (hl : 0 < l) (hm : 0 < m) (hc : c ≠ 0) (hT : TangentReturn T m c)
    (hagree : ∀ᶠ z : ℂ in 𝓝 0,
      ratIterate f l (sphereFinite (a + z)) = sphereFinite (a + T z)) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R < (coordinate m c z).re →
      sphereFinite (a + z) ∉ juliaSet f := by
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff_ball.mp hagree
  obtain ⟨R₁, hR₁, hsmall⟩ := norm_large_imp_small hm hc hδ
  obtain ⟨R₂, _, hR₂, _, hpetal⟩ := Petals.attracting_petals T m c hm hc hT
  let R := max R₁ R₂
  have hR : 0 < R := hR₁.trans_le (le_max_left _ _)
  refine ⟨R, hR, fun z hz hj => ?_⟩
  obtain ⟨Z, hZ, hcenter⟩ :=
    Petals.inverse_branch m c R hm hc hR (coordinate m c z) hz z rfl
  let U := Z '' rightHalfPlane R
  obtain ⟨hU, _, hmap, _⟩ := hpetal R (le_max_right _ _) Z hZ
  have hzU : z ∈ U := ⟨coordinate m c z, hz, hcenter⟩
  have hsmallU : U ⊆ ball 0 δ := by
    rintro _ ⟨w, hw, rfl⟩
    apply mem_ball_zero_iff.mpr
    apply (hsmall _ ?_).2
    rw [hZ.2 w hw]
    exact (le_max_left _ _).trans (hw.le.trans (Complex.re_le_norm w))
  let V := sphereFinite '' ((fun v : ℂ => a + v) '' U)
  let Bad := sphereFinite '' ((fun v : ℂ => a + v) '' ball (↑(δ + 2) : ℂ) 1)
  have hOpenV : IsOpen V :=
    OnePoint.isOpenMap_coe _ ((isOpenMap_add_left a) _ hU)
  have hOpenBad : IsOpen Bad :=
    OnePoint.isOpenMap_coe _ ((isOpenMap_add_left a) _ isOpen_ball)
  have hBadne : Bad.Nonempty := ⟨_, mem_image_of_mem _ (mem_image_of_mem _
    (mem_ball_self zero_lt_one))⟩
  obtain ⟨n, s, ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩, hs⟩ :=
    juliaSet_power_hits f hd hl hOpenV
      ⟨_, mem_image_of_mem _ (mem_image_of_mem _ hzU), hj⟩ hOpenBad hBadne
  have horbit : ∀ j : ℕ, (T^[j]) v ∈ U := fun j => hmap.iterate j hv
  change ratIterate f (l * n) (sphereFinite (a + v)) ∈ Bad at hs
  rw [sphere_iterate_eq_of_orbit (U := ball 0 δ) hlocal n
    (fun j _ => hsmallU (horbit j))] at hs
  obtain ⟨_, ⟨q, hq, rfl⟩, he⟩ := hs
  have hq' : q = (T^[n]) v :=
    add_left_cancel (D12Complex.sphereFinite_injective he)
  have hlarge : δ + 2 ≤ ‖(↑(δ + 2) : ℂ)‖ := by
    simpa using Complex.re_le_norm (↑(δ + 2) : ℂ)
  have hsmall' := mem_ball_zero_iff.mp (hsmallU (horbit n))
  rw [hq'] at hq
  linarith [norm_near_center hq]

private theorem first_exit_index {d l m : ℕ} {f : Rat d} {a c : ℂ} {T : ℂ → ℂ}
    (hd : 2 ≤ d) (hl : 0 < l) (hm : 0 < m) (hc : c ≠ 0) (hT : TangentReturn T m c)
    (hagree : ∀ᶠ z : ℂ in 𝓝 0,
      ratIterate f l (sphereFinite (a + z)) = sphereFinite (a + T z)) :
    ∃ R : ℝ, 0 < R ∧ ∀ (M : ℝ), R ≤ M → ∀ y : ℂ,
      sphereFinite (a + y) ∈ juliaSet f → M < ‖coordinate m c y‖ →
      let w : ℕ → ℂ := fun j => coordinate m c ((T^[j]) y)
      ∃ n : ℕ, 0 < n ∧ (∀ j < n, M < ‖w j‖) ∧ M - 2 ≤ ‖w n‖ ∧ ‖w n‖ ≤ M := by
  obtain ⟨R, hR, hinc⟩ := large_coordinate_increment hm hc hT
  obtain ⟨L, _, hL⟩ := petal_excludes_julia hd hl hm hc hT hagree
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff_ball.mp hagree
  obtain ⟨K, _, hK⟩ := norm_large_imp_small hm hc hδ
  refine ⟨max R K, hR.trans_le (le_max_left _ _), ?_⟩
  intro M hM y hj hy
  let w : ℕ → ℂ := fun j => coordinate m c ((T^[j]) y)
  have hRM : R ≤ M := (le_max_left _ _).trans hM
  have hKM : K ≤ M := (le_max_right _ _).trans hM
  have hstep (j : ℕ) (hj : M < ‖w j‖) :
      (w j).re + 1 / 2 ≤ (w (j + 1)).re ∧ ‖w (j + 1) - w j‖ ≤ 2 := by
    simpa only [w, iterate_succ_apply'] using hinc ((T^[j]) y) (hRM.trans hj.le)
  have hex : ∃ j, ‖w j‖ ≤ M := by
    by_contra! h
    have hg (j : ℕ) : (w 0).re + (j : ℝ) / 2 ≤ (w j).re := by
      induction j with
      | zero => simp
      | succ j ih => push_cast; linarith [(hstep j (h j)).1]
    obtain ⟨j, hjL⟩ := exists_nat_gt (2 * (L - (w 0).re))
    have hright : L < (w j).re := by linarith [hg j]
    have hnot := hL ((T^[j]) y) hright
    have hball (k : ℕ) : (T^[k]) y ∈ ball 0 δ :=
      mem_ball_zero_iff.mpr (hK _ (hKM.trans (h k).le)).2
    have he := sphere_iterate_eq_of_orbit hlocal j (fun k _ => hball k)
    rw [← he] at hnot
    exact hnot ((iterate_mem_of_preimage (juliaSet_preimage f) (l * j)
      (sphereFinite (a + y))).2 hj)
  let n := Nat.find hex
  have hmin (j : ℕ) (hj : j < n) : M < ‖w j‖ := lt_of_not_ge (Nat.find_min hex hj)
  have hn : ‖w n‖ ≤ M := Nat.find_spec hex
  have hn₀ : 0 < n := Nat.pos_of_ne_zero (fun hzero => hy.not_ge (by simpa [hzero, w] using hn))
  refine ⟨n, hn₀, hmin, ?_, hn⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn₀.ne'
  have hbefore := hmin j (by omega)
  have hdist := (hstep j hbefore).2
  change n = j + 1 at hj
  rw [← hj] at hdist
  have htriangle := norm_sub_norm_le (w j) (w n)
  rw [norm_sub_rev] at htriangle
  linarith


open MeasureTheory intervalIntegral in
private theorem orbit_sum_bound {p : ℝ} (hp : 0 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ℝ), 2 ≤ M → ∀ (w : ℕ → ℂ) (n : ℕ),
      (∀ j < n, M < ‖w j‖) →
      (∀ j < n, (w j).re + 1 / 2 ≤ (w (j + 1)).re ∧ ‖w (j + 1) - w j‖ ≤ 2) →
      (∑ j ∈ Finset.range n, ‖w j‖ ^ (-1 - p)) ≤ K * M ^ (-p) := by
  let q := -1 - p
  let D : ℝ := 3 ^ (-q)
  have hD : 0 < D := by dsimp [D]; positivity
  have hq : q < 0 := by dsimp [q]; linarith
  refine ⟨4 * D / p, by positivity, ?_⟩
  intro M hM w n hw hstep
  let g : ℝ → ℝ := fun t => (M + |t|) ^ q
  have hM₀ : 0 < M := by linarith
  have hg : Continuous g :=
    (continuous_const.add continuous_abs).rpow_const (fun t => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hM₀ (abs_nonneg t))))
  have hg₀ (t : ℝ) : 0 ≤ g t := Real.rpow_nonneg (by positivity) _
  have hmono (j : ℕ) (hj : j ≤ n) : (w 0).re ≤ (w j).re := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hlt : j < n := Nat.lt_of_succ_le hj
      linarith [ih hlt.le, (hstep j hlt).1]
  have hend := hmono n le_rfl
  let L := max |(w 0).re| |(w n).re|
  have hL : 0 ≤ L := (abs_nonneg _).trans (le_max_left _ _)
  have hleft : -L ≤ (w 0).re := by
    linarith [le_max_left |(w 0).re| |(w n).re|, neg_le_abs (w 0).re]
  have hright : (w n).re ≤ L := (le_abs_self _).trans (le_max_right _ _)
  have hpos : (∫ t in (0 : ℝ)..L, g t) ≤ M ^ (-p) / p := by
    have he : (∫ t in (0 : ℝ)..L, g t) = ∫ t in M..L + M, t ^ q := by
      have hshift := integral_comp_add_right (fun t : ℝ => t ^ q) (a := 0) (b := L) M
      rw [zero_add] at hshift
      rw [← hshift]
      apply integral_congr
      intro t ht
      rw [uIcc_of_le hL] at ht
      simp [g, abs_of_nonneg ht.1, add_comm]
    rw [he, integral_rpow (Or.inr ⟨by dsimp [q]; linarith, ?_⟩)]
    · rw [show q + 1 = -p by dsimp [q]; ring]
      rw [div_neg, ← neg_div, neg_sub]
      exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (by positivity) _)) hp.le
    · rw [uIcc_of_le (by linarith)]
      intro hz
      exact hM₀.not_ge hz.1
  have hneg : (∫ t in -L..(0 : ℝ), g t) = ∫ t in (0 : ℝ)..L, g t := by
    simpa [g] using (integral_comp_neg g (a := -L) (b := 0))
  have hbig : (∫ t in (w 0).re..(w n).re, g t) ≤ 2 * (M ^ (-p) / p) := by
    have hi := integral_mono_interval (μ := volume) hleft hend hright
      (Filter.Eventually.of_forall hg₀) (hg.intervalIntegrable (-L) L)
    have hadd := integral_add_adjacent_intervals (μ := volume) (hg.intervalIntegrable (-L) 0)
      (hg.intervalIntegrable 0 L)
    linarith
  have hpoint (j : ℕ) (hj : j ∈ Finset.range n) :
      ‖w j‖ ^ q ≤ (2 * D) * ∫ t in (w j).re..(w (j + 1)).re, g t := by
    have hjn := Finset.mem_range.mp hj
    obtain ⟨hre, hdist⟩ := hstep j hjn
    have hdre := Complex.re_le_norm (w (j + 1) - w j)
    rw [Complex.sub_re] at hdre
    have hnorm : 0 < ‖w j‖ := hM₀.trans (hw j hjn)
    let v : ℝ := (3 * ‖w j‖) ^ q
    have hv : 0 ≤ v := by dsimp [v]; positivity
    have hcomp (t : ℝ) (ht : t ∈ Icc (w j).re (w (j + 1)).re) : v ≤ g t := by
      have hdis : |t - (w j).re| ≤ 2 := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
        linarith [ht.2]
      have hs := abs_add_le (t - (w j).re) (w j).re
      rw [sub_add_cancel] at hs
      have hb : M + |t| ≤ 3 * ‖w j‖ := by
        linarith [hw j hjn, Complex.abs_re_le_norm (w j)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hb hq.le
    have hi := integral_mono_on (μ := volume) (by linarith : (w j).re ≤ (w (j + 1)).re)
      (continuous_const.intervalIntegrable _ _) (hg.intervalIntegrable _ _) hcomp
    rw [intervalIntegral.integral_const, smul_eq_mul] at hi
    have hvhalf : v / 2 ≤ ((w (j + 1)).re - (w j).re) * v := by nlinarith
    have hh := mul_le_mul_of_nonneg_left (hvhalf.trans hi) (show 0 ≤ 2 * D by positivity)
    have he : 2 * D * (v / 2) = ‖w j‖ ^ q := by
      dsimp [D, v]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (norm_nonneg _),
        show (-q : ℝ) = -(q : ℝ) from rfl, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
      have hne : (3 : ℝ) ^ q ≠ 0 := by positivity
      field_simp
    rwa [he] at hh
  calc
    _ ≤ ∑ j ∈ Finset.range n, (2 * D) * ∫ t in (w j).re..(w (j + 1)).re, g t :=
      Finset.sum_le_sum hpoint
    _ = (2 * D) * ∫ t in (w 0).re..(w n).re, g t := by
      rw [← Finset.mul_sum, sum_integral_adjacent_intervals
        (fun j _ => hg.intervalIntegrable ((w j).re) ((w (j + 1)).re))]
    _ ≤ (2 * D) * (2 * (M ^ (-p) / p)) :=
      mul_le_mul_of_nonneg_left hbig (by positivity)
    _ = _ := by ring


private theorem composite_charts {w : ℕ → ℂ} {F : ℕ → ℂ → ℂ} {e : ℕ → ℝ} {n : ℕ}
    (he : ∀ j, 0 ≤ e j) (hsum : (∑ j ∈ Finset.range n, e j) ≤ 1 / 4)
    (hF : ∀ j < n, AnalyticOnNhd ℂ (F j) (ball (w j) 2) ∧ F j (w j) = w (j + 1) ∧
      ∀ v ∈ ball (w j) 2, ‖deriv (F j) v - 1‖ ≤ e j) :
    ∃ W : ℕ → ℂ → ℂ, W 0 = id ∧ (∀ j, W (j + 1) = F j ∘ W j) ∧
      ∀ j ≤ n, W j (w 0) = w j ∧ AnalyticOnNhd ℂ (W j) (ball (w 0) 1) ∧
        MapsTo (W j) (ball (w 0) 1) (ball (w j) 2) ∧
        ∀ v ∈ ball (w 0) 1, ‖deriv (W j) v - 1‖ ≤ 2 * ∑ i ∈ Finset.range j, e i := by
  let W : ℕ → ℂ → ℂ := fun j => Nat.rec id (fun j H => F j ∘ H) j
  refine ⟨W, rfl, fun _ => rfl, ?_⟩
  have hpartial (j : ℕ) (hj : j ≤ n) : (∑ i ∈ Finset.range j, e i) ≤ 1 / 4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hj)
      (fun i _ _ => he i)).trans hsum
  intro j hj
  induction j with
  | zero =>
    refine ⟨rfl, fun _ _ => analyticAt_id, fun v hv => ?_, ?_⟩
    · exact ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hv
    · intro v _
      change ‖deriv id v - 1‖ ≤ 2 * ∑ i ∈ Finset.range 0, e i
      simp [(hasDerivAt_id v).deriv]
  | succ j ih =>
    have hj' : j < n := Nat.lt_of_succ_le hj
    obtain ⟨hw, hAn, hmap, hbound⟩ := ih hj'.le
    obtain ⟨hAF, hcenter, hDF⟩ := hF j hj'
    have hw' : W (j + 1) (w 0) = w (j + 1) := by
      change F j (W j (w 0)) = _
      rw [hw, hcenter]
    have hAn' : AnalyticOnNhd ℂ (W (j + 1)) (ball (w 0) 1) :=
      fun v hv => (hAF _ (hmap hv)).comp (hAn v hv)
    have hb (v : ℂ) (hv : v ∈ ball (w 0) 1) :
        ‖deriv (W (j + 1)) v - 1‖ ≤ 2 * ∑ i ∈ Finset.range (j + 1), e i := by
      have hprev : ‖deriv (W j) v‖ ≤ 2 := by
        have ht := norm_add_le (deriv (W j) v - 1) (1 : ℂ)
        rw [sub_add_cancel, norm_one] at ht
        linarith [hbound v hv, hpartial j hj'.le]
      have hchain := ((hAF _ (hmap hv)).differentiableAt.hasDerivAt.comp v
        (hAn v hv).differentiableAt.hasDerivAt).deriv
      change deriv (W (j + 1)) v = _ at hchain
      rw [hchain, show deriv (F j) (W j v) * deriv (W j) v - 1 =
          (deriv (F j) (W j v) - 1) * deriv (W j) v + (deriv (W j) v - 1) by ring,
        Finset.sum_range_succ]
      calc
        _ ≤ ‖(deriv (F j) (W j v) - 1) * deriv (W j) v‖ + ‖deriv (W j) v - 1‖ :=
          norm_add_le _ _
        _ ≤ e j * 2 + 2 * ∑ i ∈ Finset.range j, e i := by
          rw [norm_mul]
          exact add_le_add (mul_le_mul (hDF _ (hmap hv)) hprev (norm_nonneg _) (he j))
            (hbound v hv)
        _ = _ := by ring
    refine ⟨hw', hAn', ?_, hb⟩
    intro v hv
    have hclose := norm_sub_sub_le hAn'
      (fun u hu => (hb u hu).trans (by linarith [hpartial (j + 1) hj] :
        2 * ∑ i ∈ Finset.range (j + 1), e i ≤ 1 / 2)) (mem_ball_self zero_lt_one) hv
    rw [hw'] at hclose
    have ht := norm_add_le (W (j + 1) v - w (j + 1) - (v - w 0)) (v - w 0)
    rw [sub_add_cancel] at ht
    rw [mem_ball, dist_eq_norm] at hv ⊢
    linarith

private theorem coordinate_analytic {m : ℕ} {c z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (coordinate m c) z := by
  rw [show coordinate m c = (fun v => scale m c / v ^ m) from funext (coordinate_eq m c)]
  exact analyticAt_const.div (analyticAt_id.pow m) (pow_ne_zero _ hz)

private theorem chart_compatibility {m : ℕ} {c w : ℂ} {T W Z₁ Z₂ V : ℂ → ℂ}
    (hm : 0 < m) (hc : c ≠ 0)
    (hW : AnalyticOnNhd ℂ W (ball w 1)) (hV : AnalyticOnNhd ℂ V (ball w 1))
    {s t : ℂ} (hZ₁ : DiskBranch m c s Z₁) (hZ₂ : DiskBranch m c t Z₂)
    (hmap₁ : MapsTo W (ball w 1) (ball s 2)) (hmap₂ : MapsTo V (ball w 1) (ball t 2))
    (hT : ∀ u ∈ ball w 1, AnalyticAt ℂ T (Z₁ (W u)))
    (he : ∀ u ∈ ball w 1, V u = step T m c Z₁ (W u))
    (h₀ : Z₂ (V w) = T (Z₁ (W w))) (hz : T (Z₁ (W w)) ≠ 0) :
    ∀ u ∈ ball w 1, Z₂ (V u) = T (Z₁ (W u)) := by
  let G := Z₂ ∘ V
  let H := T ∘ Z₁ ∘ W
  have hG : AnalyticOnNhd ℂ G (ball w 1) := fun u hu => (hZ₂.1 _ (hmap₂ hu)).comp (hV u hu)
  have hH : AnalyticOnNhd ℂ H (ball w 1) := by
    intro u hu
    have hZW : AnalyticAt ℂ (Z₁ ∘ W) u := (hZ₁.1 _ (hmap₁ hu)).comp (hW u hu)
    exact (hT u hu).comp (f := Z₁ ∘ W) hZW
  have hw : w ∈ ball w 1 := mem_ball_self zero_lt_one
  have hinv := (coordinate_analytic (m := m) (c := c) hz).hasStrictDerivAt.eventually_left_inverse
    (coordinate_deriv_ne_zero hm hc hz)
  have hloc : G =ᶠ[𝓝 w] H := by
    have hc₀ : G w = H w := h₀
    have hGt : Tendsto G (𝓝 w) (𝓝 (H w)) := by
      rw [← hc₀]
      exact (hG w hw).continuousAt
    filter_upwards [isOpen_ball.mem_nhds hw, hGt.eventually hinv,
      (hH w hw).continuousAt.eventually hinv] with u hu huG huH
    have hcoord : coordinate m c (G u) = coordinate m c (H u) :=
      (hZ₂.2 _ (hmap₂ hu)).trans (he u hu)
    rw [hcoord, huH] at huG
    exact huG.symm
  exact hG.eqOn_of_preconnected_of_eventuallyEq hH (convex_ball _ _).isPreconnected hw hloc


private theorem norm_branch_deriv {m : ℕ} {c w v : ℂ} {Z : ℂ → ℂ}
    (hm : 0 < m) (hc : c ≠ 0) (hZ : DiskBranch m c w Z)
    (hv : v ∈ ball w 2) (hv₀ : v ≠ 0) :
    ‖deriv Z v‖ = (‖scale m c‖ ^ (1 / (m : ℝ)) / (m : ℝ)) *
        ‖v‖ ^ (-1 - 1 / (m : ℝ)) := by
  have hpt := norm_point_eq hm hc (branch_nonzero hm hv₀ (hZ.2 v hv))
  rw [hZ.2 v hv] at hpt
  rw [(branch_hasDerivAt hm hZ hv hv₀).deriv, norm_div, norm_neg, norm_mul,
    Complex.norm_natCast, hpt, show -1 - 1 / (m : ℝ) = -(1 / (m : ℝ)) + (-1) by ring,
    Real.rpow_add (norm_pos_iff.mpr hv₀), Real.rpow_neg_one]
  ring

private theorem norm_branch_deriv_at_center {m : ℕ} {c w : ℂ} {Z : ℂ → ℂ}
    (hm : 0 < m) (hZ : DiskBranch m c w Z) (hw : w ≠ 0) :
    ‖deriv Z w‖ = ‖Z w‖ ^ (m + 1) / ((m : ℝ) * ‖scale m c‖) := by
  have hb : w ∈ ball w 2 := mem_ball_self (by norm_num)
  have hk := norm_coordinate_mul (l := m) (a := c) (branch_nonzero hm hw (hZ.2 w hb))
  rw [hZ.2 w hb] at hk
  rw [(branch_hasDerivAt hm hZ hb hw).deriv, norm_div, norm_neg, norm_mul,
    Complex.norm_natCast, ← hk, pow_succ]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hv : ‖Z w‖ ≠ 0 := norm_ne_zero_iff.mpr (branch_nonzero hm hw (hZ.2 w hb))
  field_simp [hmR, norm_ne_zero_iff.mpr hw, hv]

private theorem half_le_norm {w v : ℂ} (hw : 4 ≤ ‖w‖) (hv : v ∈ ball w 2) :
    ‖w‖ / 2 ≤ ‖v‖ := by linarith [norm_near_center hv]

private theorem norm_le_twice {w v : ℂ} (hw : 2 ≤ ‖w‖) (hv : v ∈ ball w 2) :
    ‖v‖ ≤ 2 * ‖w‖ := by
  have hh := mem_ball.mp hv
  rw [dist_eq_norm] at hh
  linarith [norm_sub_norm_le v w]

private theorem rpow_half (x q : ℝ) (hx : 0 ≤ x) :
    (x / 2) ^ q = (2 : ℝ) ^ (-q) * x ^ q := by
  rw [Real.div_rpow hx (by norm_num), Real.rpow_neg (by norm_num), div_eq_mul_inv, mul_comm]

private theorem rpow_close_center {w v : ℂ} {q : ℝ} (hq : q ≤ 0)
    (hw : 4 ≤ ‖w‖) (hv : v ∈ ball w 2) :
    (2 : ℝ) ^ q * ‖w‖ ^ q ≤ ‖v‖ ^ q ∧
    ‖v‖ ^ q ≤ (2 : ℝ) ^ (-q) * ‖w‖ ^ q := by
  have hhalf := half_le_norm hw hv
  have hpos : 0 < ‖w‖ / 2 := by linarith
  refine ⟨?_, ?_⟩
  · rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)]
    exact Real.rpow_le_rpow_of_nonpos (hpos.trans_le hhalf)
      (norm_le_twice (by linarith) hv) hq
  · rw [← rpow_half _ _ (norm_nonneg _)]
    exact Real.rpow_le_rpow_of_nonpos hpos hhalf hq

private theorem branch_derivative_comparison {m : ℕ} {c : ℂ}
    (hm : 0 < m) (hc : c ≠ 0) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ {w : ℂ} {Z : ℂ → ℂ},
      4 ≤ ‖w‖ → DiskBranch m c w Z → ∀ v ∈ ball w 2,
      A * ‖Z w‖ ^ (m + 1) ≤ ‖deriv Z v‖ ∧
        ‖deriv Z v‖ ≤ B * ‖Z w‖ ^ (m + 1) := by
  let q := -1 - 1 / (m : ℝ)
  let k := (m : ℝ) * ‖scale m c‖
  have hk : 0 < k := mul_pos (by exact_mod_cast hm) (norm_pos_iff.mpr (scale_ne_zero hm hc))
  have hq : q ≤ 0 := by
    have hpos : 0 < 1 / (m : ℝ) := by positivity
    dsimp [q]
    linarith
  let D := ‖scale m c‖ ^ (1 / (m : ℝ)) / (m : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨2 ^ q / k, 2 ^ (-q) / k, by positivity, by positivity, ?_⟩
  intro w Z hw hZ v hv
  have hw₀ : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hv₀ : v ≠ 0 := norm_pos_iff.mp (by linarith [half_le_norm hw hv])
  have hcenter : D * ‖w‖ ^ q = ‖Z w‖ ^ (m + 1) / k :=
    (norm_branch_deriv hm hc hZ (mem_ball_self (by norm_num)) hw₀).symm.trans
      (norm_branch_deriv_at_center hm hZ hw₀)
  rw [norm_branch_deriv hm hc hZ hv hv₀]
  obtain ⟨hlo, hhi⟩ := rpow_close_center hq hw hv
  constructor
  · calc
      _ = D * (2 ^ q * ‖w‖ ^ q) := by
        rw [← mul_left_comm, hcenter]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo hD
  · calc
      _ ≤ D * (2 ^ (-q) * ‖w‖ ^ q) := mul_le_mul_of_nonneg_left hhi hD
      _ = _ := by rw [← mul_left_comm, hcenter]; ring


private theorem exit_image {m n : ℕ} {c a : ℂ} {M k : ℝ} {w : ℕ → ℂ}
    {T : ℂ → ℂ} {Z W : ℕ → ℂ → ℂ}
    (hm : 0 < m) (hc : c ≠ 0) (hM : 4 < M)
    (hlo : M - 2 ≤ ‖w n‖) (hhi : ‖w n‖ ≤ M)
    (hZ : DiskBranch m c (w n) (Z n)) (hw : W n (w 0) = w n)
    (hW : AnalyticOnNhd ℂ (W n) (ball (w 0) 1)) (hinj : InjOn (W n) (ball (w 0) 1))
    (hmap : MapsTo (W n) (ball (w 0) 1) (ball (w n) 2))
    (hd : ‖deriv (W n) (w 0) - 1‖ ≤ 1 / 2)
    (heq : ∀ v ∈ ball (w 0) 1, (T^[n]) (Z 0 v) = Z n (W n v))
    (hk : k = ‖scale m c‖ ^ (1 / (m : ℝ)) / (m : ℝ)) :
    let q := -1 - 1 / (m : ℝ)
    let b := k * M ^ q / 2
    let B := 2 * k * (M - 2) ^ q
    let P : ℂ → ℂ := fun u => a + (T^[n]) (Z 0 (w 0 + u))
    UnivalentOn (ball 0 1) P ∧ b ≤ ‖deriv P 0‖ ∧ ‖deriv P 0‖ ≤ B ∧
      ball (P 0) (b / 8) ⊆ P '' ball 0 (1 / 2) := by
  dsimp only
  let q := -1 - 1 / (m : ℝ)
  have hq : q ≤ 0 := by
    have hpos : 0 < 1 / (m : ℝ) := by positivity
    dsimp [q]
    linarith
  let P : ℂ → ℂ := fun u => a + (T^[n]) (Z 0 (w 0 + u))
  let G : ℂ → ℂ := fun u => a + Z n (W n (w 0 + u))
  have hshift {u : ℂ} (hu : u ∈ ball 0 1) : w 0 + u ∈ ball (w 0) 1 := by
    simpa [mem_ball, dist_eq_norm, add_sub_cancel_left] using hu
  have heqG : EqOn P G (ball 0 1) := fun u hu => congrArg (a + ·) (heq _ (hshift hu))
  have hAG : AnalyticOnNhd ℂ G (ball 0 1) := by
    intro u hu
    have ha : AnalyticAt ℂ (fun v : ℂ => w 0 + v) u := analyticAt_const.add analyticAt_id
    have hb : AnalyticAt ℂ (fun v => W n (w 0 + v)) u := (hW _ (hshift hu)).comp ha
    exact analyticAt_const.add ((hZ.1 _ (hmap (hshift hu))).comp (f := fun v => W n (w 0 + v)) hb)
  have hAP : AnalyticOnNhd ℂ P (ball 0 1) := by
    intro u hu
    have he : P =ᶠ[𝓝 u] G := Filter.Eventually.mono (isOpen_ball.mem_nhds hu) heqG
    exact (analyticAt_congr he).mpr (hAG u hu)
  have hUP : UnivalentOn (ball 0 1) P := by
    refine ⟨⟨isOpen_ball, fun u hu => (hAP u hu).differentiableAt⟩, ?_⟩
    intro u hu v hv huv
    rw [heqG hu, heqG hv] at huv
    have h := congrArg (coordinate m c) (add_left_cancel huv : Z n _ = Z n _)
    rw [hZ.2 _ (hmap (hshift hu)), hZ.2 _ (hmap (hshift hv))] at h
    exact add_left_cancel (hinj (hshift hu) (hshift hv) h)
  have hPnorm : ‖deriv P 0‖ = ‖deriv (Z n) (w n)‖ * ‖deriv (W n) (w 0)‖ := by
    have h₀ : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
    have hh : P =ᶠ[𝓝 0] G := Filter.Eventually.mono (isOpen_ball.mem_nhds h₀) heqG
    have htrans : HasDerivAt (fun u : ℂ => w 0 + u) 1 0 := (hasDerivAt_id 0).const_add _
    have hdW := (hW _ (mem_ball_self zero_lt_one)).differentiableAt.hasDerivAt
    have hdZ := (hZ.1 _ (mem_ball_self (by norm_num))).differentiableAt.hasDerivAt
    have hdW' : HasDerivAt (fun u => W n (w 0 + u)) (deriv (W n) (w 0)) 0 := by
      have ht := hdW.comp_of_eq 0 htrans (add_zero (w 0)).symm
      rw [mul_one] at ht
      exact ht
    have hdG : HasDerivAt G (deriv (Z n) (w n) * deriv (W n) (w 0)) 0 :=
      (hdZ.comp_of_eq 0 hdW' (by simpa using hw.symm)).const_add _
    rw [hh.deriv_eq, hdG.deriv, norm_mul]
  have hkn : 0 ≤ k := by rw [hk]; positivity
  have hwn : 0 < ‖w n‖ := by linarith
  have hZn := norm_branch_deriv hm hc hZ (mem_ball_self (by norm_num))
    (norm_pos_iff.mp hwn)
  rw [← hk] at hZn
  have hder_lower : (1 / 2 : ℝ) ≤ ‖deriv (W n) (w 0)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (deriv (W n) (w 0))
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hder_upper : ‖deriv (W n) (w 0)‖ ≤ 2 := by
    have h := norm_add_le (deriv (W n) (w 0) - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at h
    linarith
  have hl' : k * M ^ q / 2 ≤ ‖deriv P 0‖ := by
    rw [hPnorm, hZn, div_eq_mul_one_div]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hwn hhi hq) hkn)
      hder_lower (by positivity) (by positivity)
  have hu' : ‖deriv P 0‖ ≤ 2 * k * (M - 2) ^ q := by
    rw [hPnorm, hZn, show 2 * k * (M - 2) ^ q = (k * (M - 2) ^ q) * 2 by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by linarith) hlo hq) hkn) hder_upper (norm_nonneg _) (mul_nonneg hkn (Real.rpow_nonneg (by linarith) _))
  refine ⟨hUP, hl', hu', ?_⟩
  have hhalf : UnivalentOn (ball 0 (1 / 2)) P :=
    ⟨⟨isOpen_ball, fun u hu =>
      hUP.1.2 u (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hu)⟩,
      hUP.2.mono (ball_subset_ball (by norm_num))⟩
  apply subset_trans (ball_subset_ball ?_) (quarter P 0 (1 / 2) (by norm_num) hhalf)
  linarith

set_option maxHeartbeats 800000 in
theorem first_exit : first_exit_type := by
  classical
  intro d f hd a l hl hfix _ _ T m c hm hc hT hagree
  let p : ℝ := 1 / (m : ℝ)
  let q : ℝ := -1 - p
  have hp : 0 < p := by dsimp [p]; positivity
  have hq : q ≤ 0 := by dsimp [q]; linarith
  obtain ⟨R₁, hR₁, hfirst⟩ := first_exit_index hd hl hm hc hT hagree
  obtain ⟨R₂, C₂, hR₂, hC₂, hstep⟩ := disk_step_analytic hm hc hT
  obtain ⟨R₃, hR₃, hinc⟩ := large_coordinate_increment hm hc hT
  obtain ⟨K, hK, hsum⟩ := orbit_sum_bound hp
  obtain ⟨A, B, hA, hB, hcompare⟩ := branch_derivative_comparison hm hc
  obtain ⟨η, hη, hloc⟩ := Metric.eventually_nhds_iff_ball.mp
    (hagree.and hT.1.eventually_analyticAt)
  obtain ⟨R₄, hR₄, hsmall⟩ := norm_large_imp_small hm hc hη
  let D := C₂ * (2 : ℝ) ^ (-q)
  have hD : 0 < D := by dsimp [D]; positivity
  have hlimit : Tendsto (fun M : ℝ => (D * K) * M ^ (-p)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := D * K)).mul (tendsto_rpow_neg_atTop hp)
  obtain ⟨R₅, hR₅⟩ := eventually_atTop.mp
    (hlimit.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)))
  let M₀ := max (max (max R₁ R₂) (max R₃ (R₄ + 2))) (max 7 R₅)
  have hM₀ : 7 ≤ M₀ := (le_max_left _ _).trans (le_max_right _ _)
  let C := max (max K (2 * D * K)) (max (1 / A) B)
  have hCK : K ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCD : 2 * D * K ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCA : 1 / A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCB : B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 0 < C := hK.trans_le hCK
  refine ⟨M₀, C, by linarith, hC, ?_⟩
  intro M hM
  have hM₇ := hM₀.trans hM
  have hM₀' : 0 < M := by linarith
  have hM₁ : R₁ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hM))
  have hM₂ : R₂ ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hM))
  have hM₃ : R₃ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hM))
  have hM₄ : R₄ + 2 ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hM))
  have hM₅ : R₅ ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  let k := ‖scale m c‖ ^ p / (m : ℝ)
  have hk : 0 < k := by
    dsimp [k]
    exact div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (scale_ne_zero hm hc)) _) (by exact_mod_cast hm)
  let b := k * M ^ q / 2
  let L := 2 * k * (M - 2) ^ q
  have hb : 0 < b := by dsimp [b]; positivity
  have hL : 0 < L := by dsimp [L]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by linarith) _)
  have hscale : 0 < ‖scale m c‖ / M := div_pos (norm_pos_iff.mpr (scale_ne_zero hm hc)) hM₀'
  have hpow : ContinuousAt (fun z : ℂ => ‖z‖ ^ m) 0 := continuous_norm.continuousAt.pow m
  obtain ⟨δ, hδ, hδpow⟩ := Metric.eventually_nhds_iff_ball.mp
    (hpow.eventually (gt_mem_nhds (by simpa [hm.ne'] using hscale)))
  refine ⟨δ, b, L, b / 8, hδ, hb, hL, by positivity, ?_⟩
  intro y hy hj hper
  let z := y - a
  have haz : a + z = y := by dsimp [z]; ring
  have hz : z ≠ 0 := by
    intro hzero
    have hya : y = a := sub_eq_zero.mp hzero
    apply hper
    rw [hya]
    change ∃ t, 0 < t ∧ ratIterate f t (sphereFinite a) = sphereFinite a ∧ _
    let h : ∃ t, 0 < t ∧ ratIterate f t (sphereFinite a) = sphereFinite a := ⟨l, hl, hfix⟩
    exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2,
      fun j hj₀ hj he => Nat.find_min h hj ⟨hj₀, he⟩⟩
  have hwlarge : M < ‖coordinate m c z‖ := by
    have hh := hδpow z (mem_ball_zero_iff.mpr hy)
    have he := norm_coordinate_mul (l := m) (a := c) hz
    have hzn : 0 < ‖z‖ ^ m := pow_pos (norm_pos_iff.mpr hz) _
    exact (lt_of_mul_lt_mul_right
      (calc
        M * ‖z‖ ^ m < ‖scale m c‖ := (lt_div_iff₀' hM₀').mp hh
        _ = ‖coordinate m c z‖ * ‖z‖ ^ m := he.symm) hzn.le)
  let w : ℕ → ℂ := fun j => coordinate m c ((T^[j]) z)
  obtain ⟨n, hn, hbefore, hlastlo, hlasthi⟩ := hfirst M hM₁ z (haz ▸ hj) hwlarge
  have hcenter (j : ℕ) (hj : j ≤ n) : M - 2 ≤ ‖w j‖ := by
    rcases hj.eq_or_lt with rfl | hj'
    · exact hlastlo
    · linarith [hbefore j hj']
  have h4 (j : ℕ) (hj : j ≤ n) : 4 ≤ ‖w j‖ := by linarith [hcenter j hj]
  have hex (j : ℕ) : j ≤ n → ∃ Z, DiskBranch m c (w j) Z ∧ Z (w j) = (T^[j]) z :=
    fun hj => branch_exists hm hc (by linarith [h4 j hj]) rfl
  let Z (j : ℕ) : ℂ → ℂ := if hj : j ≤ n then Classical.choose (hex j hj) else id
  have hZ (j : ℕ) (hj : j ≤ n) : DiskBranch m c (w j) (Z j) ∧ Z j (w j) = (T^[j]) z := by
    dsimp only [Z]
    rw [dite_eq_left hj]
    exact Classical.choose_spec (hex j hj)
  let F (j : ℕ) := step T m c (Z j)
  let e (j : ℕ) := D * ‖w j‖ ^ q
  have hRe (j : ℕ) (hj : j < n) :
      (w j).re + 1 / 2 ≤ (w (j + 1)).re ∧ ‖w (j + 1) - w j‖ ≤ 2 := by
    simpa only [w, iterate_succ_apply'] using hinc ((T^[j]) z) (hM₃.trans (hbefore j hj).le)
  have hS := hsum M (by linarith) w n hbefore hRe
  have hbudget : (∑ j ∈ Finset.range n, e j) ≤ (D * K) * M ^ (-p) := by
    rw [show (∑ j ∈ Finset.range n, e j) = D * ∑ j ∈ Finset.range n, ‖w j‖ ^ q
      from (Finset.mul_sum ..).symm, mul_assoc D K]
    exact mul_le_mul_of_nonneg_left hS hD.le
  have hF (j : ℕ) (hj : j < n) :
      AnalyticOnNhd ℂ (F j) (ball (w j) 2) ∧ F j (w j) = w (j + 1) ∧
        ∀ v ∈ ball (w j) 2, ‖deriv (F j) v - 1‖ ≤ e j := by
    obtain ⟨hAn, hbd⟩ := hstep (w j) (hM₂.trans (hbefore j hj).le) (Z j) (hZ j hj.le).1
    refine ⟨hAn, ?_, ?_⟩
    · change coordinate m c (T (Z j (w j))) = _
      rw [(hZ j hj.le).2]
      exact (congrArg (coordinate m c) (iterate_succ_apply' T j z)).symm
    · intro v hv
      exact (hbd v hv).2.2.1.trans (by
        dsimp [e, D]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (rpow_close_center hq (h4 j hj.le) hv).2 hC₂.le)
  obtain ⟨W, hW₀, hWrec, hW⟩ := composite_charts (fun j => by dsimp [e]; positivity)
    (hbudget.trans (hR₅ M hM₅).le) hF
  have hDhalf (j : ℕ) (hj : j ≤ n) (v : ℂ) (hv : v ∈ ball (w 0) 1) :
      ‖deriv (W j) v - 1‖ ≤ 1 / 2 := by
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hj)
      (f := e) (fun i _ _ => by dsimp [e]; positivity)
    linarith [(hW j hj).2.2.2 v hv, hbudget, hR₅ M hM₅]
  have hDquant (j : ℕ) (hj : j ≤ n) (v : ℂ) (hv : v ∈ ball (w 0) 1) :
      ‖deriv (W j) v - 1‖ ≤ C * M ^ (-p) := by
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hj)
      (f := e) (fun i _ _ => by dsimp [e]; positivity)
    apply ((hW j hj).2.2.2 v hv).trans
    calc
      _ ≤ 2 * ((D * K) * M ^ (-p)) := by linarith
      _ = (2 * D * K) * M ^ (-p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCD (by positivity)
  have hWU (j : ℕ) (hj : j ≤ n) : UnivalentOn (ball (w 0) 1) (W j) :=
    univalent_of_deriv_close (hW j hj).2.1 (hDhalf j hj) (by norm_num)
  have hnear (j : ℕ) (hj : j < n) (v : ℂ) (hv : v ∈ ball (w 0) 1) :
      Z j (W j v) ∈ ball 0 η := by
    apply mem_ball_zero_iff.mpr (hsmall _ ?_).2
    have hv₂ := (hW j hj.le).2.2.1 hv
    rw [(hZ j hj.le).1.2 _ hv₂]
    linarith [norm_near_center hv₂, hbefore j hj]
  have hcompat (j : ℕ) (hj : j < n) (v : ℂ) (hv : v ∈ ball (w 0) 1) :
      Z (j + 1) (W (j + 1) v) = T (Z j (W j v)) := by
    have hjs := Nat.succ_le_of_lt hj
    have h₀ : Z (j + 1) (W (j + 1) (w 0)) = T (Z j (W j (w 0))) := by
      rw [(hW _ hjs).1, (hW _ hj.le).1, (hZ _ hjs).2, (hZ _ hj.le).2, iterate_succ_apply']
    have hne : T (Z j (W j (w 0))) ≠ 0 := by
      have he := (hstep (w j) (hM₂.trans (hbefore j hj).le) (Z j) (hZ j hj.le).1).2
      exact (he _ ((hW j hj.le).2.2.1 (mem_ball_self zero_lt_one))).1
    exact chart_compatibility hm hc (hW j hj.le).2.1 (hW _ hjs).2.1
      (hZ j hj.le).1 (hZ _ hjs).1 (hW j hj.le).2.2.1 (hW _ hjs).2.2.1
      (fun u hu => (hloc _ (hnear j hj u hu)).2) (fun u _ => congrFun (hWrec j) u)
      h₀ hne v hv
  have horbit (j : ℕ) (hj : j ≤ n) (v : ℂ) (hv : v ∈ ball (w 0) 1) :
      (T^[j]) (Z 0 v) = Z j (W j v) := by
    induction j with
    | zero => simp [hW₀]
    | succ j ih =>
      have hj' := Nat.lt_of_succ_le hj
      rw [iterate_succ_apply', ih hj'.le, hcompat j hj' v hv]
  refine ⟨n, Z, W, hn, hbefore, hlastlo, hlasthi, hS.trans
    (mul_le_mul_of_nonneg_right hCK (by positivity)), ?_, ?_, ?_, ?_⟩
  · exact fun j hj => ⟨(hZ j hj).1, (hZ j hj).2, (hW j hj).1, hWU j hj,
      (hW j hj).2.2.1, hDquant j hj⟩
  · intro v hv
    obtain ⟨hlo, hhi⟩ := hcompare (h4 0 (Nat.zero_le _)) (hZ 0 (Nat.zero_le _)).1 v
      (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hv)
    have hZzero := (hZ 0 (Nat.zero_le _)).2
    change Z 0 (w 0) = z at hZzero
    rw [hZzero] at hlo hhi
    have hinv : 1 / C ≤ A := by
      apply (div_le_iff₀ hC).mpr
      have := (div_le_iff₀ hA).mp hCA
      linarith
    exact ⟨by simp [hW₀], (by
      rw [div_eq_mul_one_div, mul_comm]
      exact (mul_le_mul_of_nonneg_right hinv (by positivity)).trans hlo),
      hhi.trans (mul_le_mul_of_nonneg_right hCB (by positivity))⟩
  · exact fun j hj v hv => ⟨congrFun (hWrec j) v, hcompat j hj v hv⟩
  · obtain ⟨hU, hlow, hupp, hcover⟩ := exit_image hm hc (by linarith) hlastlo hlasthi
      (hZ n le_rfl).1 (hW n le_rfl).1 (hW n le_rfl).2.1 (hWU n le_rfl).2
      (hW n le_rfl).2.2.1 (hDhalf n le_rfl _ (mem_ball_self zero_lt_one))
      (horbit n le_rfl) (k := k) rfl
    refine ⟨hU, hlow, hupp, hcover, ?_⟩
    intro u hu
    have huv : w 0 + u ∈ ball (w 0) 1 := by
      simpa [mem_ball, dist_eq_norm, add_sub_cancel_left] using hu
    symm
    exact sphere_iterate_eq_of_orbit (fun v hv => (hloc v hv).1) n
      (fun j hj => by rw [horbit j hj.le _ huv]; exact hnear j hj _ huv)

end YeChenII.RtPetalExit
