import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRecordNormal
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MAvoid
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Normal
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NoTrapping
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Poisson
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import Mathlib.Analysis.Complex.AbsMax

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAvoid
noncomputable section

open Function Metric Set Filter D12Complex
open D12Complex.SphericalLimits D12Complex.SphericalCompleteness
open scoped ENNReal Topology

namespace YeChenExp

private theorem record_norm {c : ℂ} {p : ℕ}
    (hp : Specs.YeChenExp.MRegime.StrictRecord c p) :
    (Specs.YeChenExp.Exp.b c p).toReal = ‖Specs.YeChenExp.Exp.a c p‖ := by
  suffices h : Specs.YeChenExp.Exp.b c p =
      ENNReal.ofReal ‖Specs.YeChenExp.Exp.a c p‖ by
    rw [h, ENNReal.toReal_ofReal (norm_nonneg _)]
  apply le_antisymm
  · exact Finset.inf_le (Finset.mem_Icc.mpr ⟨hp.1, le_rfl⟩)
  · apply Finset.le_inf
    intro j hj
    obtain ⟨hj1, hjp⟩ := Finset.mem_Icc.mp hj
    rcases hjp.eq_or_lt with rfl | hjp
    · exact le_rfl
    · exact hp.2.le.trans (Finset.inf_le
        (Finset.mem_Icc.mpr ⟨hj1, by omega⟩))

private theorem iterate_differentiable (c : ℂ) (n : ℕ) :
    Differentiable ℂ ((f c)^[n]) :=
  fun z => (hasDerivAt_iterate c n z).differentiableAt

private theorem disk_domain {r : ℝ} (hr : 0 < r) : IsDomain (ball (0 : ℂ) r) :=
  ⟨⟨0, mem_ball_self hr⟩, isOpen_ball, isPreconnected_ball⟩

/-- Normality and a uniform bound at the center imply uniform continuity there
for the whole family. -/
private theorem normal_control_at_zero (𝓕 : Set (ℂ → ℂ))
    (hh : ∀ F ∈ 𝓕, HolomorphicOn (ball 0 1) F)
    (hn : NormalOn (ball 0 1) 𝓕) {M ε : ℝ} (hε : 0 < ε)
    (hb : ∀ F ∈ 𝓕, ‖F 0‖ ≤ M) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ F ∈ 𝓕, ∀ z ∈ ball (0 : ℂ) r, ‖F z - F 0‖ < ε := by
  by_contra h
  push Not at h
  have hex (n : ℕ) : ∃ F ∈ 𝓕, ∃ z ∈ ball (0 : ℂ) (1 / ((n : ℝ) + 1)),
      ε ≤ ‖F z - F 0‖ := by
    apply h
    · positivity
    · exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  choose F hF z hz hbad using hex
  have hzlim : Tendsto z atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      (mem_ball_zero_iff.mp (hz n)).le) hlim
  have hD : IsDomain (ball (0 : ℂ) 1) := disk_domain one_pos
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨φ, G, hφ, hsph, hG | hG⟩ := normal_subsequence _ _ hD hh hn F hF
  · obtain ⟨_, hhol, hconv⟩ := hG
    let K := closedBall (0 : ℂ) (1 / 2)
    have hKU : K ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num)
    have hc := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hconv K hKU
      (isCompact_closedBall _ _)
    have hclose := Metric.tendstoUniformlyOn_iff.mp hc (ε / 3) (by positivity)
    have hzφ := hzlim.comp hφ.tendsto_atTop
    have hzK : ∀ᶠ n in atTop, z (φ n) ∈ K :=
      hzφ.eventually (closedBall_mem_nhds _ (by norm_num))
    have hlimG : Tendsto (fun n => scalarFinitePart G (z (φ n))) atTop
        (𝓝 (scalarFinitePart G 0)) :=
      (hhol.2 0 h0).continuousAt.tendsto.comp hzφ
    have hsmall := (Metric.tendsto_nhds.mp hlimG) (ε / 3) (by positivity)
    obtain ⟨n, h₁, h₂, h₃⟩ := (hclose.and (hzK.and hsmall)).exists
    have h₄ := h₁ _ h₂
    have h₅ := h₁ 0 (mem_closedBall_self (by norm_num))
    have htri := dist_triangle (F (φ n) (z (φ n))) (scalarFinitePart G (z (φ n)))
      (F (φ n) 0)
    have htri' := dist_triangle (scalarFinitePart G (z (φ n))) (scalarFinitePart G 0)
      (F (φ n) 0)
    dsimp [Function.comp_def] at h₄ h₅
    rw [dist_comm] at h₄
    have hbad' := hbad (φ n)
    rw [← dist_eq_norm] at hbad'
    linarith
  · have hG0 := hG h0
    have hsmall := hsph ({0} : Set ℂ) isCompact_singleton
      (singleton_subset_iff.mpr h0) ((Real.sqrt (1 + M ^ 2))⁻¹) (by positivity)
    obtain ⟨n, hnn⟩ := hsmall.exists
    have hs := hnn 0 (mem_singleton 0)
    change Chordal.chordal (G 0) (sphereFinite (F (φ n) 0)) < _ at hs
    rw [hG0, Chordal.chordal_comm] at hs
    change 1 / Chordal.weight (F (φ n) 0) < _ at hs
    rw [one_div, Chordal.weight] at hs
    have hM := hb _ (hF (φ n))
    have hsq : ‖F (φ n) 0‖ ^ 2 ≤ M ^ 2 := by gcongr
    have hle : (Real.sqrt (1 + M ^ 2))⁻¹ ≤
        (Real.sqrt (1 + ‖F (φ n) 0‖ ^ 2))⁻¹ :=
      inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by linarith))
    exact (not_lt_of_ge hle) hs

/-- Bounds a positive harmonic function on the half-radius disk by nine
times its value at any other point of that disk. -/
private theorem harnack_half_disk {A : ℝ} (hA : 0 < A) {u : ℂ → ℝ}
    (hu : HarmonicOn (ball 0 (2 * A)) u)
    (hpos : ∀ z ∈ ball (0 : ℂ) (2 * A), 0 ≤ u z)
    {x y : ℂ} (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) : u y ≤ 9 * u x := by
  have hR : 0 < 2 * A := by positivity
  have hb (z : ℂ) (hz : ‖z‖ ≤ A) : z ∈ ball (0 : ℂ) (2 * A) :=
    mem_ball_zero_iff.mpr (by linarith)
  have hlow := (harnack_disk u 0 (2*A) hR hu hpos x (hb x hx)).1
  have hupp := (harnack_disk u 0 (2*A) hR hu hpos y (hb y hy)).2
  simp only [sub_zero] at hlow hupp
  have hl : (1 : ℝ) / 3 ≤ (2 * A - ‖x‖) / (2 * A + ‖x‖) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith
  have hh : (2 * A + ‖y‖) / (2 * A - ‖y‖) ≤ 3 := by
    apply (div_le_iff₀ (by linarith)).2
    linarith
  have h0 := hpos 0 (mem_ball_self hR)
  have h₁ := (mul_le_mul_of_nonneg_right hl h0).trans hlow
  have h₂ := hupp.trans (mul_le_mul_of_nonneg_right hh h0)
  linarith

private theorem omit_of_large_record_ratio {c : ℂ} (hc : c ≠ 0)
    (hnh : ¬ Specs.YeChenExp.Exp.Hyperbolic ⟨c, hc⟩)
    {p j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ p)
    {δ : ℝ} (hδ : 0 < δ)
    (havoid : ∀ z : ℂ, δ * ‖a c p‖ ≤ max ‖z‖ ‖(f c)^[p] z‖)
    (hlarge : max 1 (δ * Real.exp (9 * Real.log (1 / δ))) * ‖a c p‖ < ‖a c j‖) :
    ∃ w : ℂ, ‖w‖ = 2 ∧ ∀ z ∈ ball (0 : ℂ) 1,
      (f c)^[j] ((↑(δ * ‖a c p‖) : ℂ) * z) / a c j ≠ w := by
  let s := ‖a c p‖
  let A := ‖a c j‖
  have hp0 : 0 < p := hj.trans hjp
  have hpne : a c p ≠ 0 := iterate_ne_zero hc hp0 _
  have hjne : a c j ≠ 0 := iterate_ne_zero hc hj _
  have hs : 0 < s := norm_pos_iff.mpr hpne
  have hA : 0 < A := norm_pos_iff.mpr hjne
  have hr : 0 < δ * s := mul_pos hδ hs
  have hjlt : j < p := by
    have hle : s ≤ max 1 (δ * Real.exp (9 * Real.log (1 / δ))) * s := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (le_max_left (1 : ℝ) (δ * Real.exp (9 * Real.log (1 / δ)))) hs.le
    by_contra! h
    obtain rfl : j = p := le_antisymm hjp h
    exact (not_lt_of_ge hle) hlarge
  set T := (f c)^[p-j]
  have hT : Differentiable ℂ T := iterate_differentiable c _
  have hTne (z : ℂ) : T z ≠ 0 := iterate_ne_zero hc (by omega) z
  have hsplit (z : ℂ) : T ((f c)^[j] z) = (f c)^[p] z := by
    dsimp [T]
    rw [← iterate_add_apply, Nat.sub_add_cancel hjp]
  by_contra! hcover
  have hboundary (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (2 * A)) : δ * s ≤ ‖T z‖ := by
    have hz' : ‖z‖ = 2 * A := mem_sphere_zero_iff_norm.mp hz
    have hw : ‖z / a c j‖ = 2 := by
      rw [norm_div, hz']
      exact (div_eq_iff hA.ne').mpr rfl
    obtain ⟨v, hv, hvz⟩ := hcover (z / a c j) hw
    have hvz' : (f c)^[j] ((↑(δ * s) : ℂ) * v) = z :=
      (div_left_inj' hjne).mp hvz
    have hsmall : ‖(↑(δ * s) : ℂ) * v‖ < δ * s := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hv) hr
    have hh := havoid ((↑(δ * s) : ℂ) * v)
    rw [← hsplit, hvz', le_max_iff] at hh
    exact hh.resolve_left (not_le_of_gt hsmall)
  have hlower (z : ℂ) (hz : z ∈ ball (0 : ℂ) (2 * A)) : δ * s ≤ ‖T z‖ := by
    have hinv : Differentiable ℂ (fun z => (T z)⁻¹) := hT.inv hTne
    have hh := Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := ball (0 : ℂ) (2 * A)) isBounded_ball hinv.diffContOnCl
      (C := (δ * s)⁻¹) (by
        intro w hw
        rw [frontier_ball (0 : ℂ) (by positivity : 2 * A ≠ 0)] at hw
        rw [norm_inv]
        exact inv_anti₀ hr (hboundary w hw)) (subset_closure hz)
    rw [norm_inv] at hh
    exact le_of_not_gt (fun hlt => (not_lt_of_ge hh)
      (inv_strictAnti₀ (norm_pos_iff.mpr (hTne z)) hlt))
  let u := fun z => Real.log ‖T z / (↑(δ * s) : ℂ)‖
  have hu : HarmonicOn (ball 0 (2 * A)) u := by
    have hne (z : ℂ) : T z / (↑(δ * s) : ℂ) ≠ 0 :=
      div_ne_zero (hTne z) (Complex.ofReal_ne_zero.mpr hr.ne')
    simpa only [u, show {z : ℂ | T z / (↑(δ * s) : ℂ) ≠ 0} = univ from
      eq_univ_of_forall hne, inter_univ] using
      log_norm_harmonic (ball 0 (2 * A)) (fun z => T z / (↑(δ * s) : ℂ))
        ⟨isOpen_ball, fun z _ => (hT z).div_const _⟩
  have hu_formula (z : ℂ) : u z = Real.log (‖T z‖ / (δ * s)) := by
    simp only [u, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hpos (z : ℂ) (hz : z ∈ ball (0 : ℂ) (2 * A)) : 0 ≤ u z := by
    rw [hu_formula]
    exact Real.log_nonneg ((le_div_iff₀ hr).mpr (by simpa using hlower z hz))
  have hcenter : u (a c j) = Real.log (1 / δ) := by
    rw [hu_formula, show T (a c j) = a c p from hsplit 0]
    change Real.log (s / (δ * s)) = _
    congr 1
    field_simp
  apply no_trapping_closedBall (c := ⟨c, hc⟩) hnh (n := p-j) (x := 0) (by omega) hA
  intro z hz
  have hzn : ‖z‖ ≤ A := mem_closedBall_zero_iff.mp hz
  have hupper := harnack_half_disk hA hu hpos (x := a c j) (y := z) le_rfl hzn
  rw [hcenter, hu_formula] at hupper
  have hratio : 0 < ‖T z‖ / (δ * s) := div_pos (norm_pos_iff.mpr (hTne z)) hr
  have hval := Real.exp_le_exp.mpr hupper
  rw [Real.exp_log hratio] at hval
  apply mem_ball_zero_iff.mpr
  change ‖T z‖ < A
  calc
    ‖T z‖ ≤ Real.exp (9 * Real.log (1 / δ)) * (δ * s) := (div_le_iff₀ hr).mp hval
    _ = (δ * Real.exp (9 * Real.log (1 / δ))) * s := by ring
    _ ≤ max 1 (δ * Real.exp (9 * Real.log (1 / δ))) * s :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le
    _ < A := hlarge

theorem record_normal_conditional :
    Specs.YeChenExp.MAvoid.disk_avoidance_type →
      Specs.YeChenExp.MRecordNormal.record_normal_type := by
  intro diskAvoid c μ hreg
  have hc : c ≠ 0 := hreg.1.1
  have hnh : ¬ Specs.YeChenExp.Exp.Hyperbolic ⟨c, hc⟩ :=
    not_hyperbolic_of_all_repelling hreg.1.2.2.1
  obtain ⟨δ₀, hδ₀, hav₀⟩ := diskAvoid c μ hreg
  let δ := min δ₀ (1 / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hav (p j : ℕ) (hp : Specs.YeChenExp.MRegime.StrictRecord c p)
      (hj : 1 ≤ j) (hjp : j ≤ p) (z : ℂ) :
      δ * ‖a c p‖ ≤ max ‖z‖ ‖(f c)^[j] z‖ := by
    have hav' := hav₀ p j hj hjp z
    rw [record_norm hp] at hav'
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans hav'
  let K := max 1 (δ * Real.exp (9 * Real.log (1 / δ)))
  have hK : 0 < K := one_pos.trans_le (le_max_left _ _)
  let I := {i : ℕ × ℕ // Specs.YeChenExp.MRegime.StrictRecord c i.1 ∧
    1 ≤ i.2 ∧ i.2 ≤ i.1}
  let g (i : I) (z : ℂ) :=
    (f c)^[i.val.2] ((↑(δ * ‖a c i.val.1‖) : ℂ) * z) / a c i.val.2
  have ha (i : I) : a c i.val.2 ≠ 0 := iterate_ne_zero hc i.prop.2.1 0
  have hg_ne (i : I) (z : ℂ) : g i z ≠ 0 :=
    div_ne_zero (iterate_ne_zero hc i.prop.2.1 _) (ha i)
  have hg0 (i : I) : g i 0 = 1 := by
    simp only [g, mul_zero]
    exact div_self (ha i)
  have hg (i : I) : Differentiable ℂ (g i) :=
    ((iterate_differentiable c _).comp (differentiable_id.const_mul _)).div_const _
  have hlow (i : I) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      δ * ‖a c i.val.1‖ ≤ ‖(f c)^[i.val.2] ((↑(δ * ‖a c i.val.1‖) : ℂ) * z)‖ := by
    let r := δ * ‖a c i.val.1‖
    have hr : 0 < r := mul_pos hδ (norm_pos_iff.mpr (iterate_ne_zero hc i.prop.1.1 0))
    have hlt : ‖(r : ℂ) * z‖ < r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr
    exact (le_max_iff.mp
      (hav _ _ i.prop.1 i.prop.2.1 i.prop.2.2 ((r : ℂ) * z))).resolve_left hlt.not_ge
  let Small := {i : I // ‖a c i.val.2‖ ≤ K * ‖a c i.val.1‖}
  let Large := {i : I // K * ‖a c i.val.1‖ < ‖a c i.val.2‖}
  let invg (i : Small) (z : ℂ) := (g i.val z)⁻¹
  have hInvHol : ∀ F ∈ range invg, HolomorphicOn (ball 0 1) F := by
    rintro _ ⟨i, rfl⟩
    exact ⟨isOpen_ball, fun z _ => ((hg i.val).inv (hg_ne i.val)) z⟩
  have hInvBound (F : ℂ → ℂ) (hF : F ∈ range invg) (z : ℂ)
      (hz : z ∈ ball (0 : ℂ) 1) : ‖F z‖ ≤ K / δ := by
    obtain ⟨i, rfl⟩ := hF
    let s := ‖a c i.val.val.1‖
    have hs : 0 < s := norm_pos_iff.mpr (iterate_ne_zero hc i.val.prop.1.1 0)
    have hlow' := hlow i.val z hz
    simp only [invg, g, norm_div, inv_div]
    apply (div_le_iff₀ ((mul_pos hδ hs).trans_le hlow')).2
    calc
      ‖a c i.val.val.2‖ ≤ K * s := i.prop
      _ = (K / δ) * (δ * s) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow' (div_nonneg hK.le hδ.le)
  have hD : IsDomain (ball (0 : ℂ) 1) := disk_domain one_pos
  have hInvNormal := normal_of_locally_bounded _ _ hD hInvHol
    (fun _ _ hsub => ⟨K / δ, div_nonneg hK.le hδ.le,
      fun F hF z hz => hInvBound F hF z (hsub hz)⟩)
  obtain ⟨r, hr, hr1, hInvClose⟩ := normal_control_at_zero _ hInvHol hInvNormal
    (M := 1) (ε := 1 / 4) (by norm_num) (by
      rintro _ ⟨i, rfl⟩
      simp [invg, hg0])
  have homit (i : Large) : ∃ w : ℂ, ‖w‖ = 2 ∧ ∀ z ∈ ball (0 : ℂ) 1, g i.val z ≠ w :=
    omit_of_large_record_ratio hc hnh i.val.prop.2.1 i.val.prop.2.2 hδ
      (hav _ _ i.val.prop.1 i.val.prop.1.1 le_rfl) i.prop
  choose w hw hwo using homit
  have hw_ne (i : Large) : w i ≠ 0 := by
    intro heq
    simpa [heq] using hw i
  let q (i : Large) (z : ℂ) := g i.val z / w i
  have hQHol : ∀ F ∈ range q, HolomorphicOn (ball 0 1) F := by
    rintro _ ⟨i, rfl⟩
    exact ⟨isOpen_ball, fun z _ => ((hg i.val).div_const _) z⟩
  have hQNormal := normal_of_omits_two _ _ 0 1 hD zero_ne_one hQHol (by
    rintro _ ⟨i, rfl⟩ z hz
    exact ⟨div_ne_zero (hg_ne i.val z) (hw_ne i), fun heq =>
      hwo i z hz ((div_eq_iff (hw_ne i)).mp heq |>.trans (one_mul _))⟩)
  obtain ⟨t, ht, ht1, hQClose⟩ := normal_control_at_zero _ hQHol hQNormal
    (M := 1) (ε := 1 / 4) (by norm_num) (by
      rintro _ ⟨i, rfl⟩
      norm_num [q, hg0, hw])
  refine ⟨δ, min r t, hδ, hδ1, lt_min hr ht, (min_le_left _ _).trans hr1, ?_⟩
  intro p hp j hj hjp z hz
  rw [record_norm hp]
  let i : I := ⟨(p,j), hp, hj, hjp⟩
  change ‖g i z - 1‖ < 1 / 2
  by_cases hi : ‖a c j‖ ≤ K * ‖a c p‖
  · let ii : Small := ⟨i, hi⟩
    have hclose := hInvClose _ (mem_range_self ii) z (ball_subset_ball (min_le_left _ _) hz)
    change ‖(g i z)⁻¹ - (g i 0)⁻¹‖ < 1 / 4 at hclose
    rw [hg0, inv_one] at hclose
    have htri := norm_sub_norm_le (1 : ℂ) (g i z)⁻¹
    rw [norm_one, norm_sub_rev] at htri
    have hidentity : g i z - 1 = (1 - (g i z)⁻¹) / (g i z)⁻¹ := by
      field_simp [hg_ne i z]
    rw [hidentity, norm_div, norm_sub_rev]
    exact (div_lt_iff₀ (norm_pos_iff.mpr (inv_ne_zero (hg_ne i z)))).2 (by linarith)
  · let ii : Large := ⟨i, lt_of_not_ge hi⟩
    have hclose := hQClose _ (mem_range_self ii) z (ball_subset_ball (min_le_right _ _) hz)
    change ‖g i z / w ii - g i 0 / w ii‖ < 1 / 4 at hclose
    rw [← sub_div, hg0, norm_div, hw] at hclose
    linarith

end YeChenExp

theorem _root_.«YeChenExp».«record_normal» : _root_.«Specs».«YeChenExp».«MRecordNormal».«record_normal_type» :=
  @_root_.«YeChenExp».«record_normal_conditional» (@_root_.«YeChenExp».«disk_avoidance»)
