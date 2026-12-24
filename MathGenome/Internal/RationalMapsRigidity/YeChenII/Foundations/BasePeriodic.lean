import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.BasePeriodic
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Petals
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Basin
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseRepelling
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Function Asymptotics
open scoped Topology BigOperators

namespace YeChenII

open BasePeriodicSpec
open GermSpec (Model chart chosenChart coordinateMap Holomorphic
  derivativeNorm density criticalPoints)
open RadiusSpec (Hyperbolic radius)
open private iterate_holo iterate_cont orbit_step distToCycle_nonneg distToCycle_le
  sphere_dist_cont sphere_dist_self sphere_dist_nonneg cycle_period_at iterate_mul_fixed
  mul_tendsto_atTop from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract
open private forwardOrbit_eq_cycle rat_criticalSet_finite rat_global_nonconstant
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Basin
open private homeChart homeChart_equiv chart_open chart_target_open chart_continuous
  chart_inverse_continuous analytic_germ holomorphic_restrict density_pos
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private nonconstant_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Proper

private theorem tangentExpansion {T : ℂ → ℂ} (hT : AnalyticAt ℂ T 0)
    (h0 : T 0 = 0) (h1 : deriv T 0 = 1) (hne : ¬ T =ᶠ[𝓝 0] id) :
    ∃ l : ℕ, ∃ a : ℂ, 0 < l ∧ a ≠ 0 ∧ PetalSpec.TangentReturn T l a := by
  let F : ℂ → ℂ := fun z => T z - z
  have hF : AnalyticAt ℂ F 0 := hT.sub analyticAt_id
  have hF0 : F 0 = 0 := by simp [F, h0]
  have hF1 : deriv F 0 = 0 := by
    have hh := hT.differentiableAt.hasDerivAt.sub (hasDerivAt_id (0 : ℂ))
    have he := hh.deriv
    change deriv F 0 = deriv T 0 - 1 at he
    simpa [h1] using he
  have htop : analyticOrderAt F 0 ≠ ⊤ := by
    intro h
    exact hne ((analyticOrderAt_eq_top.mp h).mono fun z hz => sub_eq_zero.mp hz)
  have horder : (2 : ℕ) ≤ analyticOrderAt F 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hF).2
    intro i hi
    interval_cases i
    · simpa using hF0
    · simpa using hF1
  have hn := ENat.natCast_toNat htop
  let n := analyticOrderNatAt F 0
  change (n : ℕ∞) = _ at hn
  have hn2 : 2 ≤ n := by exact_mod_cast (hn ▸ horder : (2 : ℕ∞) ≤ (n : ℕ∞))
  obtain ⟨g, hg, hg0, heq⟩ := hF.analyticOrderAt_ne_top.mp htop
  have hgO : (fun z => g z - g 0) =O[𝓝 0] (fun z : ℂ => z) := by
    simpa using hg.differentiableAt.isBigO_sub (𝕜 := ℂ)
  have hp : (fun z : ℂ => z ^ n * (g z - g 0)) =O[𝓝 0]
      (fun z : ℂ => z ^ (n + 1)) := by
    simpa only [pow_succ] using (isBigO_refl (fun z : ℂ => z ^ n) (𝓝 0)).mul hgO
  refine ⟨n - 1, g 0, by omega, hg0, hT, ?_⟩
  have hleft : n - 1 + 1 = n := by omega
  have hright : n - 1 + 2 = n + 1 := by omega
  rw [hleft, hright]
  apply hp.congr' _ (EventuallyEq.rfl)
  filter_upwards [heq] with z hz
  change F z = _ at hz
  simp only [sub_zero, smul_eq_mul] at hz
  change _ = F z - _
  rw [hz]
  ring

private theorem tendsToCycle_of_return {d : ℕ} {f : Rat d} {C : Cycle f}
    {a x : S} (ha : a ∈ C.val) {p : ℕ} (hp : 0 < p)
    (h : Tendsto (fun n : ℕ => ratIterate f (p * n) x) atTop (𝓝 a)) :
    x ∈ cycleBasin C := by
  obtain ⟨b, _, _, hCb⟩ := C.property
  change Tendsto (fun n => sphericalDistToSet (ratIterate f n x) C.val) atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply Eventually.atTop_of_arithmetic hp.ne'
  intro j _
  have hj := (sphere_dist_cont (ratIterate f j a)).continuousAt.tendsto.comp
    ((iterate_cont f j).continuousAt.tendsto.comp h)
  rw [sphere_dist_self] at hj
  filter_upwards [(Metric.tendsto_nhds.mp hj) ε hε] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (distToCycle_nonneg C _)]
  apply (distToCycle_le _ (orbit_step hCb ha j)).trans_lt
  change dist (sphericalDist (ratIterate f j (ratIterate f (p * n) x))
    (ratIterate f j a)) 0 < ε at hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sphere_dist_nonneg _ _)] at hn
  change sphericalDist (f.val^[p * n + j] x) (ratIterate f j a) < ε
  rw [Nat.add_comm, iterate_add_apply]
  exact hn

open private coordinate_pair from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
open private isOpen_halfPlane scale scale_ne_zero coordinate_of_pow_eq_div
  norm_point_eq branch_ne_zero branch_derivative from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Petals

private structure ReturnPetal (F : S → S) (a : S) where
  R : ℝ
  J : ℂ → S
  W : ℂ → ℂ
  open_image : IsOpen (J '' PetalSpec.rightHalfPlane R)
  holomorphic : Holomorphic (M := .plane) (N := .sphere) (PetalSpec.rightHalfPlane R) J
  regular : ∀ w ∈ PetalSpec.rightHalfPlane R,
    0 < derivativeNorm (M := .plane) (N := .sphere) J w
  step_analytic : AnalyticOnNhd ℂ W (PetalSpec.rightHalfPlane R)
  step_maps : MapsTo W (PetalSpec.rightHalfPlane R) (PetalSpec.rightHalfPlane R)
  intertwine : ∀ w ∈ PetalSpec.rightHalfPlane R, F (J w) = J (W w)
  re_growth : ∀ w ∈ PetalSpec.rightHalfPlane R, w.re + 1 / 2 ≤ (W w).re
  product_bound : ∀ w ∈ PetalSpec.rightHalfPlane R,
    ∃ M : ℝ, ∀ n : ℕ, ‖∏ j ∈ Finset.range n, deriv W ((W^[j]) w)‖ ≤ M
  convergence : ∀ x ∈ J '' PetalSpec.rightHalfPlane R,
    Tendsto (fun n : ℕ => (F^[n]) x) atTop (𝓝 a)

private theorem exists_returnPetal {d : ℕ} (f : Rat d) (m : ℕ) (a : S)
    (hfix : ratIterate f m a = a) (hmult : returnMultiplier f a m = 1)
    (hne : ¬ ratIterate f m =ᶠ[𝓝 a] id) :
    Nonempty (ReturnPetal (ratIterate f m) a) := by
  let F := ratIterate f m
  let c := chosenChart .sphere a
  let e := chart c
  let b := e a
  let T : ℂ → ℂ := fun z => e (F (e.symm (z + b))) - b
  have ha : a ∈ e.source := Germs.chart_valid .sphere a
  have hb : b ∈ e.target := e.map_source ha
  have haF : F a ∈ e.source := by change ratIterate f m a ∈ e.source; rwa [hfix]
  have hF := (Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ F).mp (iterate_holo f m)
  have hG : AnalyticAt ℂ (coordinateMap c c F) b :=
    analytic_germ.mp ((hF.2 a (mem_univ _)).2 c c ha haF)
  have hshift : HasDerivAt (fun z : ℂ => z + b) 1 0 := (hasDerivAt_id _).add_const _
  have hshiftA : AnalyticAt ℂ (fun z : ℂ => z + b) 0 := analyticAt_id.add analyticAt_const
  have ht : AnalyticAt ℂ T 0 :=
    (hG.comp_of_eq hshiftA (zero_add b)).sub analyticAt_const
  have ht0 : T 0 = 0 := by simp [T, b, e.left_inv ha, hfix, F]
  have ht1 : deriv T 0 = 1 := by
    have hD : HasDerivAt (coordinateMap c c F) 1 ((0 : ℂ) + b) := by
      rw [zero_add]
      have h := hG.differentiableAt.hasDerivAt
      change deriv (coordinateMap c c F) b = 1 at hmult
      rwa [hmult] at h
    simpa [T, coordinateMap, e, F, Function.comp_def] using
      ((hD.comp 0 hshift).sub_const b).deriv
  have htne : ¬ T =ᶠ[𝓝 0] id := by
    intro h
    apply hne
    have hsub : Tendsto (fun x => e x - b) (𝓝 a) (𝓝 0) := by
      have h := (chart_continuous c ha).tendsto.sub
        (tendsto_const_nhds (x := b) (f := 𝓝 a))
      change Tendsto (fun x => e x - b) (𝓝 a) (𝓝 (b - b)) at h
      rwa [sub_self] at h
    filter_upwards [hsub h, (chart_open c).mem_nhds ha,
      (hF.2 a (mem_univ _)).1 ((chart_open c).mem_nhds haF)] with x hx hxe hFx
    apply e.injOn hFx hxe
    change e (F (e.symm (e x - b + b))) - b = e x - b at hx
    rwa [sub_add_cancel, e.left_inv hxe, sub_left_inj] at hx
  obtain ⟨l, k, hl, hk, htangent⟩ := tangentExpansion ht ht0 ht1 htne
  obtain ⟨R₀, K, hR₀, _, hpetal⟩ := Petals.attracting_petals T l k hl hk htangent
  let Q : Set ℂ := {z | z + b ∈ e.target ∧ F (e.symm (z + b)) ∈ e.source}
  have hshift' : Tendsto (fun z : ℂ => z + b) (𝓝 0) (𝓝 b) := by
    simpa using hshift.continuousAt.tendsto
  have hsmall : Q ∈ 𝓝 (0 : ℂ) := by
    have hFx : Tendsto (fun z : ℂ => F (e.symm (z + b))) (𝓝 0) (𝓝 (F a)) := by
      have h := (chart_inverse_continuous c hb).tendsto.comp hshift'
      rw [show e.symm b = a from e.left_inv ha] at h
      exact (hF.2 a (mem_univ _)).1.tendsto.comp h
    exact inter_mem (hshift' ((chart_target_open c).mem_nhds hb))
      (hFx ((chart_open c).mem_nhds haF))
  obtain ⟨δ, hδ, hδQ⟩ := Metric.mem_nhds_iff.mp hsmall
  have hp : 0 < 1 / (l : ℝ) := by positivity
  have hlim : Tendsto (fun r : ℝ => ‖scale l k‖ ^ (1 / (l : ℝ)) *
      r ^ (-(1 / (l : ℝ)))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ‖scale l k‖ ^ (1 / (l : ℝ)))).mul
      (tendsto_rpow_neg_atTop hp)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hlim (gt_mem_nhds hδ))
  let R := max R₀ R₁
  have hR : 0 < R := hR₀.trans_le (le_max_left ..)
  let H := PetalSpec.rightHalfPlane R
  let w₀ : ℂ := ↑(R + 1)
  have hw₀ : w₀ ∈ H := by change R < (↑(R + 1) : ℂ).re; simp
  have hw₀' : w₀ ≠ 0 := by
    intro he
    have : 0 < w₀.re := hR.trans hw₀
    simp [he] at this
  obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_pow_nat_eq (scale l k / w₀) hl
  obtain ⟨Z, hZ, _⟩ := Petals.inverse_branch l k R hl hk hR w₀ hw₀ z₀
    (coordinate_of_pow_eq_div (scale_ne_zero hl hk) hw₀' hz₀)
  obtain ⟨hPo, _, _, hWa, hstep, hbound, hconv⟩ :=
    hpetal R (le_max_left ..) Z hZ
  let W := PetalSpec.step T l k Z
  let L : ℂ → ℂ := fun w => Z w + b
  let J : ℂ → S := e.symm ∘ L
  have hnear {w : ℂ} (hw : w ∈ H) : Z w ∈ Q := by
    apply hδQ
    rw [Metric.mem_ball, dist_zero_right, norm_point_eq hl hk (branch_ne_zero hl hR hZ hw),
      hZ.2 w hw]
    exact hR₁ _ ((le_max_right R₀ R₁).trans ((le_of_lt hw).trans (Complex.re_le_norm w)))
  have hL : MapsTo L H e.target := fun _ hw => (hnear hw).1
  have hJopen : IsOpen (J '' H) := by
    have hLo : IsOpen (L '' H) := by
      have heq : L '' H = (fun z : ℂ => z + b) '' (Z '' H) :=
        (image_image (fun z : ℂ => z + b) Z H).symm
      rw [heq]
      exact (Homeomorph.addRight b).isOpenMap _ hPo
    have hsub : L '' H ⊆ (homeChart c).target := by
      rw [homeChart_equiv]
      exact hL.image_subset
    have hopen := (homeChart c).isOpen_image_symm_of_subset_target hLo hsub
    change IsOpen ((homeChart c).toPartialEquiv.symm '' (L '' H)) at hopen
    rw [homeChart_equiv, image_image] at hopen
    exact hopen
  have hInv := (coordinate_pair c (chart_open c) (subset_rfl : e.source ⊆ e.source)).2.1
  change Holomorphic (M := .plane) (N := .sphere) (e '' e.source) e.symm at hInv
  rw [e.image_source_eq_target] at hInv
  have hLa : AnalyticOnNhd ℂ L H := fun w hw => (hZ.1 w hw).add analyticAt_const
  have hLh : Holomorphic (M := .plane) (N := .plane) H L :=
    ⟨isOpen_halfPlane R, fun w hw => (hLa w hw).differentiableAt⟩
  have hJh := Germs.holomorphic_comp hLh hInv hL
  have hJreg (w : ℂ) (hw : w ∈ H) :
      0 < derivativeNorm (M := .plane) (N := .sphere) J w := by
    have hD := Germs.derivative_norm_in_charts () c hJh hw (mem_univ _)
      (e.map_target (hL hw))
    rw [hD]
    have hcoord : coordinateMap (M := .plane) (N := .sphere) () c J =ᶠ[𝓝 w] L := by
      filter_upwards [(isOpen_halfPlane R).mem_nhds hw] with v hv
      exact e.right_inv (hL hv)
    change 0 < ‖deriv (coordinateMap (M := .plane) (N := .sphere) () c J) w‖ *
      density .sphere (e (J w)) / density .plane w
    rw [hcoord.deriv_eq, ((branch_derivative hl hR hZ hw).add_const b).deriv]
    have hn : -Z w / ((l : ℂ) * w) ≠ 0 := by
      apply div_ne_zero (neg_ne_zero.mpr (branch_ne_zero hl hR hZ hw))
      exact mul_ne_zero (by exact_mod_cast hl.ne') (by
        intro he
        have : 0 < w.re := hR.trans hw
        simp [he] at this)
    exact div_pos (mul_pos (norm_pos_iff.mpr hn) (density_pos _ _)) (density_pos _ _)
  have hmap : MapsTo W H H := fun w hw => (hstep w hw).1
  have hsemi (w : ℂ) (hw : w ∈ H) : F (J w) = J (W w) := by
    have heq := (hstep w hw).2.1
    change e (F (J w)) - b = Z (W w) at heq
    change F (J w) = e.symm (Z (W w) + b)
    rw [← heq, sub_add_cancel]
    exact (e.left_inv (hnear hw).2).symm
  refine ⟨⟨R, J, W, hJopen, hJh, hJreg, hWa, hmap, hsemi,
    fun w hw => (hstep w hw).2.2.1, hbound, ?_⟩⟩
  rintro x ⟨w, hw, rfl⟩
  have hWit (n : ℕ) : (W^[n]) w ∈ H := hmap.iterate n hw
  have heqZ (n : ℕ) : (T^[n]) (Z w) = Z ((W^[n]) w) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', ih, iterate_succ_apply', (hstep _ (hWit n)).2.1]
  have heqJ (n : ℕ) : (F^[n]) (J w) = J ((W^[n]) w) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', ih, iterate_succ_apply', hsemi _ (hWit n)]
  have hzlim := hconv (Z w) (mem_image_of_mem Z hw)
  have hshiftlim : Tendsto (fun z : ℂ => e.symm (z + b)) (𝓝 0) (𝓝 a) := by
    have h := (chart_inverse_continuous c hb).tendsto.comp hshift'
    change Tendsto (fun z : ℂ => e.symm (z + b)) (𝓝 0) (𝓝 (e.symm b)) at h
    rwa [show e.symm b = a from e.left_inv ha] at h
  refine (hshiftlim.comp hzlim).congr fun n => ?_
  rw [comp_apply, heqZ, heqJ]
  rfl


private theorem petal_radius_unbounded {F : S → S} {a : S} (P : ReturnPetal F a)
    {U : Set S} (hU : Hyperbolic (M := .sphere) U)
    (hJ : MapsTo P.J (PetalSpec.rightHalfPlane P.R) U)
    (hF : Holomorphic (M := .sphere) (N := .sphere) univ F)
    (hcover : LiftSpec.HolomorphicCover (E := .sphere) (B := .sphere) U U F) :
    False := by
  let H := PetalSpec.rightHalfPlane P.R
  let W := P.W
  let J := P.J
  let D := derivativeNorm (M := .plane) (N := .sphere) J
  let q : ℂ → ℝ := fun w => radius (M := .sphere) U (J w) / D w
  have ho : IsOpen H := isOpen_halfPlane _
  have hWh : Holomorphic (M := .plane) (N := .plane) H W :=
    ⟨ho, fun w hw => (P.step_analytic w hw).differentiableAt⟩
  -- A disk of radius Re(w) - R in the half-plane gives a test map for the covering radius.
  have hq (w : ℂ) (hw : w ∈ H) : w.re - P.R ≤ q w := by
    let r := w.re - P.R
    have hr : 0 < r := sub_pos.mpr hw
    let s : ℂ → ℂ := fun z => w + (r : ℂ) * z
    have hsd (z : ℂ) : HasDerivAt s (r : ℂ) z := by
      simpa [s] using ((hasDerivAt_id z).const_mul (r : ℂ)).const_add w
    have hs : MapsTo s unitDisk H := by
      intro z hz
      have hz' : ‖z‖ < 1 := by simpa [unitDisk, DiskSpec.unitDisk, DiskSpec.disk, Metric.mem_ball] using hz
      have hre : -1 < z.re := by
        linarith [(Complex.abs_re_le_norm z), neg_le_abs z.re]
      change P.R < (s z).re
      simp only [s, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      nlinarith [mul_pos hr (show 0 < z.re + 1 by linarith)]
    have hsh : Holomorphic (M := .plane) (N := .plane) unitDisk s :=
      ⟨Metric.isOpen_ball, fun z _ => (hsd z).differentiableAt⟩
    have hs0 : s 0 = w := by simp [s]
    have h0 : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
    have hder := Germs.derivative_norm_comp hsh P.holomorphic hs h0
    change derivativeNorm (M := .plane) (N := .sphere) (J ∘ s) 0 =
      D (s 0) * ‖deriv s 0‖ at hder
    rw [hs0, (hsd 0).deriv, Complex.norm_real, Real.norm_of_nonneg hr.le] at hder
    apply (le_div_iff₀ (P.regular w hw)).2
    rw [mul_comm, ← hder]
    exact (coveringRadius_isGreatest hU (hJ hw)).2
      ⟨J ∘ s, Germs.holomorphic_comp hsh P.holomorphic hs, hJ.comp hs,
        congrArg J hs0, rfl⟩
  -- Combine the covering isometry with the derivative of the petal conjugacy.
  have hstep (w : ℂ) (hw : w ∈ H) : q (W w) = q w * ‖deriv W w‖ := by
    have hw' := P.step_maps hw
    have hiso := coveringRadius_comp_eq hU hU hcover (J w) (hJ hw)
    change derivativeNorm (M := .sphere) (N := .sphere) F (J w) * radius (M := .sphere) U (J w) =
      radius (M := .sphere) U (F (J w)) at hiso
    rw [P.intertwine w hw] at hiso
    have h₁ := Germs.derivative_norm_comp P.holomorphic hF (mapsTo_univ _ _) hw
    have h₂ := Germs.derivative_norm_comp hWh P.holomorphic P.step_maps hw
    have heq : (F ∘ J) =ᶠ[𝓝 w] (J ∘ W) := by
      filter_upwards [ho.mem_nhds hw] with v hv using P.intertwine v hv
    have hdEq : derivativeNorm (M := .plane) (N := .sphere) (F ∘ J) w =
        derivativeNorm (M := .plane) (N := .sphere) (J ∘ W) w := by
      let c := chosenChart .sphere ((J ∘ W) w)
      have hc := Germs.chart_valid .sphere ((J ∘ W) w)
      have hc' : (F ∘ J) w ∈ (chart c).source := heq.self_of_nhds.symm ▸ hc
      have hA := Germs.derivative_norm_in_charts () c
        (Germs.holomorphic_comp P.holomorphic hF (mapsTo_univ _ _)) hw (mem_univ _) hc'
      have hB := Germs.derivative_norm_in_charts () c
        (Germs.holomorphic_comp hWh P.holomorphic P.step_maps) hw (mem_univ _) hc
      have he : coordinateMap (M := .plane) (N := .sphere) () c (F ∘ J) =ᶠ[𝓝 w]
          coordinateMap (M := .plane) (N := .sphere) () c (J ∘ W) :=
        heq.fun_comp (chart c)
      change derivativeNorm (M := .plane) (N := .sphere) (F ∘ P.J) w =
        derivativeNorm (M := .plane) (N := .sphere) (P.J ∘ W) w
      rw [hA, hB]
      change ‖deriv (coordinateMap (M := .plane) (N := .sphere) () c (F ∘ J)) w‖ *
        density .sphere (chart c ((F ∘ J) w)) / density .plane w =
        ‖deriv (coordinateMap (M := .plane) (N := .sphere) () c (J ∘ W)) w‖ *
        density .sphere (chart c ((J ∘ W) w)) / density .plane w
      rw [he.deriv_eq, heq.self_of_nhds]
    change derivativeNorm (M := .plane) (N := .sphere) (F ∘ P.J) w =
      derivativeNorm (M := .plane) (N := .sphere) (P.J ∘ W) w at hdEq
    rw [h₁, h₂] at hdEq
    change derivativeNorm (M := .sphere) (N := .sphere) F (J w) * D w =
      D (W w) * ‖deriv W w‖ at hdEq
    change radius (M := .sphere) U (J (W w)) / D (W w) = radius (M := .sphere) U (J w) / D w * ‖deriv W w‖
    rw [← hiso, div_mul_eq_mul_div, div_eq_div_iff (P.regular _ hw').ne' (P.regular _ hw).ne']
    linear_combination radius (M := .sphere) U (J w) * hdEq
  let w : ℂ := ↑(P.R + 1)
  have hw : w ∈ H := by change P.R < (↑(P.R + 1) : ℂ).re; simp
  have hm (n : ℕ) : (W^[n]) w ∈ H := P.step_maps.iterate n hw
  have hg (n : ℕ) : w.re + (n : ℝ) / 2 ≤ ((W^[n]) w).re := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', Nat.cast_succ]
      linarith [P.re_growth _ (hm n)]
  have hi (n : ℕ) : q ((W^[n]) w) =
      q w * ‖∏ j ∈ Finset.range n, deriv W ((W^[j]) w)‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', hstep _ (hm n), ih, Finset.prod_range_succ, norm_mul, mul_assoc]
  obtain ⟨M, hM⟩ := P.product_bound _ hw
  have hq₀ : 0 ≤ q w := (sub_pos.mpr hw).le.trans (hq _ hw)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (q w * M + P.R - w.re))
  have hb := hq _ (hm n)
  rw [hi] at hb
  linarith [hg n, mul_le_mul_of_nonneg_left (hM n) hq₀]

private theorem omittedPeriodicPoints {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
    (a : S) (m : ℕ) :
    LoopSeparationSpec.OmitsThree
      {x : S | Tendsto (fun n : ℕ => (ratIterate f m)^[n] x) atTop (𝓝 a)} := by
  classical
  let A : Set (Cycle f) := {C | IsRepellingCycle C ∧ (univ ∩ C.val).Nonempty ∧
    ∀ x ∈ ({a} : Finset S), Disjoint C.val (forwardOrbit f x)}
  have hA : A.Infinite := repellingCycles_infinite f hd isOpen_univ
    (by simpa using juliaSet_nonempty f hd) {a}
  let fallback : Cycle f := hA.nonempty.choose
  have hpick (L : Finset S) : ∃ x, x ∉ L ∧ IsPeriodic f x ∧ x ≠ a := by
    let D : Set (Cycle f) := {C | ∃ x ∈ L, x ∈ C.val}
    have hD : D.Finite := by
      refine (L.finite_toSet.image (fun x => if hx : IsPeriodic f x then cycleOf f x hx
        else fallback)).subset ?_
      rintro C ⟨x, hxL, hx⟩
      obtain ⟨b, p, hp, hb⟩ := C.property
      have hb' : b ∈ C.val := hb.symm ▸ (show b ∈ forwardOrbit f b from ⟨0,rfl⟩)
      have hx' : IsPeriodic f x := ⟨p, cycle_period_at hb' hx hp⟩
      refine ⟨x, hxL, ?_⟩
      dsimp only
      rw [dite_eq_left hx']
      exact Subtype.ext (forwardOrbit_eq_cycle hx)
    obtain ⟨C, hC, hCD⟩ := hA.exists_notMem_finite hD
    obtain ⟨x, p, hp, hx⟩ := C.property
    have hxC : x ∈ C.val := hx.symm ▸ (show x ∈ forwardOrbit f x from ⟨0,rfl⟩)
    refine ⟨x, fun hxL => hCD ⟨x, hxL, hxC⟩, ⟨p, hp⟩, ?_⟩
    intro he
    exact disjoint_left.mp (hC.2.2 a (Finset.mem_singleton_self a)) hxC
      (he.symm ▸ (show a ∈ forwardOrbit f a from ⟨0,rfl⟩))
  have homit (x : S) (hx : IsPeriodic f x) (hxa : x ≠ a) :
      ¬ Tendsto (fun n : ℕ => (ratIterate f m)^[n] x) atTop (𝓝 a) := by
    intro ht
    obtain ⟨p, hp⟩ := hx
    have heq (n : ℕ) : (ratIterate f m)^[p * n] x = x := by
      change (f.val^[m])^[p * n] x = x
      rw [← iterate_mul, Nat.mul_left_comm]
      exact iterate_mul_fixed f x p hp.2.1 _
    have ht' := (ht.comp (mul_tendsto_atTop p hp.1)).congr heq
    exact hxa (tendsto_nhds_unique tendsto_const_nhds ht')
  obtain ⟨x, _, hx, hxa⟩ := hpick ∅
  obtain ⟨y, hyx, hy, hya⟩ := hpick {x}
  obtain ⟨z, hzxy, hz, hza⟩ := hpick {x, y}
  exact ⟨x, homit x hx hxa, y, homit y hy hya, z, homit z hz hza,
    Ne.symm (by simpa using hyx), Ne.symm (fun h => hzxy (by simp [h])),
    Ne.symm (fun h => hzxy (by simp [h]))⟩


open private iterate_componentwiseNonconstant from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseRepelling
open private coordinate_degree_id from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem return_basin_has_critical {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
    {m : ℕ} {a : S} (P : ReturnPetal (ratIterate f m) a) :
    ∃ x ∈ criticalPoints (M := .sphere) (N := .sphere) univ (ratIterate f m),
      Tendsto (fun n : ℕ => (ratIterate f m)^[n] x) atTop (𝓝 a) := by
  let F := ratIterate f m
  let H := PetalSpec.rightHalfPlane P.R
  let V := P.J '' H
  let B : Set S := ⋃ n : ℕ, (F^[n]) ⁻¹' V
  let w : ℂ := ↑(P.R + 1)
  let x := P.J w
  have hw : w ∈ H := by change P.R < (↑(P.R + 1) : ℂ).re; simp
  have hx : x ∈ V := mem_image_of_mem P.J hw
  have hV : V ⊆ B := fun y hy => mem_iUnion.mpr ⟨0, hy⟩
  have hmaps : MapsTo F V V := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨P.W v, P.step_maps hv, (P.intertwine v hv).symm⟩
  have hpre : F ⁻¹' B = B := by
    ext y
    change F y ∈ B ↔ y ∈ B
    simp only [B, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n+1, by rwa [iterate_succ_apply]⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, by rw [← iterate_succ_apply, iterate_succ_apply']; exact hmaps hn⟩
  have hBo : IsOpen B := isOpen_iUnion fun n => P.open_image.preimage ((iterate_cont f m).iterate n)
  have hBlim (y : S) (hy : y ∈ B) : Tendsto (fun n : ℕ => (F^[n]) y) atTop (𝓝 a) := by
    obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    apply (tendsto_add_atTop_iff_nat n).mp
    simpa only [comp_def, iterate_add_apply] using P.convergence _ hn
  let U := connectedComponentIn B x
  have hxU : x ∈ U := mem_connectedComponentIn (hV hx)
  let : LocallyConnectedSpace S := D12Complex.Ch15.sphere_locallyConnected
  have hUo : IsOpen U := hBo.connectedComponentIn
  have hUsub : U ⊆ B := connectedComponentIn_subset _ _
  have hVpre : IsPreconnected V := (convex_halfSpace_re_gt P.R).isPreconnected.image P.J
    (fun y hy => ((Germs.holomorphic_iff (M := .plane) (N := .sphere) H P.J).mp P.holomorphic).2 y hy |>.1.continuousWithinAt)
  have hVU := hVpre.subset_connectedComponentIn hx hV
  have hhyper : Hyperbolic (M := .sphere) U := isHyperbolic_of_omitsThree U hUo (by
    obtain ⟨a₁, h₁, a₂, h₂, a₃, h₃, h₁₂, h₁₃, h₂₃⟩ := omittedPeriodicPoints f hd a m
    exact ⟨a₁, fun h => h₁ (hBlim _ (hUsub h)), a₂, fun h => h₂ (hBlim _ (hUsub h)),
      a₃, fun h => h₃ (hBlim _ (hUsub h)), h₁₂, h₁₃, h₂₃⟩)
  have hF := iterate_holo f m
  have hFn := iterate_componentwiseNonconstant f m
  have ht := (Proper.component_restriction hF hFn (Proper.sphere_proper hF)
    hBo (subset_univ _) (mem_univ x) (hV (hmaps hx))).1
  change ProperSpec.ProperOn (M := .sphere) (N := .sphere)
    (connectedComponentIn (univ ∩ F ⁻¹' B) x) (connectedComponentIn B (F x)) F at ht
  rw [univ_inter, hpre, ← connectedComponentIn_eq (hVU (hmaps hx))] at ht
  by_contra! hnone
  have hK : criticalPoints (M := .sphere) (N := .sphere) U F = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact hnone y ⟨mem_univ y, hy.2⟩ (hBlim _ (hUsub hy.1))
  have hcov := Proper.regular_cover (holomorphic_restrict hF hUo (subset_univ _))
    (nonconstant_restrict hF hFn hUo (subset_univ _)) ⟨x, hxU⟩ hUo
    (isConnected_connectedComponentIn_iff.mpr (hV hx)) ht
  let K := ProperSpec.CriticalValues (M := .sphere) (N := .sphere) U F
  change LiftSpec.HolomorphicCover (E := .sphere) (B := .sphere)
    (U ∩ F ⁻¹' (U \ K)) (U \ K) F at hcov
  dsimp only [K] at hcov
  have hFU : U ⊆ F ⁻¹' U := ht.choose
  rw [ProperSpec.CriticalValues, hK, image_empty, sdiff_empty,
    inter_eq_left.mpr hFU] at hcov
  exact petal_radius_unbounded P hhyper (fun w hw => hVU (mem_image_of_mem _ hw)) hF hcov

private theorem critical_of_iterate {d : ℕ} (f : Rat d) (n : ℕ) (x : S)
    (h : 1 < GermSpec.degree (M := .sphere) (N := .sphere) (ratIterate f n) x) :
    ∃ j < n, ratIterate f j x ∈ DegreeDefsSpec.criticalSet univ f.val := by
  induction n with
  | zero =>
    change 1 < GermSpec.degree (M := .sphere) (N := .sphere) id x at h
    simp only [GermSpec.degree, id_eq] at h
    rw [coordinate_degree_id (Germs.chart_valid .sphere x) (Germs.chart_valid .sphere x)] at h
    exact (lt_irrefl _ h).elim
  | succ n ih =>
    have he : ratIterate f (n + 1) = f.val ∘ ratIterate f n := iterate_succ' _ _
    rw [he, Germs.degree_comp (M := .sphere) (N := .sphere) (P := .sphere)
      (iterate_holo f n) (rat_holomorphic f)
      (mapsTo_univ _ _) (iterate_componentwiseNonconstant f n)
      (rat_global_nonconstant f) (mem_univ x)] at h
    by_cases hk : 1 < GermSpec.degree (M := .sphere) (N := .sphere)
        f.val (ratIterate f n x)
    · refine ⟨n, Nat.lt_succ_self n, mem_univ _, ?_⟩
      rwa [Germs.sphere_degree] at hk
    · have hn : 1 < GermSpec.degree (M := .sphere) (N := .sphere) (ratIterate f n) x := by
        by_contra! hbad
        exact (not_lt_of_ge (by simpa using Nat.mul_le_mul hbad (le_of_not_gt hk))) h
      obtain ⟨j, hj, hjc⟩ := ih hn
      exact ⟨j, hj.trans (Nat.lt_succ_self n), hjc⟩

private theorem parabolic_petal {d : ℕ} {f : Rat d} (C : Cycle f)
    (hd : 2 ≤ d) (hC : IsParabolicCycle C) :
    ∃ a ∈ C.val, ∃ m : ℕ, 0 < m ∧ Nonempty (ReturnPetal (ratIterate f m) a) := by
  obtain ⟨a, p, hp, hCa⟩ := C.property
  have ha : a ∈ C.val := hCa.symm ▸ (show a ∈ forwardOrbit f a from ⟨0,rfl⟩)
  obtain ⟨k, hk, hfix, hmult, hne⟩ := parabolic_tangent C hd hC ha hp
  exact ⟨a, ha, p*k, Nat.mul_pos hp.1 hk, exists_returnPetal f (p*k) a hfix hmult hne⟩

theorem parabolicCycle_attracts_open : parabolicCycle_attracts_open_type := by
  intro d f C hd hC
  obtain ⟨a, ha, m, hm, ⟨P⟩⟩ := parabolic_petal C hd hC
  have hH : (PetalSpec.rightHalfPlane P.R).Nonempty :=
    ⟨↑(P.R + 1), by change P.R < (↑(P.R + 1) : ℂ).re; simp⟩
  refine ⟨_, P.open_image, hH.image P.J, fun x hx => tendsToCycle_of_return ha hm ?_⟩
  change Tendsto (fun n : ℕ => f.val^[m * n] x) atTop (𝓝 a)
  have h := P.convergence x hx
  change Tendsto (fun n : ℕ => (f.val^[m])^[n] x) atTop (𝓝 a) at h
  simpa only [iterate_mul] using h

private theorem parabolic_criticalOrbit {d : ℕ} {f : Rat d} (C : Cycle f)
    (hd : 2 ≤ d) (hC : IsParabolicCycle C) :
    ∃ x ∈ DegreeDefsSpec.criticalSet univ f.val, ∃ a ∈ C.val, ∃ m : ℕ, 0 < m ∧
      Tendsto (fun n : ℕ => ratIterate f (m * n) x) atTop (𝓝 a) := by
  obtain ⟨a, ha, m, hm, ⟨P⟩⟩ := parabolic_petal C hd hC
  obtain ⟨x, hx, hlim⟩ := return_basin_has_critical f hd P
  obtain ⟨j, _, hj⟩ := critical_of_iterate f m x hx.2
  obtain ⟨b, _, _, hCb⟩ := C.property
  refine ⟨ratIterate f j x, hj, ratIterate f j a, orbit_step hCb ha j, m, hm, ?_⟩
  have hc := ((iterate_cont f j).continuousAt (x := a)).tendsto.comp hlim
  change Tendsto (fun n : ℕ => f.val^[m * n] (f.val^[j] x)) atTop (𝓝 (ratIterate f j a))
  change Tendsto (fun n : ℕ => f.val^[j] ((f.val^[m])^[n] x)) atTop
    (𝓝 (ratIterate f j a)) at hc
  simpa only [← iterate_mul, ← iterate_add_apply, Nat.add_comm j] using hc

theorem attractingOrParabolicCycles_finite : attractingOrParabolicCycles_finite_type := by
  intro d f hd
  classical
  let B := {C : Cycle f | IsParabolicCycle C}
  have hex (C : B) := parabolic_criticalOrbit C.val hd C.property
  let g (C : B) : S := (hex C).choose
  have hg : Injective g := by
    intro C D h
    obtain ⟨a, ha, m, hm, hma⟩ := (hex C).choose_spec.2
    obtain ⟨b, hb, k, hk, hkb⟩ := (hex D).choose_spec.2
    change Tendsto (fun n : ℕ => ratIterate f (m*n) (g C)) atTop (𝓝 a) at hma
    change Tendsto (fun n : ℕ => ratIterate f (k*n) (g D)) atTop (𝓝 b) at hkb
    rw [← h] at hkb
    have hma' := hma.comp (mul_tendsto_atTop k hk)
    have hkb' := hkb.comp (mul_tendsto_atTop m hm)
    rw [show (fun n : ℕ => ratIterate f (k*n) (g C)) ∘ (fun n => m*n) =
      (fun n : ℕ => ratIterate f (m*n) (g C)) ∘ (fun n => k*n) from
        funext fun j => by simp only [comp_apply, Nat.mul_left_comm k m]] at hkb'
    have hab := tendsto_nhds_unique hma' hkb'
    exact Subtype.ext (Subtype.ext ((forwardOrbit_eq_cycle ha).symm.trans
      (forwardOrbit_eq_cycle (hab.symm ▸ hb))))
  have hgfin : (g '' univ).Finite := (rat_criticalSet_finite f).subset
    (image_subset_iff.mpr fun C _ => (hex C).choose_spec.1)
  have : Finite B := Finite.of_finite_univ (hgfin.of_finite_image hg.injOn)
  exact (attractingCycles_finite f hd).union (Set.toFinite B)

end YeChenII
