import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtPrefix
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.UniRadius
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Basin
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Schwarz
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch09.Rouche
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Function
open scoped Topology

namespace YeChenII

open Germs
open RtPrefixSpec (affineChart affinePrefix)
open private finite_iterate_holomorphic finite_source_coe from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.UniRadius
open private iterate_holo iterateDeriv iterateDeriv_return iterate_mul_fixed
  cycle_period_at cycle_is_finite iterate_cont from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract
open private derivative_norm_chosen density_pos from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private def affine (p k : ℂ) (z : ℂ) : ℂ := p + k * z

private theorem affine_hasDeriv (p k z : ℂ) : HasDerivAt (affine p k) k z := by
  have h := ((hasDerivAt_id z).const_mul k).const_add p
  exact (show HasDerivAt (fun x : ℂ => p + k * x) (k * 1) z from h) |>.congr_deriv (mul_one k)

private theorem affine_sub (p k z w : ℂ) : affine p k z - affine p k w = k * (z - w) := by
  simp [affine]
  ring

private theorem norm_real_pos {R : ℝ} (hR : 0 < R) : ‖(R : ℂ)‖ = R := by
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]

private theorem affine_inj (p : ℂ) {k : ℂ} (hk : k ≠ 0) : Injective (affine p k) := by
  intro z w hw
  exact mul_left_cancel₀ hk (add_left_cancel hw)

private theorem affine_chart_inj (p : ℂ) {R : ℝ} (hR : 0 < R) :
    Injective (affineChart p R) :=
  OnePoint.coe_injective.comp (affine_inj p (Complex.ofReal_ne_zero.mpr hR.ne'))

private theorem affine_mem_disk (p : ℂ) {R : ℝ} (hR : 0 < R) (z : ℂ)
    (hz : z ∈ unitDisk) : affine p (R : ℂ) z ∈ disk p R := by
  change dist z 0 < 1 at hz
  change dist (affine p (R : ℂ) z) p < R
  have hp : affine p (R : ℂ) 0 = p := by simp [affine]
  suffices dist (affine p (R : ℂ) z) (affine p (R : ℂ) 0) < R by rwa [hp] at this
  rw [dist_eq_norm, affine_sub, norm_mul, norm_real_pos hR]
  rw [dist_eq_norm] at hz
  nlinarith

private theorem affine_coord_holomorphic_inj {d : ℕ} (f : Rat d) (p : ℂ) {R : ℝ}
    (hR : 0 < R) (a : ℕ)
    (hF : UnivalentOn (disk p R) (finiteChart ∘ ratIterate f a ∘ sphereFinite)) :
    UnivalentOn unitDisk (affinePrefix f p R a) := by
  have hne := Complex.ofReal_ne_zero.mpr hR.ne'
  refine ⟨⟨Metric.isOpen_ball, fun z hz => ?_⟩, ?_⟩
  · let F := finiteChart ∘ ratIterate f a ∘ sphereFinite
    have h := (hF.1.2 (affine p (R : ℂ) z) (affine_mem_disk p hR z hz)).comp z
      (affine_hasDeriv p (R : ℂ) z).differentiableAt
    exact (h.sub_const p).div_const _
  · intro z hz w hw he
    apply affine_inj p hne
    apply hF.2 (affine_mem_disk p hR z hz) (affine_mem_disk p hR w hw)
    exact sub_left_inj.mp (div_left_inj' hne |>.mp he)

private theorem affine_image_eq {d : ℕ} (f : Rat d) (p : ℂ) {R : ℝ}
    (hR : 0 < R) (a : ℕ) {z : ℂ}
    (hz : ratIterate f a (affineChart p R z) ∈ finiteChart.source) :
    affineChart p R (affinePrefix f p R a z) = ratIterate f a (affineChart p R z) := by
  unfold affineChart affinePrefix
  change sphereFinite (p + (R : ℂ) *
    ((finiteChart (ratIterate f a (sphereFinite (p + (R : ℂ) * z))) - p) / (R : ℂ))) = _
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR.ne'), add_sub_cancel]
  exact finiteChart.left_inv hz

private theorem iterate_apply_add {d : ℕ} (f : Rat d) (a b : ℕ) (z : S) :
    ratIterate f (a + b) z = ratIterate f a (ratIterate f b z) :=
  Function.iterate_add_apply f.val a b z

private theorem affine_comp_at {d : ℕ} (f : Rat d) (p : ℂ) {R : ℝ} (hR : 0 < R)
    (a b : ℕ) {v : ℂ}
    (ha : ratIterate f a (affineChart p R v) ∈ finiteChart.source) :
    affinePrefix f p R b (affinePrefix f p R a v) = affinePrefix f p R (b + a) v := by
  change (finiteChart (ratIterate f b (affineChart p R (affinePrefix f p R a v))) - p) / (R : ℂ) =
    (finiteChart (ratIterate f (b + a) (affineChart p R v)) - p) / (R : ℂ)
  rw [affine_image_eq f p hR a ha, iterate_apply_add]

private theorem affine_prefix_deriv_mul {d : ℕ} (f : Rat d) (p : ℂ) {R : ℝ} (hR : 0 < R)
    (a b : ℕ) {v : ℂ}
    (hfin : ∀ z ∈ unitDisk, ratIterate f a (affineChart p R z) ∈ finiteChart.source)
    (ha : HolomorphicOn unitDisk (affinePrefix f p R a))
    (hb : HolomorphicOn unitDisk (affinePrefix f p R b))
    (hv : v ∈ unitDisk) (hw : affinePrefix f p R a v ∈ unitDisk) :
    deriv (affinePrefix f p R (b + a)) v =
      deriv (affinePrefix f p R b) (affinePrefix f p R a v) *
        deriv (affinePrefix f p R a) v := by
  have he : (affinePrefix f p R b ∘ affinePrefix f p R a) =ᶠ[𝓝 v]
      affinePrefix f p R (b + a) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hv] with z hz
    exact affine_comp_at f p hR a b (hfin z hz)
  rw [← he.deriv_eq]
  exact deriv_comp _ (hb.2 _ hw) (ha.2 _ hv)


private theorem affine_prefix_hasDeriv {d : ℕ} (f : Rat d) (a : ℕ) (p : ℂ)
    {R : ℝ} (hR : 0 < R) (z : ℂ)
    (hf : DifferentiableAt ℂ (finiteChart ∘ ratIterate f a ∘ sphereFinite)
      (affine p (R : ℂ) z)) :
    HasDerivAt (affinePrefix f p R a)
      (deriv (finiteChart ∘ ratIterate f a ∘ sphereFinite) (affine p (R : ℂ) z)) z := by
  have H := (((hf.hasDerivAt.comp z (affine_hasDeriv p (R : ℂ) z)).sub_const p).div_const (R : ℂ))
  rw [mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')] at H
  exact H

private theorem trapping_unit_disk {U : Set ℂ} {F : ℂ → ℂ}
    (hF : HolomorphicOn U F) (hU : Metric.closedBall 0 1 ⊆ U)
    (hmap : MapsTo F (Metric.closedBall 0 1) unitDisk) :
    ∃ z ∈ unitDisk, F z = z ∧ ‖deriv F z‖ < 1 := by
  classical
  -- Rouché compares the fixed-point equation with the identity on the boundary.
  have hR (z : ℂ) (hz : z ∈ Metric.sphere 0 1) : ‖(z - F z) - id z‖ < ‖id z‖ := by
    have h := hmap (Metric.sphere_subset_closedBall hz)
    change dist (F z) 0 < 1 at h
    rw [Metric.mem_sphere, dist_zero_right] at hz
    simpa [id, dist_zero_right, norm_neg] using (show ‖F z‖ < ‖z‖ by simpa [hz] using h)
  obtain ⟨_, A, B, hA, hB, heq⟩ :=
    D12Complex.Rouche.circle U 0 1 id (fun z => z - F z) zero_lt_one
      ⟨hF.1, fun _ _ => differentiableAt_id⟩
      ⟨hF.1, fun z hz => differentiableAt_id.sub (hF.2 z hz)⟩ hU hR
  have hA0 : A = {0} := by
    ext z
    simp only [hA, Finset.mem_singleton, id_eq]
    exact ⟨And.right, fun e => ⟨e ▸ Metric.mem_ball_self zero_lt_one, e⟩⟩
  rw [hA0, Finset.sum_singleton] at heq
  have hsum : analyticOrderNatAt (id : ℂ → ℂ) 0 = 1 := by simp [analyticOrderNatAt]
  rw [hsum] at heq
  obtain ⟨z, hz⟩ : B.Nonempty := by
    by_contra! he
    rw [he, Finset.sum_empty] at heq
    omega
  have hzb := (hB z).mp hz
  have hzfix : F z = z := (sub_eq_zero.mp hzb.2).symm
  have hh : HolomorphicOn unitDisk F :=
    ⟨Metric.isOpen_ball, fun w hw => hF.2 w (hU (Metric.ball_subset_closedBall hw))⟩
  have hm : MapsTo F unitDisk unitDisk := hmap.mono_left Metric.ball_subset_closedBall
  have hd := (diskSchwarzPick F hh hm z hzb.1).2
  rw [hzfix] at hd
  have hp : 0 < SchwarzSpec.diskDensity z := by
    have h : ‖z‖ < 1 := by simpa [DiskSpec.unitDisk, DiskSpec.disk, dist_zero_right] using hzb.1
    exact div_pos (by norm_num) (by nlinarith [norm_nonneg z])
  refine ⟨z, hzb.1, hzfix, lt_of_le_of_ne (le_of_mul_le_mul_left (by simpa using hd) hp) ?_⟩
  intro he
  have hEq : diskDensity (F z) * ‖deriv F z‖ = diskDensity z := by rw [hzfix, he, mul_one]
  -- Equality in Schwarz–Pick would make the map onto the open disk.
  obtain ⟨G, hG⟩ := ((diskSchwarzPick_eq_iff F hh hm z hzb.1).2.mp hEq)
  obtain ⟨w, hw, hwmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    (show ContinuousOn (fun x => ‖F x‖) (Metric.closedBall 0 1) from
      fun x hx => (hF.2 x (hU hx)).continuousAt.norm.continuousWithinAt)
  have hbound : ‖F w‖ < 1 := by
    have h := hmap hw
    change dist (F w) 0 < 1 at h
    simpa using h
  let y : ℂ := ((1 + ‖F w‖) / 2 : ℝ)
  have hyn : ‖y‖ = (1 + ‖F w‖) / 2 := norm_real_pos (by positivity)
  have hy : y ∈ unitDisk := by
    change dist y 0 < 1
    rw [dist_zero_right, hyn]
    linarith
  have hle : ‖F (G y)‖ ≤ ‖F w‖ :=
    hwmax (Metric.ball_subset_closedBall (hG.2.2.2.1 hy))
  rw [hG.2.2.2.2.2 hy, hyn] at hle
  linarith

private theorem cycle_point_decay {d : ℕ} {f : Rat d} {C : Cycle f}
    (hC : IsAttractingCycle C) {x : S} (hx : x ∈ C.val) :
    Tendsto (fun n : ℕ => sphereSphericalDeriv (ratIterate f n) x) atTop (𝓝 0) := by
  let a := C.property.choose
  let p := C.property.choose_spec.choose
  have ha := C.property.choose_spec.choose_spec.1
  have haC : a ∈ C.val := by
    rw [C.property.choose_spec.choose_spec.2]
    exact ⟨0, rfl⟩
  have hp : HasExactPeriod f x p := cycle_period_at haC hx ha
  let g := fun n : ℕ => sphereSphericalDeriv (ratIterate f n) x
  have hret (k : ℕ) : g (p * k) = ‖cycleMultiplier C‖ ^ k := by
    have hfix := iterate_mul_fixed f x p hp.2.1 k
    change GermSpec.derivativeNorm (M := .sphere) (N := .sphere) (ratIterate f (p*k)) x = _
    rw [derivative_norm_chosen, hfix]
    have heq := iterateDeriv_return f (p*k) x hfix
    have hpow := multiplier_power f x p k hp.2.1
    have hmult := multiplier_cycle C hx hp
    have hz := density_pos .sphere (GermSpec.chart (GermSpec.chosenChart .sphere x) x)
    rw [mul_div_cancel_right₀ _ hz.ne']
    unfold iterateDeriv at heq
    rw [hfix] at heq
    rw [heq]
    change ‖CyclesSpec.returnMultiplier f x (p*k)‖ = ‖CyclesSpec.cycleMultiplier C‖ ^ k
    rw [hpow, hmult, norm_pow]
  -- The finitely many residues modulo the exact period bound the last factor.
  let B := ∑ j ∈ Finset.range p, g j
  have hnonneg (n : ℕ) : 0 ≤ g n := by
    change 0 ≤ GermSpec.derivativeNorm (M := .sphere) (N := .sphere) (ratIterate f n) x
    rw [derivative_norm_chosen]
    exact div_nonneg (mul_nonneg (norm_nonneg _) (density_pos .sphere _).le)
      (density_pos .sphere _).le
  have hdiv : Tendsto (fun n : ℕ => n / p) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun k => ⟨k * p, fun n hn => ?_⟩
    exact (Nat.le_div_iff_mul_le hp.1).mpr hn
  have hlim : Tendsto (fun n : ℕ => B * ‖cycleMultiplier C‖ ^ (n / p)) atTop (𝓝 (B * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hC).comp hdiv).const_mul B
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hnonneg (fun n => ?_)
  have hfix := iterate_mul_fixed f x p hp.2.1 (n / p)
  have he : g n = g (n % p) * g (p * (n / p)) := by
    conv_lhs => rw [← Nat.mod_add_div n p]
    change GermSpec.derivativeNorm (M := .sphere) (N := .sphere)
      (ratIterate f (n % p + p * (n / p))) x = _
    rw [show ratIterate f (n % p + p * (n / p)) =
        ratIterate f (n % p) ∘ ratIterate f (p * (n / p)) from
          Function.iterate_add _ _ _]
    rw [derivative_norm_comp (iterate_holo f (p * (n / p))) (iterate_holo f (n % p))
      (mapsTo_univ _ _) (mem_univ x), hfix]
    rfl
  change g n ≤ _
  rw [he, hret]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_range.mpr (Nat.mod_lt _ hp.1)))
    (pow_nonneg (norm_nonneg _) _)


private theorem attracting_cycle_of_multiplier {d : ℕ} {f : Rat d} {x : S} {a : ℕ}
    (ha : 0 < a) (hfix : ratIterate f a x = x) (hm : ‖returnMultiplier f x a‖ < 1) :
    ∃ C : Cycle f, IsAttractingCycle C ∧ x ∈ C.val := by
  classical
  let P := fun n : ℕ => 0 < n ∧ ratIterate f n x = x
  have hP : ∃ n, P n := ⟨a, ha, hfix⟩
  let k := Nat.find hP
  have hk := Nat.find_spec hP
  have hkp : HasExactPeriod f x k :=
    ⟨hk.1, hk.2, fun m hm hmk hmf => (Nat.find_min hP hmk) ⟨hm, hmf⟩⟩
  have hdiv : k ∣ a := by
    have hmod : ratIterate f (a % k) x = x := by
      calc
        _ = ratIterate f (a % k) (ratIterate f (k * (a / k)) x) := by
          rw [iterate_mul_fixed f x k hk.2]
        _ = _ := by rw [← iterate_apply_add, Nat.mod_add_div, hfix]
    exact Nat.dvd_of_mod_eq_zero (by
      by_contra! hne
      exact hkp.2.2 _ (Nat.pos_of_ne_zero hne) (Nat.mod_lt _ hk.1) hmod)
  obtain ⟨b, hab⟩ := hdiv
  let C : Cycle f := cycleOf f x ⟨k, hkp⟩
  have hx : x ∈ C.val := ⟨0, rfl⟩
  refine ⟨C, ?_, hx⟩
  rw [hab] at hm
  change ‖CyclesSpec.returnMultiplier f x (k*b)‖ < 1 at hm
  rw [multiplier_power f x k b hk.2, multiplier_cycle C hx hkp, norm_pow] at hm
  exact lt_of_not_ge (fun h => (not_lt_of_ge (one_le_pow₀ h)) hm)

private theorem finite_open_domain {d : ℕ} (f : Rat d) (a : ℕ) :
    IsOpen ((ratIterate f a ∘ sphereFinite) ⁻¹' finiteChart.source) := by
  have ho : IsOpen (finiteChart.source : Set S) :=
    isClosed_singleton.isOpen_compl
  exact ho.preimage ((iterate_cont f a).comp OnePoint.continuous_coe)

private theorem trap_yields_attracting {d : ℕ} (f : Rat d) (a : ℕ) (ha : 0 < a)
    (p : ℂ) (R : ℝ) (hR : 0 < R) (b : ℂ) (u : ℝ) (hu : 0 < u)
    (hmap : MapsTo (ratIterate f a) (affineChart p R '' Metric.closedBall b u)
      (affineChart p R '' disk b u)) :
    ∃ C : Cycle f, IsAttractingCycle C ∧
      ∃ z ∈ disk b u, affineChart p R z ∈ C.val := by
  let q := affine p (R : ℂ) b
  let L := R * u
  have hL : 0 < L := mul_pos hR hu
  let T := affine b (u : ℂ)
  let Q := affineChart q L
  have hQT (z : ℂ) : Q z = affineChart p R (T z) := by
    unfold Q affineChart q T L affine
    push_cast
    congr 1
    ring
  have hclosed (z : ℂ) (hz : z ∈ Metric.closedBall 0 1) :
      T z ∈ Metric.closedBall b u := by
    change dist (T z) b ≤ u
    have hTb : T 0 = b := by simp [T, affine]
    conv_lhs => rw [← hTb]
    rw [dist_eq_norm, affine_sub, norm_mul, norm_real_pos hu]
    exact mul_le_of_le_one_right hu.le (by simpa [dist_eq_norm] using hz)
  have hball (z : ℂ) (hz : z ∈ unitDisk) : T z ∈ disk b u := affine_mem_disk b hu z hz
  have hsurj {y : ℂ} (hy : y ∈ disk b u) : ∃ z ∈ unitDisk, T z = y := by
    have hne := Complex.ofReal_ne_zero.mpr hu.ne'
    refine ⟨(y - b) / (u : ℂ), ?_, ?_⟩
    · change dist ((y - b) / (u : ℂ)) 0 < 1
      rw [dist_zero_right, norm_div, norm_real_pos hu, div_lt_iff₀ hu, one_mul]
      simpa only [dist_eq_norm] using Metric.mem_ball.mp hy
    · simp [T, affine, mul_div_cancel₀ _ hne, add_sub_cancel]
  let F := affinePrefix f q L a
  let V := (ratIterate f a ∘ sphereFinite) ⁻¹' finiteChart.source
  let U := (affine q (L : ℂ)) ⁻¹' V
  have hvopen : IsOpen V := finite_open_domain f a
  have huopen : IsOpen U := hvopen.preimage
    (continuous_iff_continuousAt.mpr fun z => (affine_hasDeriv q (L : ℂ) z).continuousAt)
  have hFV := finite_iterate_holomorphic f a hvopen (show MapsTo _ V finiteChart.source from fun _ hz => hz)
  have hF : HolomorphicOn U F :=
    ⟨huopen, fun z hz => (affine_prefix_hasDeriv f a q hL z (hFV.2 _ hz)).differentiableAt⟩
  have hmaps (z : ℂ) (hz : z ∈ Metric.closedBall 0 1) :
      ∃ w ∈ unitDisk, Q w = ratIterate f a (Q z) := by
    obtain ⟨y, hy, hey⟩ := hmap (show Q z ∈ affineChart p R '' Metric.closedBall b u from
      ⟨T z, hclosed z hz, (hQT z).symm⟩)
    obtain ⟨w, hw, hwT⟩ := hsurj hy
    exact ⟨w, hw, by rw [hQT, hwT, hey]⟩
  have hU : Metric.closedBall 0 1 ⊆ U := by
    intro z hz
    obtain ⟨w, hw, hew⟩ := hmaps z hz
    change ratIterate f a (Q z) ∈ finiteChart.source
    rw [← hew]
    exact finite_source_coe _
  have hm : MapsTo F (Metric.closedBall 0 1) unitDisk := by
    intro z hz
    obtain ⟨w, hw, hew⟩ := hmaps z hz
    have he := affine_image_eq f q hL a (hU hz)
    change affinePrefix f q L a z ∈ unitDisk
    rw [affine_chart_inj q hL (he.trans hew.symm)]
    exact hw
  obtain ⟨z, hz, he, hed⟩ := trapping_unit_disk hF hU hm
  have hzU := hU (Metric.ball_subset_closedBall hz)
  have hfix : ratIterate f a (Q z) = Q z := by
    rw [← affine_image_eq f q hL a hzU]
    exact congrArg Q he
  have hc : DegreeDefsSpec.degreeCoordinate (Q z) = .finite := by
    unfold DegreeDefsSpec.degreeCoordinate
    exact ite_eq_right (OnePoint.coe_ne_infty _)
  have hmult : returnMultiplier f (Q z) a = deriv F z := by
    change deriv (fun w => D12Complex.sphereCoordinate (DegreeDefsSpec.degreeCoordinate (Q z))
      (ratIterate f a ((D12Complex.sphereCoordinate (DegreeDefsSpec.degreeCoordinate (Q z))).symm w)))
      (D12Complex.sphereCoordinate (DegreeDefsSpec.degreeCoordinate (Q z)) (Q z)) = _
    rw [hc]
    exact (affine_prefix_hasDeriv f a q hL z (hFV.2 _ hzU)).deriv.symm
  obtain ⟨C, hC, hCZ⟩ := attracting_cycle_of_multiplier ha hfix (hmult ▸ hed)
  exact ⟨C, hC, T z, hball z hz, hQT z ▸ hCZ⟩

private theorem affine_spherical_formula {d : ℕ} (f : Rat d) (a : ℕ) (p : ℂ)
    {R : ℝ} (hR : 0 < R) (z : ℂ)
    (hfin : ratIterate f a (affineChart p R z) ∈ finiteChart.source)
    (hder : DifferentiableAt ℂ (finiteChart ∘ ratIterate f a ∘ sphereFinite)
      (affine p (R : ℂ) z)) :
    sphereSphericalDeriv (ratIterate f a) (affineChart p R z) =
      ‖deriv (affinePrefix f p R a) z‖ *
      ((1 + ‖affine p (R : ℂ) z‖ ^ 2) /
        (1 + ‖affine p (R : ℂ) (affinePrefix f p R a z)‖ ^ 2)) := by
  change GermSpec.derivativeNorm (M := .sphere) (N := .sphere) (ratIterate f a) (affineChart p R z) = _
  rw [derivative_norm_in_charts (M := .sphere) (N := .sphere) (x := affineChart p R z)
      .finite .finite (iterate_holo f a) (mem_univ _) (finite_source_coe _) hfin]
  have he := congrArg (fun x : S => finiteChart x) (affine_image_eq f p hR a hfin)
  change affine p (R : ℂ) (affinePrefix f p R a z) =
    finiteChart (ratIterate f a (affineChart p R z)) at he
  change ‖deriv (finiteChart ∘ ratIterate f a ∘ sphereFinite) (affine p (R : ℂ) z)‖ *
      (1 + ‖finiteChart (ratIterate f a (affineChart p R z))‖ ^ 2)⁻¹ /
      (1 + ‖affine p (R : ℂ) z‖ ^ 2)⁻¹ = _
  rw [(affine_prefix_hasDeriv f a p hR z hder).deriv, ← he]
  simp only [div_eq_mul_inv, inv_inv]
  ring

private theorem density_ratio_error (x y : ℂ) {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hxy : ‖x - y‖ ≤ e * (1 + ‖y‖)) :
    |(1 + ‖x‖ ^ 2) / (1 + ‖y‖ ^ 2) - 1| ≤ 6 * e := by
  have hnorm : |‖x‖ - ‖y‖| ≤ e * (1 + ‖y‖) :=
    (abs_norm_sub_norm_le _ _).trans hxy
  have hsum : ‖x‖ + ‖y‖ ≤ 3 * (1 + ‖y‖) := by
    have h1 := (abs_le.mp hnorm).2
    have h2 := mul_le_mul_of_nonneg_right he' (show 0 ≤ 1 + ‖y‖ by positivity)
    linarith [norm_nonneg y]
  have hsq : (1 + ‖y‖) ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg (‖y‖ - 1)]
  have hd : 0 < 1 + ‖y‖ ^ 2 := by positivity
  rw [div_sub_one hd.ne', abs_div, abs_of_pos hd, div_le_iff₀ hd]
  rw [show 1 + ‖x‖ ^ 2 - (1 + ‖y‖ ^ 2) = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    _ ≤ (e * (1 + ‖y‖)) * (3 * (1 + ‖y‖)) :=
      mul_le_mul hnorm hsum (by positivity) (by positivity)
    _ = (3 * e) * (1 + ‖y‖) ^ 2 := by ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 3 * e by positivity)]

private theorem small_derivative_traps {F : ℂ → ℂ} {K r : ℝ}
    (hK : 1 ≤ K) (hr : 0 < r) (hr' : r < 1 / 2)
    (distort : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 2),
      ∀ v ∈ Metric.closedBall (0 : ℂ) (1 / 2),
        ‖F z - F v‖ ≤ K * ‖deriv F v‖ * ‖z - v‖)
    {v : ℂ} (hv : ‖v‖ < r / 4) (hFv : ‖F v‖ < r / 4)
    (hsmall : ‖deriv F v‖ < r / (4 * K)) :
    MapsTo F (Metric.closedBall 0 r) (disk 0 r) := by
  have hKp : 0 < K := by linarith
  have hd : K * ‖deriv F v‖ < r / 4 := by
    have := (lt_div_iff₀ (show 0 < 4 * K by positivity)).mp hsmall
    linarith
  intro z hz
  have hz' : ‖z‖ ≤ r := by simpa using hz
  have hnorm : ‖z - v‖ ≤ 1 := (norm_sub_le _ _).trans (by linarith)
  have h := distort z (by simpa using (show ‖z‖ ≤ 1/2 by linarith))
    v (by simpa using (show ‖v‖ ≤ 1/2 by linarith))
  change dist (F z) 0 < r
  rw [dist_zero_right]
  calc
    _ ≤ ‖F z - F v‖ + ‖F v‖ := norm_le_norm_sub_add _ _
    _ ≤ K * ‖deriv F v‖ + ‖F v‖ := add_le_add_left
      (h.trans (mul_le_of_le_one_right (by positivity) hnorm)) _
    _ < _ := by linarith

theorem affineReturnPrefixesAlong (l : Filter ℕ) : RtPrefixSpec.AffineReturnPrefixesOn l := by
  intro d f hd hi h hh p s R P M htop hR hs hconv
  have hvalid : ∀ᶠ n in l, ∀ a ≤ h n,
      (∀ z ∈ unitDisk, ratIterate f a (P n z) ∈ finiteChart.source) ∧
        UnivalentOn unitDisk (M n a) := by
    filter_upwards [hR] with n hn a ha
    obtain ⟨hfin, huniv⟩ :=
      iterateUnivalenceRadius_prefix_univalent f (h n) hd hi (hh n) (p n) hn a ha
    exact ⟨fun z hz => hfin (affine_mem_disk (p n) hn z hz),
      affine_coord_holomorphic_inj f (p n) hn a huniv⟩
  obtain ⟨c₀, hc₀⟩ := exists_finite_critical f hd
  let A : ℝ := 1 + ‖c₀‖
  have hA : 0 < A := by dsimp [A]; positivity
  have hbound (n : ℕ) : R n ≤ A * (1 + ‖p n‖) := calc
    _ ≤ dist (p n) c₀ :=
      iterateUnivalenceRadius_le_dist_critical f (h n) hd hi (hh n) (p n) c₀ hc₀
    _ ≤ ‖p n‖ + ‖c₀‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
    _ ≤ _ := by dsimp [A]; nlinarith [mul_nonneg (norm_nonneg c₀) (norm_nonneg (p n))]
  let S₀ := min s 1
  let r := min (S₀ / 4) (1 / (4 * A))
  have hr : 0 < r := lt_min (by dsimp [S₀]; positivity) (by positivity)
  have hrS : r < S₀ := (min_le_left ..).trans_lt (by dsimp [S₀]; linarith [lt_min hs zero_lt_one])
  have hrhalf : r < 1 / 2 := (min_le_left ..).trans_lt (by linarith [min_le_right s (1 : ℝ)])
  have hr1 : r < 1 := by linarith
  have hrs : r < s := hrS.trans_le (min_le_left ..)
  have hrA : A * (2*r) ≤ 1/2 := by
    have e := (le_div_iff₀ (show 0 < 4 * A by positivity)).mp (min_le_right (S₀ / 4) (1 / (4*A)))
    change r * (4*A) ≤ 1 at e
    nlinarith
  have hrsub : Metric.closedBall (0 : ℂ) r ⊆ disk 0 S₀ := Metric.closedBall_subset_ball hrS
  have hu : TendstoLocallyUniformlyOn (fun n => M n (h n)) id l (disk 0 S₀) :=
    hconv.mono (Metric.ball_subset_ball (min_le_left ..))
  have hder := hu.deriv (by
    filter_upwards [hvalid] with n hn z hz
    exact ((hn (h n) le_rfl).2.1.2 z (Metric.ball_subset_ball (min_le_right ..) hz)).differentiableWithinAt)
    (show IsOpen (disk (0 : ℂ) S₀) from Metric.isOpen_ball)
  have hvalε (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in l, ∀ z ∈ Metric.closedBall (0 : ℂ) r,
      ‖M n (h n) z - z‖ < ε := by
    have := (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mp hu
      _ hrsub (isCompact_closedBall _ _)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp this ε hε] with n hn z hz
    simpa only [dist_comm z, dist_eq_norm, id_eq] using hn z hz
  have hderε (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in l, ∀ z ∈ Metric.closedBall (0 : ℂ) r,
      ‖deriv (M n (h n)) z - 1‖ < ε := by
    have := (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mp hder
      _ hrsub (isCompact_closedBall _ _)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp this ε hε] with n hn z hz
    simpa only [Function.comp_apply, deriv_id, dist_comm (1 : ℂ), dist_eq_norm] using hn z hz
  have hmetric : TendstoUniformlyOn
      (fun n z => sphereSphericalDeriv (ratIterate f (h n)) (P n z))
        (fun _ => 1) l (Metric.closedBall 0 r) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    let e := min r (min (1 / (2 * A)) (ε / (48 * A)))
    have he : 0 < e := lt_min hr (lt_min (by positivity) (by positivity))
    have heA : 2 * A * e ≤ 1 := by
      have hle : e ≤ 1 / (2 * A) := (min_le_right ..).trans (min_le_left ..)
      have := (le_div_iff₀ (show 0 < 2*A by positivity)).mp hle
      rwa [mul_comm] at this
    have heε : 48 * A * e ≤ ε := by
      have hle : e ≤ ε / (48 * A) := (min_le_right ..).trans (min_le_right ..)
      have := (le_div_iff₀ (show 0 < 48*A by positivity)).mp hle
      rwa [mul_comm] at this
    filter_upwards [hR, hvalid, hvalε e he, hderε (min 1 (ε / 2)) (lt_min zero_lt_one (by positivity))]
      with n hn hv hvε hdε z hz
    have hz1 : z ∈ unitDisk := Metric.closedBall_subset_ball hr1 hz
    let x := affine (p n) (R n : ℂ) z
    let y := affine (p n) (R n : ℂ) (M n (h n) z)
    let D := ‖deriv (M n (h n)) z‖
    let G := (1 + ‖x‖ ^ 2) / (1 + ‖y‖ ^ 2)
    have hym : ‖M n (h n) z‖ ≤ 2 * r := by
      have hz' : ‖z‖ ≤ r := by simpa using hz
      have hh' := (hvε z hz).le.trans (min_le_left r _)
      linarith [norm_le_norm_sub_add (M n (h n) z) z]
    -- Control the physical displacement relative to the size of the target point.
    have hy : R n ≤ 2 * A * (1 + ‖y‖) := by
      have hp' : ‖p n‖ ≤ ‖y‖ + R n * (2*r) := by
        have en : p n = y - (R n : ℂ) * M n (h n) z := by dsimp [y, affine]; ring
        calc
          _ = ‖y - (R n : ℂ) * M n (h n) z‖ := congrArg norm en
          _ ≤ _ := by
            have H := norm_sub_le y ((R n : ℂ) * M n (h n) z)
            rw [norm_mul, norm_real_pos hn] at H
            exact H.trans (add_le_add_right (mul_le_mul_of_nonneg_left hym hn.le) _)
      have hd := mul_le_mul_of_nonneg_left hp' hA.le
      have he := mul_le_mul_of_nonneg_right hrA hn.le
      linarith [hbound n]
    have hxy : ‖x - y‖ ≤ (2 * A * e) * (1 + ‖y‖) := by
      have hv' := hvε z hz
      rw [← norm_sub_rev] at hv'
      dsimp [x, y]
      rw [affine_sub, norm_mul, norm_real_pos hn]
      calc
        _ ≤ R n * e := mul_le_mul_of_nonneg_left hv'.le hn.le
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hy he.le]
    have hg := density_ratio_error x y (show 0 ≤ 2*A*e by positivity) heA hxy
    have hD : |D - 1| < min 1 (ε / 2) := by
      have hh' := abs_norm_sub_norm_le (deriv (M n (h n)) z) (1 : ℂ)
      rw [norm_one] at hh'
      exact hh'.trans_lt (hdε z hz)
    have hD2 : D ≤ 2 := by linarith [(abs_lt.mp (hD.trans_le (min_le_left ..))).2]
    have hphys := affine_spherical_formula f (h n) (p n) hn z ((hv _ le_rfl).1 z hz1)
      (by
        obtain ⟨_, hu'⟩ := iterateUnivalenceRadius_prefix_univalent f (h n) hd hi (hh n) (p n) hn (h n) le_rfl
        exact hu'.1.2 _ (affine_mem_disk (p n) hn z hz1))
    change sphereSphericalDeriv (ratIterate f (h n)) (P n z) = D * G at hphys
    rw [hphys, Real.dist_eq, abs_sub_comm (1 : ℝ), show D * G - 1 = D * (G - 1) + (D - 1) by ring]
    calc
      _ ≤ |D * (G - 1)| + |D - 1| := abs_add_le _ _
      _ < ε := by
        rw [abs_mul, abs_of_nonneg (norm_nonneg _) ]
        have mulb := mul_le_mul hD2 hg (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
        linarith [hD.trans_le (min_le_right ..)]
  have hclear : ∀ᶠ n in l, ∀ C ∈ {C : Cycle f | IsAttractingCycle C}, ∀ x ∈ C.val,
      sphereSphericalDeriv (ratIterate f (h n)) x < 1 / 2 := by
    apply (attractingCycles_finite f hd).eventually_all.mpr
    intro C hC
    exact (cycle_is_finite C).eventually_all.mpr fun x hx =>
      ((cycle_point_decay hC hx).comp htop).eventually (gt_mem_nhds (by norm_num))
  have htrap : ∀ᶠ n in l, ∀ (a : ℕ) (b : ℂ) (u : ℝ), 0 < a → 0 < u →
      Metric.closedBall b u ⊆ Metric.closedBall 0 r →
      ¬ MapsTo (ratIterate f a) (P n '' Metric.closedBall b u) (P n '' disk b u) := by
    filter_upwards [hR, hclear, Metric.tendstoUniformlyOn_iff.mp hmetric (1/2) (by norm_num)]
      with n hn hc hm a b u ha hu hsub hmap
    obtain ⟨C, hC, z, hz, hzC⟩ := trap_yields_attracting f a ha (p n) (R n) hn b u hu hmap
    have e := hm z (hsub (Metric.ball_subset_closedBall hz))
    rw [Real.dist_eq] at e
    have hf := hc C hC (P n z) hzC
    linarith [(abs_lt.mp e).2, (abs_lt.mp e).1]
  obtain ⟨K, hK, hdist⟩ := koebeTwoPoint (1/2) (by norm_num) (by norm_num)
  let δ := r / 8
  let c := r / (4 * K)
  let C := K * (2 / c)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hδr : δ < r := by dsimp [δ]; linarith
  -- Koebe turns a small derivative into a trapped disk for either power.
  have hnear : ∀ᶠ n in l, ∀ (a : ℕ), 0 < a → a < h n →
      ∀ v ∈ disk 0 δ, M n a v ∈ disk 0 δ →
        c ≤ ‖deriv (M n a) v‖ ∧ ‖deriv (M n a) v‖ ≤ C ∧
        c ≤ ‖deriv (M n (h n - a)) (M n a v)‖ ∧
        ‖deriv (M n (h n - a)) (M n a v)‖ ≤ C ∧
        ‖M n a 0‖ ≤ ‖M n a v‖ + C * ‖v‖ := by
    filter_upwards [hR, hvalid, htrap, hvalε δ hδ, hderε 1 zero_lt_one]
      with n hn hv ht hm hd' a ha ha' v hvs hws
    have ha₀ : a ≤ h n := ha'.le
    let b := h n - a
    have hb₀ : b ≤ h n := Nat.sub_le ..
    have hb : 0 < b := Nat.sub_pos_of_lt ha'
    have hba : b + a = h n := Nat.sub_add_cancel ha₀
    let w := M n a v
    have hvr : v ∈ Metric.closedBall (0 : ℂ) r :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball hδr.le hvs)
    have hvn : ‖v‖ < δ := by simpa [DiskSpec.disk, dist_zero_right] using hvs
    have hwn : ‖w‖ < δ := by simpa [w, DiskSpec.disk, dist_zero_right] using hws
    have hz₁ : v ∈ unitDisk := Metric.closedBall_subset_ball hr1 hvr
    have hz₂ : w ∈ unitDisk := Metric.ball_subset_ball (hδr.trans hr1).le hws
    have hcomp : M n b w = M n (h n) v := by
      simpa only [hba] using affine_comp_at f (p n) hn a b ((hv a ha₀).1 v hz₁)
    have hwr : ‖M n b w‖ < r/4 := by
      rw [hcomp]
      have herr := hm v hvr
      linarith [norm_le_norm_sub_add (M n (h n) v) v, show δ = r / 8 from rfl]
    have hdisto (j : ℕ) (hj : j ≤ h n) (x : ℂ) (hx : ‖x‖ < r/4)
        (hy : ‖M n j x‖ < r/4) (hj' : 0 < j) : c ≤ ‖deriv (M n j) x‖ := by
      by_contra! hsmall
      have hmap := small_derivative_traps hK hr hrhalf
        (fun z hz v hv' => (hdist (M n j) 0 1 zero_lt_one (hv j hj).2
          z (by simpa using hz) v (by simpa using hv')).2.2.2) hx hy hsmall
      apply ht j 0 r hj' hr (subset_refl _)
      rintro _ ⟨z, hz, rfl⟩
      have hz' := Metric.closedBall_subset_ball hr1 hz
      exact ⟨M n j z, hmap hz, affine_image_eq f (p n) hn j ((hv j hj).1 z hz')⟩
    have hca := hdisto a ha₀ v (by linarith [show δ = r / 8 from rfl]) (by linarith [show δ = r / 8 from rfl]) ha
    have hcb := hdisto b hb₀ w (by linarith [show δ = r / 8 from rfl]) hwr hb
    have hprod := affine_prefix_deriv_mul f (p n) hn a b ((hv a ha₀).1) (hv a ha₀).2.1
      (hv b hb₀).2.1 hz₁ hz₂
    change deriv (M n (b + a)) v = deriv (M n b) w * deriv (M n a) v at hprod
    rw [hba] at hprod
    have hnp := congrArg norm hprod
    rw [norm_mul] at hnp
    have h2 : ‖deriv (M n b) w‖ * ‖deriv (M n a) v‖ ≤ 2 := by
      rw [← hnp]
      linarith [hd' v hvr, norm_le_norm_sub_add (deriv (M n (h n)) v) (1 : ℂ),
        norm_one (α := ℂ)]
    have hA' : ‖deriv (M n a) v‖ ≤ 2 / c := (le_div_iff₀ hc).mpr (by
      have := mul_le_mul_of_nonneg_right hcb (norm_nonneg (deriv (M n a) v))
      nlinarith)
    have hB' : ‖deriv (M n b) w‖ ≤ 2 / c := (le_div_iff₀ hc).mpr
      ((mul_le_mul_of_nonneg_left hca (norm_nonneg _)).trans h2)
    have hC' : 2 / c ≤ C := le_mul_of_one_le_left (by positivity) hK
    refine ⟨hca, hA'.trans hC', hcb, hB'.trans hC', ?_⟩
    have hsec := (hdist (M n a) 0 1 zero_lt_one (hv a ha₀).2 0
      (by simp) v (by simpa using (show ‖v‖ ≤ 1/2 by linarith))).2.2.2
    rw [zero_sub, norm_neg] at hsec
    calc
      _ ≤ ‖M n a 0 - M n a v‖ + ‖M n a v‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by
        have hc' : K * ‖deriv (M n a) v‖ * ‖v‖ ≤ C * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA' (by linarith)) (norm_nonneg v)
        linarith
  refine ⟨r, hr, hr1, hrs, hmetric, htrap, ⟨δ, c, C, hδ, hδr, hc, hnear⟩, ?_⟩
  · intro γ hγ
    have hC : 0 < C := mul_pos (by linarith) (by positivity)
    let η := min (δ / 4) (γ / (4 * (1 + C)))
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    have hηδ : η ≤ δ / 4 := min_le_left ..
    have hηγ : 4 * (1 + C) * η ≤ γ := by
      have := (le_div_iff₀ (show 0 < 4*(1+C) by positivity)).mp
        (min_le_right (δ / 4) (γ / (4*(1+C))))
      linarith
    refine ⟨η, hη, by linarith, ?_⟩
    filter_upwards [hR, hvalid, hnear, hvalε η hη] with n hn hv hn' hm t ht hth hsep
    refine ⟨ht, fun i j hij hjt => Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨_, ⟨v, hvη, rfl⟩, rfl⟩ ⟨_, ⟨w, hwη, rfl⟩, heq⟩
    have hvn : ‖v‖ < η := by simpa [DiskSpec.disk, dist_zero_right] using hvη
    have hwn : ‖w‖ < η := by simpa [DiskSpec.disk, dist_zero_right] using hwη
    have hvr : v ∈ Metric.closedBall (0 : ℂ) r := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith
    have hwr : w ∈ Metric.closedBall (0 : ℂ) r := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith
    let a := j - i
    have ha : 0 < a := Nat.sub_pos_of_lt hij
    have hat : a < t := (Nat.sub_le j i).trans_lt hjt
    have hah : a < h n := hat.trans_le hth
    have hu (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
        P n (M n (h n) z) = ratIterate f (h n) (P n z) :=
      affine_image_eq f (p n) hn (h n) ((hv _ le_rfl).1 z (Metric.closedBall_subset_ball hr1 hz))
    have hwsmall : ‖M n (h n) w‖ < 2 * η := by
      linarith [hm w hwr, norm_le_norm_sub_add (M n (h n) w) w]
    have hvsmall : ‖M n (h n) v‖ < 2 * η := by
      linarith [hm v hvr, norm_le_norm_sub_add (M n (h n) v) v]
    have hwδ : M n (h n) w ∈ disk 0 δ := by
      change dist (M n (h n) w) 0 < δ
      rw [dist_zero_right]
      linarith
    -- Apply the complementary iterate on the sphere so this step needs no intermediate chart.
    have he :=
      congrArg (ratIterate f (h n - i)) (show ratIterate f j (P n w) = ratIterate f i (P n v) from heq)
    rw [← iterate_apply_add, ← iterate_apply_add, Nat.sub_add_cancel (by omega : i ≤ h n),
      show h n - i + j = a + h n by dsimp [a]; omega, iterate_apply_add, ← hu w hwr, ← hu v hvr] at he
    have he' : M n a (M n (h n) w) = M n (h n) v := by
      apply affine_chart_inj (p n) hn
      rw [affine_image_eq f (p n) hn a
        ((hv a hah.le).1 _ (Metric.ball_subset_ball (hδr.trans hr1).le hwδ))]
      exact he
    have hvδ : M n a (M n (h n) w) ∈ disk 0 δ := by
      rw [he']
      change dist (M n (h n) v) 0 < δ
      rw [dist_zero_right]
      linarith
    have hb := (hn' a ha hah _ hwδ hvδ).2.2.2.2
    rw [he'] at hb
    have hmul := mul_le_mul_of_nonneg_left hwsmall.le hC.le
    linarith [hsep a ha hat]

theorem affineReturnPrefixes : RtPrefixSpec.affineReturnPrefixes_type :=
  affineReturnPrefixesAlong atTop

end YeChenII
