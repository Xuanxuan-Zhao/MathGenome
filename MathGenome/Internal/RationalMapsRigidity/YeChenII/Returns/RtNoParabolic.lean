import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtNoParabolic
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtLargest
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtTangent
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.TermPetal
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BasePeriodic
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Dynamics.PeriodicPts.Defs

noncomputable section

open Filter Set Metric Asymptotics Function
open scoped Topology

namespace YeChenII

open DiskSpec (S unitDisk finiteChart)
open CoefficientSpec (SphereRegularPatch)
open CyclesSpec
open RatdefsSpec (Rat)
open RtTangentSpec (centeredReturn HasTangentExpansion IsTangentReturn)
open RtShiftSpec
open DynSpec (HasExactPeriod forwardOrbit)

open private locUniform_iff from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtLargest
open private iterated_deriv_converges from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private cycle_is_finite from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract
open private centered_analytic centered_deriv finite_output_eq expansion_iff_factor
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtTangent

private theorem iteratedDeriv_power_factor {p : ℕ} {Q : ℂ → ℂ}
    (hQ : AnalyticAt ℂ Q 0) :
    iteratedDeriv p (fun z => z ^ p * Q z) 0 = (p.factorial : ℂ) * Q 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hQ.contDiffAt]
  simp only [iteratedDeriv_fun_pow_zero]
  rw [Finset.sum_eq_single p]
  · simp
  · intro k hk hkp
    simp [hkp]
  · simp

private theorem scaled_coefficient {d : ℕ} (f : Rat d) (a x s : ℂ)
    (hs : s ≠ 0) (h : ℕ) {e : ℕ} (he : 1 ≤ e) {c : ℂ}
    (hex : HasTangentExpansion (centeredReturn f a h) e c) :
    iteratedDeriv (e + 1) (RtShiftSpec.smallReturnAffineConjugate f h x s) ((a - x) / s) =
      ((e + 1).factorial : ℂ) * (c * s ^ e) := by
  obtain ⟨Q, hQ, hc, hF⟩ := (expansion_iff_factor _ _ _).mp hex
  let t := (a - x) / s
  have hst : x + s * t = a := by dsimp [t]; field_simp; ring
  let P : ℂ → ℂ := fun z => s ^ e * Q (s * z)
  have hP : AnalyticAt ℂ P 0 := by
    have hm : AnalyticAt ℂ (fun z : ℂ => s * z) 0 := by fun_prop
    exact analyticAt_const.mul (hQ.fun_comp_of_eq hm (mul_zero s))
  have heq : (fun z => RtShiftSpec.smallReturnAffineConjugate f h x s (t + z)) =ᶠ[𝓝 0]
      fun z => (t + z) + z ^ (e + 1) * P z := by
    have hm : Tendsto (fun z : ℂ => s * z) (𝓝 0) (𝓝 0) := by
      have h : ContinuousAt (fun z : ℂ => s * z) 0 := by fun_prop
      simpa [ContinuousAt] using h
    filter_upwards [hF.comp_tendsto hm] with z hz
    have harg : x + s * (t + z) = a + s * z := by rw [mul_add, ← add_assoc, hst]
    change (finiteChart (RatdefsSpec.ratIterate f h (DiskSpec.sphereFinite (x + s * (t + z)))) - x) / s = _
    rw [harg]
    change D12Complex.finiteCoordinate _ - a = s * z + (s * z) ^ (e + 1) * Q (s * z) at hz
    rw [show finiteChart (RatdefsSpec.ratIterate f h (DiskSpec.sphereFinite (a + s * z))) =
        a + (s * z + (s * z) ^ (e + 1) * Q (s * z)) by
      change D12Complex.finiteCoordinate _ = _
      linear_combination hz]
    dsimp [t, P]
    rw [mul_pow, pow_succ]
    field_simp
    ring
  have hp : iteratedDeriv (e + 1) (fun z : ℂ => t + z) 0 = 0 := by
    rw [iteratedDeriv_const_add (by omega)]
    simp [iteratedDeriv_fun_id, show e ≠ 0 by omega]
  have hleft : ContDiffAt ℂ (e + 1 : ℕ) (fun z : ℂ => t + z) 0 := by fun_prop
  have hright : ContDiffAt ℂ (e + 1 : ℕ) (fun z : ℂ => z ^ (e + 1) * P z) 0 := by
    exact (analyticAt_id.pow (e + 1) |>.mul hP).contDiffAt
  have h := heq.iteratedDeriv_eq (e + 1)
  rw [iteratedDeriv_comp_const_add, iteratedDeriv_fun_add hleft hright, hp, zero_add,
    iteratedDeriv_power_factor hP] at h
  simpa [t, P, hc, mul_comm c] using h

private theorem cycle_of_return {d : ℕ} {f : Rat d} {a : S} {h : ℕ}
    (hh : 0 < h) (hf : RatdefsSpec.ratIterate f h a = a) :
    ∃ (C : CyclesSpec.Cycle f) (b : ℕ), a ∈ C.val ∧ 0 < b ∧
      CyclesSpec.returnMultiplier f a h = CyclesSpec.cycleMultiplier C ^ b := by
  let p := minimalPeriod f.val a
  have hf' : IsPeriodicPt f.val h a := hf
  have hp : 0 < p := hf'.minimalPeriod_pos hh
  have hfp : IsPeriodicPt f.val p a := isPeriodicPt_minimalPeriod f.val a
  have hep : HasExactPeriod f a p :=
    ⟨hp, hfp, fun j hj hjp he => (IsPeriodicPt.minimalPeriod_le (f := f.val) hj he).not_gt hjp⟩
  let C : CyclesSpec.Cycle f := ⟨forwardOrbit f a, ⟨a, p, hep, rfl⟩⟩
  have ha : a ∈ C.val := ⟨0, rfl⟩
  obtain ⟨b, hb⟩ := isPeriodicPt_iff_minimalPeriod_dvd.mp hf'
  change h = p * b at hb
  have hb₀ : 0 < b := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hb
    omega
  refine ⟨C, b, ha, hb₀, ?_⟩
  rw [hb, multiplier_power f a p b hfp, multiplier_cycle C ha hep]

private theorem close_normalized_point {x a : ℂ} {r α : ℝ} (hr : 0 < r)
    (ha : ‖a - x‖ ≤ α * r) : ‖(a - x) / (r : ℂ)‖ ≤ α := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  exact (div_le_iff₀ hr).mpr ha

/-- If the initial point and `b * ‖z‖ ^ e` are small, the error in the
displacement of the `b`-fold tangent return is at most the prescribed
fraction of `b * ‖z‖ ^ (e + 1)`. -/
private theorem short_iterates {d : ℕ} (f : Rat d) (a : ℂ) (l e : ℕ) (c : ℂ)
    (ht : IsTangentReturn f a l)
    (hex : HasTangentExpansion (centeredReturn f a l) e c) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ (z : ℂ) (b : ℕ), z ≠ 0 → ‖z‖ < δ →
      (b : ℝ) * ‖z‖ ^ e < δ →
      ‖centeredReturn f a (l * b) z - z - (b : ℂ) * (z ^ (e + 1) * c)‖ ≤
        (b : ℝ) * ‖z‖ ^ (e + 1) * ε := by
  let T := centeredReturn f a l
  obtain ⟨Q, hQ, hc, hT⟩ := (expansion_iff_factor T e c).mp hex
  have hQc : ContinuousAt (fun w : ℂ × ℂ => Q w.2) (1, 0) := by
    have hh : ContinuousAt (Prod.snd : ℂ × ℂ → ℂ) ((1 : ℂ), (0 : ℂ)) :=
      continuous_snd.continuousAt
    exact ContinuousAt.comp (f := (Prod.snd : ℂ × ℂ → ℂ)) hQ.continuousAt hh
  have hcont : ContinuousAt (fun w : ℂ × ℂ => w.1 ^ (e + 1) * Q w.2) (1, 0) :=
    (continuous_fst.pow _).continuousAt.mul hQc
  have hv := (Metric.continuousAt_iff.mp hcont) ε hε
  obtain ⟨ρ, hρ, hclose⟩ := hv
  have hlocal := hT.and (finite_output_eq f a l ht.2.1)
  obtain ⟨σ, hσ, hσ'⟩ := Metric.eventually_nhds_iff.mp hlocal
  let M := ‖c‖ + ε
  have hM : 0 < M := by dsimp [M]; positivity
  let δ := min (σ / 2) (min (ρ / 2) (min (1 / M) (ρ / M)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, fun z b hz hzr hbr => ?_⟩
  let r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  have δσ : δ ≤ σ / 2 := min_le_left ..
  have δρ : δ ≤ ρ / 2 := (min_le_right ..).trans (min_le_left ..)
  have δM : δ ≤ 1 / M :=
    (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have δρM : δ ≤ ρ / M :=
    (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  let w (j : ℕ) := T^[j] z
  let v := z ^ (e + 1) * c
  have hnormv : ‖v‖ = r ^ (e + 1) * ‖c‖ := by simp [v, r, norm_pow]
  have horbit : ∀ j ≤ b,
      ‖w j - z - (j : ℂ) * v‖ ≤ (j : ℝ) * r ^ (e + 1) * ε ∧
      RatdefsSpec.ratIterate f (l * j) (DiskSpec.sphereFinite (a + z)) = DiskSpec.sphereFinite (a + w j) := by
    intro j
    induction j with
    | zero => intro _; simp [w]; rfl
    | succ j ih =>
      intro hjb
      obtain ⟨he, hf⟩ := ih (Nat.le_of_succ_le hjb)
      have hjr : (j : ℝ) * r ^ e < δ :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_of_succ_le hjb))
          (pow_nonneg hr.le _)).trans_lt hbr
      have hdist : ‖w j - z‖ ≤ (j : ℝ) * r ^ (e + 1) * M := by
        calc
          _ = ‖w j - z - (j : ℂ) * v + (j : ℂ) * v‖ := by rw [sub_add_cancel]
          _ ≤ ‖w j - z - (j : ℂ) * v‖ + ‖(j : ℂ) * v‖ := norm_add_le ..
          _ ≤ _ := by
            rw [norm_mul, Complex.norm_natCast, hnormv]
            apply (add_le_add_left he _).trans
            dsimp [M]
            exact le_of_eq (by ring)
      have hscaled (q : ℝ) (hq : δ ≤ q / M) : ‖w j - z‖ < q * r := by
        apply hdist.trans_lt
        rw [pow_succ]
        have ht := (lt_div_iff₀ hM).mp (hjr.trans_le hq)
        calc
          _ = ((j : ℝ) * r ^ e * M) * r := by ring
          _ < _ := mul_lt_mul_of_pos_right ht hr
      have hw : ‖w j‖ < 2 * r := calc
        _ = ‖w j - z + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖w j - z‖ + r := norm_add_le ..
        _ < _ := by simpa [two_mul] using add_lt_add_right (hscaled 1 δM) r
      have hwδ : ‖w j‖ < δ * 2 :=
        (by simpa [mul_comm] using hw.trans (mul_lt_mul_of_pos_left hzr zero_lt_two))
      have hwσ : dist (w j) 0 < σ :=
        dist_zero_right (w j) ▸ hwδ.trans_le ((le_div_iff₀ zero_lt_two).mp δσ)
      have hwρ : dist (w j) 0 < ρ :=
        dist_zero_right (w j) ▸ hwδ.trans_le ((le_div_iff₀ zero_lt_two).mp δρ)
      have hwratio : dist (w j / z) 1 < ρ := by
        rw [dist_eq_norm, show w j / z - 1 = (w j - z) / z by field_simp, norm_div]
        exact (div_lt_iff₀ hr).mpr (hscaled ρ δρM)
      have hstep' := hclose (x := (w j / z, w j))
        (show dist (w j / z, w j) (1, 0) < ρ by
          rw [Prod.dist_eq, max_lt_iff]; exact ⟨hwratio, hwρ⟩)
      have hstep : ‖T (w j) - w j - v‖ ≤ r ^ (e + 1) * ε := by
        rw [(hσ' hwσ).1, add_sub_cancel_left]
        have hwz : (w j / z) ^ (e + 1) * z ^ (e + 1) = w j ^ (e + 1) := by
          rw [← mul_pow, div_mul_cancel₀ _ hz]
        rw [← hwz]
        have heq : (w j / z) ^ (e + 1) * z ^ (e + 1) * Q (w j) - v =
            z ^ (e + 1) * ((w j / z) ^ (e + 1) * Q (w j) - c) := by dsimp [v]; ring
        rw [heq, norm_mul, norm_pow]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.le _)
        simpa [dist_eq_norm, hc] using hstep'.le
      have hws : w (j + 1) = T (w j) := iterate_succ_apply' T j z
      constructor
      · rw [hws, Nat.cast_succ, show T (w j) - z - ((j : ℂ) + 1) * v =
            (w j - z - (j : ℂ) * v) + (T (w j) - w j - v) by ring]
        apply (norm_add_le ..).trans
        rw [Nat.cast_succ]
        exact (add_le_add he hstep).trans (le_of_eq (by ring))
      · rw [Nat.mul_succ, Nat.add_comm, show RatdefsSpec.ratIterate f (l + l * j) =
          RatdefsSpec.ratIterate f l ∘ RatdefsSpec.ratIterate f (l * j) from iterate_add f.val l (l * j),
          Function.comp_apply, hf, hws]
        exact (hσ' hwσ).2
  obtain ⟨hb, hfb⟩ := horbit b le_rfl
  have hF : centeredReturn f a (l * b) z = w b := by
    unfold centeredReturn
    rw [hfb]
    change a + w b - a = w b
    ring
  rwa [hF]


private theorem shift_center_data {d : ℕ} {f : Rat d} {x ℓ : ℕ → ℂ}
    {h : ℕ → ℕ} {η : ℕ → ℝ} {v : ℂ} (hs : SmallReturnShift atTop f x ℓ h η v) :
    (fun n => centeredReturn f (x n) (h n) 0) =o[atTop] ℓ ∧
      ∀ᶠ n in atTop, centeredReturn f (x n) (h n) 0 ≠ 0 := by
  obtain ⟨_, hℓ, _, _, hη, hη₀, hv, hconv⟩ := hs
  have hq : Tendsto (fun n => centeredReturn f (x n) (h n) 0 / ℓ n / (η n : ℂ))
      atTop (𝓝 v) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hconv.2 {0} (isCompact_singleton) (subset_univ _) ε hε] with n hn
    have hz := hn 0 (mem_singleton 0)
    simp only [sub_zero] at hz
    convert hz using 2
    unfold centeredReturn RtShiftSpec.smallReturnAffineConjugate RtShiftSpec.smallReturnAffineChart
    simp only [mul_zero, add_zero]
    rfl
  have he : ∀ n, ℓ n ≠ 0 := fun n => norm_pos_iff.mp (hℓ n)
  have hηc : Tendsto (fun n => (η n : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hη₀
  constructor
  · apply (isLittleO_iff_tendsto (fun n h => (he n h).elim)).mpr
    convert hq.mul hηc using 1
    · funext n
      exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hη n).ne')).symm
    · simp
  · have hv₀ : v ≠ 0 := by intro h; simp [h] at hv
    filter_upwards [hq.eventually_ne hv₀] with n hn h
    exact hn (by simp [h])

private theorem regularPatch_subseq {μ : CoefficientSpec.SphereCoefficient univ}
    {P : ℕ → ℂ → S} {D : Set ℂ} {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hpatch : SphereRegularPatch atTop (fun _ => univ) P μ D) :
    SphereRegularPatch atTop (fun _ => univ) (P ∘ s) μ D := by
  obtain ⟨hD, hP, ν, hreg, hdom, hconv⟩ := hpatch
  refine ⟨hD, hs.eventually hP, ν, hreg, hdom, fun K hK hKD => ?_⟩
  obtain ⟨hi, he, ht⟩ := hconv K hK hKD
  exact ⟨hi, hs.eventually he, ht.comp hs⟩

private theorem moving_derivative_limit {H : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hH : ∀ᶠ n in atTop, DifferentiableOn ℂ (H n) unitDisk)
    (hg : DifferentiableOn ℂ g unitDisk) (hconv : _root_.TendstoLocallyUniformlyOn H g atTop unitDisk)
    (k : ℕ) {w : ℕ → ℂ} (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun n => iteratedDeriv k (H n) (w n)) atTop (𝓝 (iteratedDeriv k g 0)) := by
  have hU : IsOpen unitDisk := isOpen_ball
  have hK : closedBall (0 : ℂ) (1 / 2) ⊆ unitDisk :=
    closedBall_subset_ball (by norm_num)
  have ht := iterated_deriv_converges hU hH hconv k
  have hgu : ContinuousAt (iteratedDeriv k g) 0 := by
    rw [iteratedDeriv_eq_iterate]
    exact ((hg.analyticOnNhd hU 0 (mem_ball_self zero_lt_one)).iterated_deriv k).continuousAt
  have hl := Metric.tendsto_nhds.mp (hgu.tendsto.comp hw)
  have hm := (Metric.tendsto_nhds.mp hw (1 / 2) (by norm_num)).mono fun n hn =>
    mem_closedBall.mpr hn.le
  have huni := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp ht _ hK
    (isCompact_closedBall 0 _)
  apply Metric.tendsto_nhds.mpr
  intro E hE
  filter_upwards [hm, hl (E / 2) (half_pos hE),
    Metric.tendstoUniformlyOn_iff.mp huni (E / 2) (half_pos hE)] with n hn h1 h2
  have h3 := dist_triangle (iteratedDeriv k (H n) (w n)) (iteratedDeriv k g (w n))
    (iteratedDeriv k g 0)
  have h4 := h2 (w n) hn
  rw [dist_comm] at h4
  change dist (iteratedDeriv k g (w n)) (iteratedDeriv k g 0) < E / 2 at h1
  exact h3.trans_lt (by simpa using add_lt_add h4 h1)

private theorem near_fixed_multiplier {d : ℕ} (f : Rat d) (h : ℕ) (x a s : ℂ)
    (hs : s ≠ 0) (ha : RatdefsSpec.ratIterate f h (DiskSpec.sphereFinite a) = DiskSpec.sphereFinite a) :
    deriv (RtShiftSpec.smallReturnAffineConjugate f h x s) ((a - x) / s) =
      CyclesSpec.returnMultiplier f (DiskSpec.sphereFinite a) h := by
  let u := (a - x) / s
  have he : x + s * u = a := by dsimp [u]; field_simp; ring
  have heng : HasDerivAt (fun z : ℂ => x + s * z - a) s u := by
    simpa using (((hasDerivAt_id u).const_mul s).const_add x).sub_const a
  have hret : HasDerivAt (centeredReturn f a h)
      (CyclesSpec.returnMultiplier f (DiskSpec.sphereFinite a) h) 0 := by
    have hd := (centered_analytic f a h ha).differentiableAt.hasDerivAt
    convert hd using 1
    exact (centered_deriv f a h ha).symm
  have heq : x + s * u - a = 0 := sub_eq_zero.mpr he
  have hcomp := ((hret.comp_of_eq u heng heq.symm).add_const (a - x)).div_const s
  rw [mul_div_cancel_right₀ _ hs] at hcomp
  have hfun : (fun z => (centeredReturn f a h (x + s * z - a) + (a - x)) / s) =
      RtShiftSpec.smallReturnAffineConjugate f h x s := by
    funext z
    unfold centeredReturn RtShiftSpec.smallReturnAffineConjugate RtShiftSpec.smallReturnAffineChart
    congr 1
    change D12Complex.finiteCoordinate _ - a + (a - x) = D12Complex.finiteCoordinate _ - x
    rw [show a + (x + s * z - a) = x + s * z by ring]
    ring
  change HasDerivAt (fun z => (centeredReturn f a h (x + s * z - a) + (a - x)) / s)
    (CyclesSpec.returnMultiplier f (DiskSpec.sphereFinite a) h) u at hcomp
  rw [hfun] at hcomp
  exact hcomp.deriv

private theorem no_tangent_sequence {d : ℕ} {f : Rat d} (hd : 2 ≤ d)
    {μ : CoefficientSpec.SphereCoefficient univ} (hμ : FieldsSpec.NormalizedJuliaField hd f μ)
    {x ℓ : ℕ → ℂ} {h : ℕ → ℕ} {R α : ℕ → ℝ} {g : ℂ → ℂ} {a : ℂ}
    (hell : ∀ n, ℓ n ≠ 0) (hell₀ : Tendsto ℓ atTop (𝓝 0))
    {D : Set ℂ} (hD : 0 ∈ D)
    (hpatch : SphereRegularPatch atTop (fun _ => univ) (fun n u => DiskSpec.sphereFinite (x n + ℓ n * u)) μ D)
    (ha : ∀ n, IsTangentReturn f a (h n))
    (hR : ∀ᶠ n in atTop, 0 < R n)
    (hRbound : R =O[atTop] (fun _ => (1 : ℝ)))
    (hα : Tendsto α atTop (𝓝 0))
    (hnear : ∀ n, ‖a - x n‖ ≤ α n * R n)
    (hdisp : (fun n => centeredReturn f (x n) (h n) 0) =o[atTop] ℓ)
    (hdispne : ∀ᶠ n in atTop, centeredReturn f (x n) (h n) 0 ≠ 0)
    (hder : ∀ k, Tendsto (fun n => iteratedDeriv k
      (RtShiftSpec.smallReturnAffineConjugate f (h n) (x n) (R n : ℂ)) ((a - x n) / (R n : ℂ)))
      atTop (𝓝 (iteratedDeriv k g 0))) : False := by
  obtain ⟨p, hp, hl, htimes⟩ := tangent_return_times f a (h 0) (ha 0)
  let l := p * orderOf (CyclesSpec.returnMultiplier f (DiskSpec.sphereFinite a) p)
  change 0 < l at hl
  change ∀ n, IsTangentReturn f a n ↔ 0 < n ∧ l ∣ n at htimes
  have ht := (htimes l).2 ⟨hl, dvd_refl l⟩
  have hmin (k : ℕ) (hk : 0 < k) (hkl : k < l)
      (hf : RatdefsSpec.ratIterate f k (DiskSpec.sphereFinite a) = DiskSpec.sphereFinite a) :
      CyclesSpec.returnMultiplier f (DiskSpec.sphereFinite a) k ≠ 1 := by
    intro hm
    exact hkl.not_ge (Nat.le_of_dvd hk ((htimes k).1 ⟨hk, hf, hm⟩).2)
  choose b hb using fun n => ((htimes (h n)).1 (ha n)).2
  have hb₀ (n : ℕ) : 0 < b n := by
    by_contra! hn
    have he := hb n
    simp [Nat.eq_zero_of_le_zero hn] at he
    exact (ha n).1.ne' he
  obtain ⟨e, he, c, hc, hT⟩ := tangent_return_expansion f a l hd ht
  let w (n : ℕ) := x n - a
  let r (n : ℕ) := ‖w n‖
  have hrnear (n : ℕ) : r n ≤ α n * R n := by simpa [r, w, norm_sub_rev] using hnear n
  have hr : Tendsto r atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg (w n))
      (Eventually.of_forall hrnear)
    apply IsBigO.trans_tendsto _ hα
    simpa using (isBigO_refl α atTop).mul hRbound
  have hx : Tendsto x atTop (𝓝 a) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    simpa [dist_eq_norm, r, w] using (Metric.tendsto_nhds.mp hr) ε hε
  have hxne : ∀ᶠ n in atTop, w n ≠ 0 := by
    filter_upwards [hdispne] with n hn hw
    have heq : x n = a := sub_eq_zero.mp hw
    apply hn
    unfold centeredReturn
    rw [heq, add_zero, (ha n).2.1]
    change a - a = 0
    exact sub_self a
  have hpetal : ℓ =O[atTop] (fun n => w n ^ (e + 1)) := by
    apply TermPetal.transverse_scale hd f μ hμ a l hl ht.2.1 ht.2.2 hmin
      (centeredReturn f a l) e c (by omega) hc ?_ (finite_output_eq f a l ht.2.1)
      x ℓ hx hell hell₀ D hD hpatch
    refine ⟨centered_analytic f a l ht.2.1, ?_⟩
    simpa only [sub_add_eq_sub_sub] using hT.isBigO
  let M := ‖iteratedDeriv (e + 1) g 0‖ + 1
  let K := M / (((e + 1).factorial : ℝ) * ‖c‖)
  have hden : 0 < ((e + 1).factorial : ℝ) * ‖c‖ :=
    mul_pos (by exact_mod_cast Nat.factorial_pos (e + 1)) (norm_pos_iff.mpr hc)
  have hK : 0 ≤ K := div_nonneg (by dsimp [M]; positivity) hden.le
  have hcoef : ∀ᶠ n in atTop, (b n : ℝ) * R n ^ e ≤ K := by
    have hbound := (Metric.tendsto_nhds.mp (hder (e + 1))) 1 zero_lt_one
    filter_upwards [hbound, hR] with n hn hRn
    have heq := scaled_coefficient f a (x n) (R n : ℂ)
      (Complex.ofReal_ne_zero.mpr hRn.ne') (h n) he
      (hb n ▸ (tangent_return_power_expansion f a l e c ht he hc hT (b n) (hb₀ n)).1)
    have hm : ‖((e + 1).factorial : ℂ) * (((b n : ℂ) * c) * (R n : ℂ) ^ e)‖ ≤ M := by
      rw [← heq]
      rw [dist_eq_norm] at hn
      exact (norm_le_norm_sub_add _ (iteratedDeriv (e + 1) g 0)).trans
        ((add_le_add_left hn.le _).trans (le_of_eq (add_comm _ _)))
    simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hRn] at hm
    exact (le_div_iff₀ hden).2 (by calc
      _ = _ := by ring
      _ ≤ M := hm)
  have hbsmall : Tendsto (fun n => (b n : ℝ) * r n ^ e) atTop (𝓝 0) := by
    have hpw : Tendsto (fun n => K * α n ^ e) atTop (𝓝 0) := by
      simpa [zero_pow (show e ≠ 0 by omega)] using tendsto_const_nhds.mul (hα.pow e)
    refine squeeze_zero' (.of_forall fun n => mul_nonneg (by positivity) (pow_nonneg (norm_nonneg _) _))
      ?_ hpw
    filter_upwards [hcoef, hR] with n hn hRn
    have haα : 0 ≤ α n := nonneg_of_mul_nonneg_left
      ((norm_nonneg (w n)).trans (hrnear n)) hRn
    calc
      _ ≤ (b n : ℝ) * (α n * R n) ^ e :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hrnear n) _) (by positivity)
      _ = ((b n : ℝ) * R n ^ e) * α n ^ e := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hn (pow_nonneg haα _)
  have hc₀ : 0 < ‖c‖ / 2 := half_pos (norm_pos_iff.mpr hc)
  obtain ⟨δ, hδ, hshort⟩ := short_iterates f a l e c ht hT hc₀
  have hlower : (fun n => w n ^ (e + 1)) =O[atTop]
      (fun n => centeredReturn f (x n) (h n) 0) := by
    refine isBigO_iff.mpr ⟨(‖c‖ / 2)⁻¹, ?_⟩
    filter_upwards [hxne, hr.eventually (gt_mem_nhds hδ),
      hbsmall.eventually (gt_mem_nhds hδ)] with n hne hrn hbn
    have heq : centeredReturn f a (l * b n) (w n) - w n =
        centeredReturn f (x n) (h n) 0 := by
      unfold centeredReturn
      rw [← hb n, add_zero]
      have hw : a + w n = x n := by dsimp [w]; ring
      rw [hw]
      dsimp [w]
      ring
    have he := hshort (w n) (b n) hne hrn hbn
    rw [heq] at he
    have hb₁ : 1 ≤ (b n : ℝ) := by exact_mod_cast hb₀ n
    let Dn := centeredReturn f (x n) (h n) 0
    have ht := norm_sub_norm_le ((b n : ℂ) * (w n ^ (e + 1) * c)) Dn
    rw [norm_sub_rev, norm_mul, norm_mul, norm_pow, Complex.norm_natCast] at ht
    change (b n : ℝ) * (r n ^ (e + 1) * ‖c‖) - ‖Dn‖ ≤ _ at ht
    change ‖Dn - (b n : ℂ) * (w n ^ (e + 1) * c)‖ ≤ _ at he
    have hprod : (‖c‖ / 2) * r n ^ (e + 1) ≤ ‖Dn‖ := by
      have haux := mul_le_mul_of_nonneg_right hb₁
        (show 0 ≤ r n ^ (e + 1) * (‖c‖ / 2) by dsimp [r]; positivity)
      calc
        _ = 1 * (r n ^ (e + 1) * (‖c‖ / 2)) := by ring
        _ ≤ (b n : ℝ) * (r n ^ (e + 1) * (‖c‖ / 2)) := haux
        _ = (b n : ℝ) * (r n ^ (e + 1) * ‖c‖) - (b n : ℝ) * r n ^ (e + 1) * (‖c‖ / 2) := by ring
        _ ≤ ‖Dn‖ := sub_le_comm.mp (ht.trans he)
    rw [norm_pow, ← div_eq_inv_mul]
    exact (le_div_iff₀ hc₀).2 (by simpa [r, mul_comm] using hprod)
  have hbad := hpetal.trans_isLittleO (hlower.trans_isLittleO hdisp)
  exact (isLittleO_irrefl (Frequently.of_forall hell)) hbad

theorem nearCenterMultipliers : RtNoParabolicSpec.nearCenterMultipliers_type := by
  classical
  intro d f hd hi μ x ℓ h η v hh hμ hshift hpatch R H g hg hconv α hαpos hα
  obtain ⟨D, hD, hpatch⟩ := hpatch
  obtain ⟨_, hRbound, hRH, _, _⟩ := largestDiskScale f hd hi x ℓ h η v atTop hh hshift
  obtain ⟨hdisp, hdispne⟩ := shift_center_data hshift
  have hU : IsOpen unitDisk := isOpen_ball
  have hH : ∀ᶠ n in atTop, DifferentiableOn ℂ (H n) unitDisk :=
    hRH.mono fun n hn z hz => (hn.2.1.2 z hz).differentiableWithinAt
  have hg' : DifferentiableOn ℂ g unitDisk :=
    fun z hz => (hg.1.1.2 z hz).differentiableWithinAt
  have hconv' := ((locUniform_iff hU).mp hconv).2
  have hselected (a : ℂ) (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
      (hna : ∀ n, ‖a - x (s n)‖ ≤ α (s n) * R (s n)) (k : ℕ) :
      Tendsto (fun n => iteratedDeriv k (H (s n)) ((a - x (s n)) / (R (s n) : ℂ)))
        atTop (𝓝 (iteratedDeriv k g 0)) := by
    have hcomp : _root_.TendstoLocallyUniformlyOn (H ∘ s) g atTop unitDisk := by
      apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr
      intro K hKU hK
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      exact hs.eventually (Metric.tendstoUniformlyOn_iff.mp
        ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv' K hKU hK) ε hε)
    apply moving_derivative_limit (hs.eventually hH) hg' hcomp k
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hs.eventually hRH, (hα.comp hs).eventually (gt_mem_nhds hε)] with n hn hsmall
    rw [dist_zero_right]
    exact (close_normalized_point hn.1 (hna n)).trans_lt hsmall
  let Cset : Set (CyclesSpec.Cycle f) := {C | CyclesSpec.IsAttractingCycle C ∨ CyclesSpec.IsParabolicCycle C}
  let A : Set ℂ := D12Complex.finiteCoordinate '' (⋃ C ∈ Cset, C.val)
  have hA : A.Finite := ((attractingOrParabolicCycles_finite f hd).biUnion
    (fun C _ => cycle_is_finite C)).image _
  have hbad_mem (n : ℕ) (a : ℂ) (ha : RatdefsSpec.ratIterate f (h n) (DiskSpec.sphereFinite a) = DiskSpec.sphereFinite a)
      (hb : ‖CyclesSpec.returnMultiplier f (DiskSpec.sphereFinite a) (h n)‖ < 1 ∨
        CyclesSpec.returnMultiplier f (DiskSpec.sphereFinite a) (h n) = 1) : a ∈ A := by
    obtain ⟨C, k, haC, hk, heq⟩ := cycle_of_return (hh n) ha
    have hC : C ∈ Cset := by
      rcases hb with hb | hb
      · left
        rw [heq, norm_pow] at hb
        exact lt_of_not_ge fun hn => hb.not_ge (one_le_pow₀ hn)
      · right
        exact ⟨k, hk, heq ▸ hb⟩
    exact ⟨DiskSpec.sphereFinite a, mem_iUnion₂.mpr ⟨C, hC, haC⟩, rfl⟩
  let near (a : ℂ) (n : ℕ) := ‖a - x n‖ ≤ α n * R n
  let fixed (a : ℂ) (n : ℕ) := RatdefsSpec.ratIterate f (h n) (DiskSpec.sphereFinite a) = DiskSpec.sphereFinite a
  let retMult (a : ℂ) (n : ℕ) := CyclesSpec.returnMultiplier f (DiskSpec.sphereFinite a) (h n)
  have hnoAtt (a : ℂ) : ∀ᶠ n in atTop, near a n → fixed a n → 1 ≤ ‖retMult a n‖ := by
    by_contra hn
    have hf : ∃ᶠ n in atTop, near a n ∧ fixed a n ∧ ‖retMult a n‖ < 1 := by
      simpa only [not_imp, not_le] using not_eventually.mp hn
    choose s hge hb using frequently_atTop.mp hf
    have hs : Tendsto s atTop atTop := tendsto_atTop_mono hge tendsto_id
    let p := minimalPeriod f.val (DiskSpec.sphereFinite a)
    have hfp : IsPeriodicPt f.val p (DiskSpec.sphereFinite a) := isPeriodicPt_minimalPeriod f.val _
    have hmult (n : ℕ) :
        ∃ j : ℕ, 0 < j ∧ retMult a (s n) = CyclesSpec.returnMultiplier f (DiskSpec.sphereFinite a) p ^ j := by
      have hf : IsPeriodicPt f.val (h (s n)) (DiskSpec.sphereFinite a) := (hb n).2.1
      obtain ⟨j, hj⟩ := isPeriodicPt_iff_minimalPeriod_dvd.mp hf
      change h (s n) = p * j at hj
      have hj₀ : 0 < j := by
        by_contra! hn
        simp [Nat.eq_zero_of_le_zero hn] at hj
        have := hh (s n)
        omega
      refine ⟨j, hj₀, ?_⟩
      dsimp [retMult]
      rw [hj, multiplier_power f (DiskSpec.sphereFinite a) p j hfp]
    let q := ‖CyclesSpec.returnMultiplier f (DiskSpec.sphereFinite a) p‖
    have hq : q < 1 := by
      obtain ⟨j, hj, he⟩ := hmult 0
      have hb₀ := (hb 0).2.2
      rw [he, norm_pow] at hb₀
      exact lt_of_not_ge fun hn => hb₀.not_ge (one_le_pow₀ hn)
    have hder := hselected a s hs (fun n => (hb n).1) 1
    rw [iteratedDeriv_one, hg.2.2] at hder
    have hlim : Tendsto (fun n => retMult a (s n)) atTop (𝓝 1) := by
      apply hder.congr'
      filter_upwards [hs.eventually hRH] with n hn
      rw [iteratedDeriv_one]
      exact near_fixed_multiplier f (h (s n)) (x (s n)) a (R (s n) : ℂ)
        (Complex.ofReal_ne_zero.mpr hn.1.ne') (hb n).2.1
    have hlim' : Tendsto (fun n => ‖retMult a (s n)‖) atTop (𝓝 1) := by simpa using hlim.norm
    obtain ⟨n, hn⟩ := (hlim'.eventually (lt_mem_nhds hq)).exists
    obtain ⟨j, hj, he⟩ := hmult n
    rw [he, norm_pow] at hn
    exact hn.not_ge (pow_le_of_le_one (norm_nonneg _) hq.le (by omega))
  have hnoTan (a : ℂ) : ∀ᶠ n in atTop, near a n → fixed a n → retMult a n ≠ 1 := by
    by_contra hn
    have hf : ∃ᶠ n in atTop, near a n ∧ fixed a n ∧ retMult a n = 1 := by
      simpa only [not_imp, not_ne_iff] using not_eventually.mp hn
    choose s hge hb using frequently_atTop.mp hf
    have hs : Tendsto s atTop atTop := tendsto_atTop_mono hge tendsto_id
    apply no_tangent_sequence hd hμ (x := x ∘ s) (ℓ := ℓ ∘ s) (h := h ∘ s)
      (R := R ∘ s) (α := α ∘ s) (g := g) (a := a)
      (fun n => norm_pos_iff.mp (hshift.2.1 (s n)))
      ((tendsto_zero_iff_norm_tendsto_zero.mpr hshift.2.2.1).comp hs) hD
      (regularPatch_subseq hs hpatch)
      (fun n => ⟨hh (s n), (hb n).2⟩)
      (hs.eventually (hRH.mono fun n hn => hn.1)) (hRbound.2.comp_tendsto hs)
      (hα.comp hs) (fun n => (hb n).1) (hdisp.comp_tendsto hs) (hs.eventually hdispne)
      (hselected a s hs (fun n => (hb n).1))
  have hall : ∀ᶠ n in atTop, ∀ a ∈ A, near a n → fixed a n →
      1 ≤ ‖retMult a n‖ ∧ retMult a n ≠ 1 := hA.eventually_all.mpr fun a _ => by
    filter_upwards [hnoAtt a, hnoTan a] with n h1 h2 hn hf
    exact ⟨h1 hn hf, h2 hn hf⟩
  filter_upwards [hall] with n hn a ha hf
  by_contra hb
  have hb' : ‖retMult a n‖ < 1 ∨ retMult a n = 1 := by
    by_cases ht : retMult a n = 1
    · exact Or.inr ht
    · exact Or.inl (lt_of_not_ge fun hn => hb ⟨hn, ht⟩)
  have hon := hn a (hbad_mem n a hf hb') ha hf
  exact hb'.elim hon.1.not_gt hon.2

private theorem compact_exhaustion_on_open {U : Set ℂ} (hU : IsOpen U) :
    ∃ K : ℕ → Set ℂ, (∀ j, IsCompact (K j)) ∧ (∀ j, K j ⊆ U) ∧
      Monotone K ∧ ∀ L : Set ℂ, IsCompact L → L ⊆ U → ∃ j, L ⊆ K j := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let K := CompactExhaustion.choice U
  refine ⟨fun j => Subtype.val '' K j, fun j => (K.isCompact j).image continuous_subtype_val,
    fun j => by rintro _ ⟨z, _, rfl⟩; exact z.property, ?_, ?_⟩
  · exact fun i j hij => image_mono (K.subset hij)
  · intro L hL hLU
    have hi : Subtype.val '' ((Subtype.val : U → ℂ) ⁻¹' L) = L := by
      rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hLU]
    have hLc : IsCompact ((Subtype.val : U → ℂ) ⁻¹' L) :=
      by rwa [Subtype.isCompact_iff, hi]
    obtain ⟨j, hj⟩ := K.exists_superset_of_isCompact hLc
    exact ⟨j, hi ▸ image_mono hj⟩

private def selectionTolerance (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

private theorem selectionTolerance_pos (j : ℕ) : 0 < selectionTolerance j := by
  unfold selectionTolerance
  positivity

private theorem selectionTolerance_tendsto : Tendsto selectionTolerance atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem local_uniform_selection_tests {l : Filter ℕ} {U : Set ℂ}
    {dom : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hU : IsOpen U)
    (h : LimitSpec.TendstoLocallyUniformlyOn l dist dom F U g) :
    ∃ Q : ℕ → ℕ → Prop, (∀ j, ∀ᶠ n in l, Q j n) ∧
      ∀ s : ℕ → ℕ, (∀ j, Q j (s j)) →
        LimitSpec.TendstoLocallyUniformlyOn atTop dist (dom ∘ s) (F ∘ s) U g := by
  obtain ⟨K, hc, hKU, hm, hex⟩ := compact_exhaustion_on_open hU
  refine ⟨fun j n => K j ⊆ dom n ∧
    ∀ z ∈ K j, dist (F n z) (g z) < selectionTolerance j, ?_, ?_⟩
  · exact fun j => (h.1 _ (hc j) (hKU j)).and (h.2 _ (hc j) (hKU j) _ (selectionTolerance_pos j))
  intro s hs
  constructor
  · intro L hL hLU
    obtain ⟨j, hj⟩ := hex L hL hLU
    filter_upwards [eventually_ge_atTop j] with n hn
    exact hj.trans ((hm hn).trans (hs n).1)
  · intro L hL hLU ε hε
    obtain ⟨j, hj⟩ := hex L hL hLU
    filter_upwards [eventually_ge_atTop j, selectionTolerance_tendsto.eventually (gt_mem_nhds hε)]
      with n hn ht z hz
    exact ((hs n).2 z (hm hn (hj hz))).trans ht

open MeasureTheory in
private theorem regular_patch_selection_tests {l : Filter ℕ}
    {P : ℕ → ℂ → S} {μ : CoefficientSpec.SphereCoefficient univ} {D : Set ℂ}
    (h : SphereRegularPatch l (fun _ => univ) P μ D) :
    ∃ Q : ℕ → ℕ → Prop, (∀ j, ∀ᶠ n in l, Q j n) ∧
      ∀ s : ℕ → ℕ, (∀ j, Q j (s j)) → SphereRegularPatch atTop (fun _ => univ) (P ∘ s) μ D := by
  obtain ⟨hD, hP, ν, hreg, _, hconv⟩ := h
  have hDo : IsOpen D := by
    obtain ⟨c, r, _, rfl⟩ := hD
    exact isOpen_ball
  obtain ⟨K, hc, hKD, hm, hex⟩ := compact_exhaustion_on_open hDo
  let pull n := CoefficientSpec.planeSphereBeltramiPull (P n) μ
  let err n z := ‖pull n z - ν z‖
  refine ⟨fun j n =>
    (DiskSpec.PlaneSphereUnivalentOn univ (P n) ∧ MapsTo (P n) univ univ) ∧
    IntegrableOn (pull n) (K j) DiskSpec.planeArea ∧
    (∫ z in K j, err n z ∂DiskSpec.planeArea) < selectionTolerance j, ?_, ?_⟩
  · intro j
    obtain ⟨_, hi, ht⟩ := hconv _ (hc j) (hKD j)
    exact hP.and (hi.and (ht.eventually (gt_mem_nhds (selectionTolerance_pos j))))
  intro s hs
  refine ⟨hD, Eventually.of_forall fun n => (hs n).1, ν, hreg,
    fun L _ _ => Eventually.of_forall fun _ => subset_univ L, ?_⟩
  intro L hL hLD
  obtain ⟨j, hj⟩ := hex L hL hLD
  refine ⟨(hconv L hL hLD).1, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop j] with n hn
    exact (hs n).2.1.mono_set (hj.trans (hm hn))
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_ge_atTop j, selectionTolerance_tendsto.eventually (gt_mem_nhds hε)]
      with n hn ht
    change dist (∫ z in L, err (s n) z ∂DiskSpec.planeArea) 0 < ε
    have hi : IntegrableOn (err (s n)) (K n) DiskSpec.planeArea :=
      ((hs n).2.1.sub (hconv _ (hc n) (hKD n)).1).norm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg hL.measurableSet
      (fun z _ => norm_nonneg _))]
    exact (setIntegral_mono_set hi (Eventually.of_forall fun z => norm_nonneg _)
      (ae_of_all _ (hj.trans (hm hn)))).trans_lt ((hs n).2.2.trans ht)

private theorem tendsto_zero_of_selection_bound {u : ℕ → ℝ}
    (h : ∀ n, |u n| < selectionTolerance n) : Tendsto u atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [selectionTolerance_tendsto.eventually (gt_mem_nhds hε)] with n hn
  simpa only [Real.dist_eq, sub_zero] using (h n).trans hn

/-- A counterexample along the filter gives ordinary counterexamples with the
same shift, patch and normalized return limits. -/
theorem nearCenterMultipliersAlong : RtNoParabolicSpec.nearCenterMultipliersAlong_type := by
  classical
  intro l d f hd hi μ x ℓ h η v hh hμ hs hp R H g hg hH α hαpos hα
  by_contra hgood
  have hbad := not_eventually.mp hgood
  obtain ⟨D, hD, hp⟩ := hp
  obtain ⟨hx, hℓpos, hℓ, hhpos, hηpos, hη, hv, hshift⟩ := hs
  obtain ⟨Qshift, hQshift, shift_of⟩ := local_uniform_selection_tests isOpen_univ hshift
  obtain ⟨Qreturn, hQreturn, return_of⟩ := local_uniform_selection_tests isOpen_ball hH
  obtain ⟨Qpatch, hQpatch, patch_of⟩ := regular_patch_selection_tests hp
  obtain ⟨C, hC⟩ := isBigO_iff_isBigOWith.mp hx.2
  have htest (j : ℕ) : ∀ᶠ n in l, Qshift j n ∧ Qreturn j n ∧ Qpatch j n ∧
      ‖x n‖ ≤ C * ‖(1 : ℝ)‖ ∧
      |‖ℓ n‖| < selectionTolerance j ∧ |η n| < selectionTolerance j ∧
      |α n| < selectionTolerance j := by
    have hℓj := Metric.tendsto_nhds.mp hℓ _ (selectionTolerance_pos j)
    have hηj := Metric.tendsto_nhds.mp hη _ (selectionTolerance_pos j)
    have hαj := Metric.tendsto_nhds.mp hα _ (selectionTolerance_pos j)
    filter_upwards [hQshift j, hQreturn j, hQpatch j, hC.bound, hℓj, hηj, hαj]
      with n hs hr hp hx hℓ hη hα
    exact ⟨hs, hr, hp, hx, by simpa only [Real.dist_eq, sub_zero] using hℓ,
      by simpa only [Real.dist_eq, sub_zero] using hη,
      by simpa only [Real.dist_eq, sub_zero] using hα⟩
  choose s hbad_s hshift_s hreturn_s hpatch_s hx_s hℓ_s hη_s hα_s using
    fun j => (hbad.and_eventually (htest j)).exists
  have hsmall : SmallReturnShift atTop f (x ∘ s) (ℓ ∘ s) (h ∘ s) (η ∘ s) v := by
    exact ⟨⟨Eventually.of_forall fun _ => zero_lt_one,
      isBigO_iff.mpr ⟨C, Eventually.of_forall hx_s⟩⟩,
      fun n => hℓpos (s n), tendsto_zero_of_selection_bound hℓ_s,
      fun n => hhpos (s n), fun n => hηpos (s n), tendsto_zero_of_selection_bound hη_s,
      hv, shift_of s hshift_s⟩
  have hresult := nearCenterMultipliers (d := d) f hd hi μ (x ∘ s) (ℓ ∘ s)
    (h ∘ s) (η ∘ s) v (fun n => hh (s n)) hμ hsmall ⟨D, hD, patch_of s hpatch_s⟩
    g hg (return_of s hreturn_s) (α ∘ s) (fun n => hαpos (s n))
    (tendsto_zero_of_selection_bound hα_s)
  obtain ⟨j, hj⟩ := hresult.exists
  exact hbad_s j hj

end YeChenII
