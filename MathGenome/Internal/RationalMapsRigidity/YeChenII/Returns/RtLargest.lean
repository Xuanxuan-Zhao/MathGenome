import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtLargest
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtShift
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.UniRadius
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Limits
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Metrizable.ContinuousMap

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace YeChenII

open Filter Set Function Metric
open scoped Topology

open private finite_iterate_holomorphic radius_eq_sSup radius_admissible
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.UniRadius
open private injOn_of_derivative_close from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

private theorem locUniform_iff {l : Filter ℕ} {D : ℕ → Set ℂ} {U : Set ℂ}
    {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hU : IsOpen U) :
    LimitSpec.TendstoLocallyUniformlyOn l dist D F U g ↔
      LimitSpec.EventuallyContainsCompacts l D U ∧ _root_.TendstoLocallyUniformlyOn F g l U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  apply and_congr_right'
  constructor
  · intro h K hKU hK
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [h K hK hKU ε hε] with n hn z hz
    rw [dist_comm]
    exact hn z hz
  · intro h K hK hKU ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h K hKU hK) ε hε] with n hn z hz
    rw [dist_comm]
    exact hn z hz

private def affineIterate {d : ℕ} (f : Rat d) (h : ℕ) : ℂ → ℂ :=
  finiteChart ∘ ratIterate f h ∘ sphereFinite

private theorem affineReturn_deriv {d : ℕ} (f : Rat d) (h : ℕ) (x a z : ℂ)
    (ha : a ≠ 0) (hg : DifferentiableAt ℂ (affineIterate f h) (x + a * z)) :
    HasDerivAt (smallReturnAffineConjugate f h x a)
      (deriv (affineIterate f h) (x + a * z)) z := by
  have hT : HasDerivAt (fun u : ℂ => x + a * u) a z := by
    simpa using (((hasDerivAt_id z).const_mul a).const_add x)
  have hh := ((hg.hasDerivAt.comp z hT).sub_const x).div_const a
  rw [mul_div_cancel_right₀ _ ha] at hh
  exact hh

private theorem mem_affine_ball {x a z : ℂ} {r : ℝ} (ha : a ≠ 0)
    (hz : z ∈ disk 0 r) : x + a * z ∈ disk x (r * ‖a‖) := by
  change dist z 0 < r at hz
  rw [dist_zero_right] at hz
  change dist (x + a * z) x < _
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, mul_comm r]
  exact mul_lt_mul_of_pos_left hz (norm_pos_iff.mpr ha)

private theorem affine_preimage_mem {x a z : ℂ} {r : ℝ} (ha : a ≠ 0)
    (hz : z ∈ disk x (r * ‖a‖)) : (z - x) / a ∈ disk 0 r := by
  change dist z x < _ at hz
  rw [dist_eq_norm] at hz
  change dist ((z - x) / a) 0 < r
  rw [dist_zero_right, norm_div]
  exact (div_lt_iff₀ (norm_pos_iff.mpr ha)).mpr hz

private theorem affine_cancel (x a z : ℂ) (ha : a ≠ 0) :
    x + a * ((z - x) / a) = z := by
  field_simp
  ring

private theorem shift_univalent {d : ℕ} {l : Filter ℕ} {f : Rat d}
    {x ℓ : ℕ → ℂ} {h : ℕ → ℕ} {η : ℕ → ℝ} {v : ℂ}
    (hs : SmallReturnShift l f x ℓ h η v) :
    _root_.TendstoLocallyUniformlyOn
        (fun n => deriv (smallReturnAffineConjugate f (h n) (x n) (ℓ n))) (fun _ => 1) l univ ∧
      Tendsto (fun n => smallReturnAffineConjugate f (h n) (x n) (ℓ n) 0) l (𝓝 0) ∧
      ∀ r : ℝ, 0 < r →
        ∀ᶠ n in l, r * ‖ℓ n‖ ∈ iterateUnivalenceRadii f (h n) (x n) := by
  obtain ⟨_, hℓ, _, _, hη, hηlim, _, hconv⟩ := hs
  let B n := smallReturnAffineConjugate f (h n) (x n) (ℓ n)
  let Q (n : ℕ) (z : ℂ) := (B n z - z) / (η n : ℂ)
  have hℓne n : ℓ n ≠ 0 := norm_pos_iff.mp (hℓ n)
  have hηne n : (η n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hη n).ne'
  obtain ⟨hdom, hQ⟩ := (locUniform_iff isOpen_univ).mp hconv
  have hD (r : ℝ) : ∀ᶠ n in l, MapsTo (ratIterate f (h n) ∘ sphereFinite)
      (disk (x n) (r * ‖ℓ n‖)) finiteChart.source := by
    filter_upwards [hdom (closedBall 0 r) (isCompact_closedBall _ _) (subset_univ _)] with n hn z hz
    have hz' := affine_preimage_mem (hℓne n) hz
    have hh := (hn (ball_subset_closedBall hz')).2
    rw [RtShiftSpec.smallReturnAffineChart, affine_cancel _ _ _ (hℓne n)] at hh
    exact hh
  have hBhol (r : ℝ) : ∀ᶠ n in l, ∀ z ∈ disk 0 r,
      HasDerivAt (B n) (deriv (affineIterate f (h n)) (x n + ℓ n * z)) z := by
    filter_upwards [hD r] with n hn z hz
    apply affineReturn_deriv _ _ _ _ _ (hℓne n)
    exact (finite_iterate_holomorphic f (h n) isOpen_ball hn).2 _
      (mem_affine_ball (hℓne n) hz)
  have hηc : Tendsto (fun n => (η n : ℂ)) l (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hηlim)
  have hηu : _root_.TendstoLocallyUniformlyOn (fun n (_ : ℂ) => (η n : ℂ))
      (fun _ => 0) l univ := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr
    intro K _ _
    exact hηc.tendstoUniformlyOn_const K
  have hcalc (n : ℕ) (z : ℂ) : (η n : ℂ) * Q n z + z = B n z := by
    dsimp [Q]
    rw [mul_comm, div_mul_cancel₀ _ (hηne n), sub_add_cancel]
  have hB : _root_.TendstoLocallyUniformlyOn B id l univ := by
    have hm := hηu.mul₀ hQ continuousOn_const continuousOn_const
    have hid : TendstoUniformlyOn (fun _ : ℕ => (id : ℂ → ℂ)) id l univ := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      exact Eventually.of_forall fun _ z _ => by simpa using hε
    refine (hm.add hid.tendstoLocallyUniformlyOn).congr_right (fun z _ => ?_) |>.congr
      (fun n z _ => ?_)
    · change 0 * v + z = z
      rw [zero_mul, zero_add]
    · exact hcalc n z
  have hder (r : ℝ) : _root_.TendstoLocallyUniformlyOn (fun n => deriv (B n)) (fun _ => 1) l
      (disk 0 r) := by
    have hm := hB.mono (subset_univ (disk 0 r))
    have hh : ∀ᶠ n in l, DifferentiableOn ℂ (B n) (disk 0 r) :=
      (hBhol r).mono fun n hn z hz => (hn z hz).differentiableAt.differentiableWithinAt
    exact (hm.deriv hh isOpen_ball).congr_right (fun z _ => deriv_id z)
  refine ⟨?_, hB.tendsto_at (mem_univ 0), ?_⟩
  · apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr
    intro K _ hK
    obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : ℂ)
    exact (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp (hder r) K hr hK
  · intro r hr
    have hc : ∀ᶠ n in l, ∀ z ∈ closedBall (0 : ℂ) r, dist (1 : ℂ) (deriv (B n) z) < 1 / 2 :=
      Metric.tendstoUniformlyOn_iff.mp
        ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp (hder (r + 1))
          (closedBall 0 r) (closedBall_subset_ball (by linarith)) (isCompact_closedBall _ _)) (1 / 2) (by norm_num)
    filter_upwards [hD r, hBhol r, hc] with n hdn hbn hcn
    have hinj := injOn_of_derivative_close (g := B n) (B := disk 0 r) (A := 1)
      (convex_ball _ _) one_ne_zero
      (fun z hz => (hbn z hz).differentiableAt) (fun z hz => by
        simpa only [dist_comm (1 : ℂ), dist_eq_norm, norm_one] using
          (hcn z (ball_subset_closedBall hz)).le)
    refine ⟨mul_pos hr (hℓ n), hdn, finite_iterate_holomorphic f _ isOpen_ball hdn, ?_⟩
    intro z hz w hw he
    have hh := hinj (affine_preimage_mem (hℓne n) hz) (affine_preimage_mem (hℓne n) hw) (by
      change (affineIterate f (h n) (x n + ℓ n * ((z - x n) / ℓ n)) - x n) / ℓ n =
        (affineIterate f (h n) (x n + ℓ n * ((w - x n) / ℓ n)) - x n) / ℓ n
      rw [affine_cancel _ _ _ (hℓne n), affine_cancel _ _ _ (hℓne n)]
      exact congrArg (fun t : ℂ => (t - x n) / ℓ n) he)
    simpa only [affine_cancel _ _ _ (hℓne n)] using congrArg (fun t => x n + ℓ n * t) hh

private theorem largestDisk_univalent {d : ℕ} (f : Rat d) (h : ℕ) (hd : 2 ≤ d)
    (hi : sphereInfty ∈ criticalSet univ f.val) (hh : 1 ≤ h) (x : ℂ)
    (hp : 0 < iterateUnivalenceRadius f h hd hi hh x) :
    UnivalentOn unitDisk (largestDiskReturn f h hd hi hh x) ∧
      unitDisk ⊆ smallReturnAffineDomain f h x (iterateUnivalenceRadius f h hd hi hh x : ℂ) ∧
      deriv (largestDiskReturn f h hd hi hh x) 0 = deriv (affineIterate f h) x := by
  let R := iterateUnivalenceRadius f h hd hi hh x
  have hR : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  obtain ⟨_, hfin, hhol, hinj⟩ := radius_admissible f h hd hi hh x hp
  have hm {z : ℂ} (hz : z ∈ unitDisk) : x + (R : ℂ) * z ∈ disk x R := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < R from hp), one_mul] using
      mem_affine_ball (x := x) hR hz
  have hder {z : ℂ} (hz : z ∈ unitDisk) := affineReturn_deriv f h x (R : ℂ) z hR
    (hhol.2 _ (hm hz))
  refine ⟨⟨⟨isOpen_ball, fun z hz => (hder hz).differentiableAt⟩, ?_⟩,
    fun z hz => ⟨hR, hfin (hm hz)⟩, ?_⟩
  · intro z hz w hw he
    have hzw := hinj (hm hz) (hm hw)
      (sub_left_injective ((div_left_inj' hR).mp he))
    exact mul_left_cancel₀ hR (add_left_cancel hzw)
  · change deriv (smallReturnAffineConjugate f h x (R : ℂ)) 0 = _
    simpa only [mul_zero, add_zero] using (hder (mem_ball_self zero_lt_one)).deriv

variable {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
  (hi : sphereInfty ∈ criticalSet univ f.val)
  (x ℓ : ℕ → ℂ) (h : ℕ → ℕ) (η : ℕ → ℝ) (v : ℂ)

local notation "R[" hh "]" => fun n => iterateUnivalenceRadius f (h n) hd hi (hh n) (x n)
local notation "H[" hh "]" => fun n => largestDiskReturn f (h n) hd hi (hh n) (x n)

private theorem largestDiskScaleProof : RtLargestSpec.largestDiskScaleProp f hd hi x ℓ h η v := by
  intro l hh hs
  obtain ⟨hder, hcenter, hrad⟩ := shift_univalent hs
  have hpos (n : ℕ) : 0 < ‖ℓ n‖ := hs.2.1 n
  have hlo : Tendsto (fun n => R[hh] n / ‖ℓ n‖) l atTop := by
    apply Filter.tendsto_atTop.mpr
    intro M
    filter_upwards [hrad (max (1 : ℝ) M) (lt_of_lt_of_le zero_lt_one (le_max_left ..))] with n hn
    have hb := le_csSup (iterateUnivalenceRadii_bddAbove f (h n) hd (hh n) (x n)) hn
    change max 1 M * ‖ℓ n‖ ≤ sSup (iterateUnivalenceRadii f (h n) (x n)) at hb
    rw [← radius_eq_sSup f (h n) hd hi (hh n) (x n)] at hb
    exact (le_max_right 1 M).trans ((le_div_iff₀ (hpos n)).mpr hb)
  have hR : ∀ᶠ n in l, ‖ℓ n‖ ≤ R[hh] n := by
    filter_upwards [Filter.tendsto_atTop.mp hlo 1] with n hn
    simpa only [one_mul] using (le_div_iff₀ (hpos n)).mp hn
  have hb : LimitSpec.ScaleIsBigO l R[hh] (fun _ => 1) := by
    obtain ⟨c, hc⟩ := exists_finite_critical f hd
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hs.1.2
    refine ⟨Eventually.of_forall fun _ => zero_lt_one, Asymptotics.isBigO_iff.mpr ⟨C + ‖c‖, ?_⟩⟩
    filter_upwards [hC] with n hn
    have hRn := iterateUnivalenceRadius_nonneg f (h n) hd hi (hh n) (x n)
    have hRn' : 0 ≤ R[hh] n := hRn
    rw [Real.norm_eq_abs, abs_of_nonneg hRn', norm_one, mul_one]
    rw [norm_one, mul_one] at hn
    exact (iterateUnivalenceRadius_le_dist_critical f _ hd hi (hh n) _ c hc).trans
      (by rw [dist_eq_norm]; exact (norm_sub_le _ _).trans (add_le_add_left hn _))
  refine ⟨hlo, hb, hR.mono (fun n hn => ⟨(hpos n).trans_le hn,
    (largestDisk_univalent f _ hd hi (hh n) _ ((hpos n).trans_le hn)).1⟩), ?_, ?_⟩
  · have ht : Tendsto (fun n => ℓ n / (R[hh] n : ℂ)) l (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hinv := tendsto_inv_atTop_zero.comp hlo
      refine hinv.congr' ?_
      filter_upwards [hR] with n hn
      change (R[hh] n / ‖ℓ n‖)⁻¹ = ‖ℓ n / (R[hh] n : ℂ)‖
      rw [inv_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ((hpos n).trans_le hn)]
    have hv := hcenter.mul ht
    simpa only [zero_mul] using hv.congr' (Eventually.of_forall fun n => by
      change ((affineIterate f (h n) (x n + ℓ n * 0) - x n) / ℓ n) *
        (ℓ n / (R[hh] n : ℂ)) = (affineIterate f (h n) (x n + (R[hh] n : ℂ) * 0) - x n) /
          (R[hh] n : ℂ)
      rw [mul_zero, add_zero, mul_zero, add_zero, ← mul_div_assoc,
        div_mul_cancel₀ _ (norm_pos_iff.mp (hpos n))])
  · have ht := hder.tendsto_at (mem_univ (0 : ℂ))
    refine ht.congr' ?_
    filter_upwards [hR, hrad 1 zero_lt_one] with n hn hsmall
    rw [(largestDisk_univalent f _ hd hi (hh n) _ ((hpos n).trans_le hn)).2.2]
    have hg : DifferentiableAt ℂ (affineIterate f (h n)) (x n + ℓ n * 0) := by
      rw [mul_zero, add_zero]
      exact hsmall.2.2.1.2 _ (mem_ball_self hsmall.1)
    simpa only [mul_zero, add_zero] using
      (affineReturn_deriv f _ _ _ 0 (norm_pos_iff.mp (hpos n)) hg).deriv


open private normalized_affine from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe

private theorem normalized_return {l : Filter ℕ} {F : ℕ → ℂ → ℂ}
    (hF : ∀ᶠ n in l, UnivalentOn unitDisk (F n)) :
    ∃ G : ℕ → ℂ → ℂ, (∀ n, NormalizedUnivalent (G n)) ∧
      ∀ᶠ n in l, ∀ z, F n z = deriv (F n) 0 * G n z + F n 0 := by
  classical
  have hid : NormalizedUnivalent id :=
    ⟨⟨⟨isOpen_ball, fun z _ => differentiableAt_id⟩, injective_id.injOn⟩, rfl, deriv_id 0⟩
  let G n := if UnivalentOn unitDisk (F n) then
    fun z => (F n z - F n 0) / deriv (F n) 0 else id
  refine ⟨G, fun n => ?_, ?_⟩
  · by_cases hn : UnivalentOn unitDisk (F n)
    · simpa only [G, ite_eq_left hn, Complex.ofReal_one, one_mul, zero_add] using
        (normalized_affine (a := 0) (R := 1) zero_lt_one hn).1
    · simpa only [G, ite_eq_right hn] using hid
  · filter_upwards [hF] with n hn z
    have hne : deriv (F n) 0 ≠ 0 :=
      D12Complex.Ch20.PunctureCompletion.deriv_ne_zero_of_injOn
        hn.1 hn.2 (mem_ball_self zero_lt_one)
    rw [show G n z = (F n z - F n 0) / deriv (F n) 0 by simp [G, hn]]
    field_simp
    ring

private theorem denormalize_limit {l : Filter ℕ} {F G : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hg : NormalizedUnivalent g) (hG : _root_.TendstoLocallyUniformlyOn G g l unitDisk)
    (hEq : ∀ᶠ n in l, ∀ z, F n z = deriv (F n) 0 * G n z + F n 0)
    (hzero : Tendsto (fun n => F n 0) l (𝓝 0))
    (hone : Tendsto (fun n => deriv (F n) 0) l (𝓝 1)) :
    _root_.TendstoLocallyUniformlyOn F g l unitDisk := by
  have hconst {a : ℕ → ℂ} {c : ℂ} (ha : Tendsto a l (𝓝 c)) :
      _root_.TendstoLocallyUniformlyOn (fun n (_ : ℂ) => a n) (fun _ => c) l unitDisk :=
    (ha.tendstoUniformlyOn_const unitDisk).tendstoLocallyUniformlyOn
  have hm := (hconst hone).mul₀ hG continuousOn_const
    (fun z hz => ((hg.1.1.2 z hz).continuousAt).continuousWithinAt)
  have ha := hm.add (hconst hzero)
  have hb : _root_.TendstoLocallyUniformlyOn
      (fun n z => deriv (F n) 0 * G n z + F n 0) g l unitDisk := by
    refine ha.congr_right (fun z _ => ?_)
    change 1 * g z + 0 = g z
    rw [one_mul, add_zero]
  exact hb.congr_inseparable (hEq.mono fun n hn z _ => Inseparable.of_eq (hn z).symm)

private def restrictNormalized (g : ℂ → ℂ) (hg : NormalizedUnivalent g) : C(unitDisk, ℂ) :=
  ⟨fun z => g z, continuous_iff_continuousAt.mpr fun z =>
    (hg.1.1.2 z z.2).continuousAt.comp continuous_subtype_val.continuousAt⟩

private theorem normalized_restrictions_compact :
    IsCompact {G : C(unitDisk, ℂ) | ∃ g : ℂ → ℂ, ∃ hg : NormalizedUnivalent g,
      G = restrictNormalized g hg} := by
  classical
  let : LocallyCompactSpace unitDisk := (isOpen_ball : IsOpen unitDisk).locallyCompactSpace
  apply IsSeqCompact.isCompact
  intro G hG
  choose g hg heq using hG
  obtain ⟨s, φ, hs, hφ, hconv⟩ := koebeCompactness g hg
  refine ⟨restrictNormalized φ hφ, ⟨φ, hφ, rfl⟩, s, hs, ?_⟩
  apply ContinuousMap.tendsto_of_tendstoLocallyUniformly
  have hsub := tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.mp hconv
  change TendstoLocallyUniformly (fun n (z : unitDisk) => g (s n) z) (restrictNormalized φ hφ) atTop at hsub
  refine hsub.congr (fun n z => ?_)
  change g (s n) z = G (s n) z
  rw [heq (s n)]
  rfl


private theorem largestDiskSubsequenceProof : RtLargestSpec.largestDiskSubsequenceProp f hd hi x ℓ h η v := by
  intro hh hs
  obtain ⟨_, _, hU, hzero, hone⟩ := largestDiskScaleProof f hd hi x ℓ h η v atTop hh hs
  obtain ⟨G, hG, hEq⟩ := normalized_return (hU.mono fun _ hn => hn.2)
  obtain ⟨s, g, hmono, hg, hlim⟩ := koebeCompactness G hG
  refine ⟨s, g, hmono, hg, (locUniform_iff isOpen_ball).mpr ⟨?_, ?_⟩⟩
  · intro K _ hK
    filter_upwards [hmono.tendsto_atTop.eventually hU] with n hn
    exact hK.trans (largestDisk_univalent f _ hd hi (hh (s n)) _ hn.1).2.1
  · exact denormalize_limit hg hlim (hmono.tendsto_atTop.eventually hEq)
      (hzero.comp hmono.tendsto_atTop) (hone.comp hmono.tendsto_atTop)

private theorem largestDiskUltralimitProof : RtLargestSpec.largestDiskUltralimitProp f hd hi x ℓ h η v := by
  intro u hh hs
  obtain ⟨_, _, hU, hzero, hone⟩ := largestDiskScaleProof f hd hi x ℓ h η v _ hh hs
  obtain ⟨G, hG, hEq⟩ := normalized_return (hU.mono fun _ hn => hn.2)
  obtain ⟨g', ⟨g, hg, rfl⟩, hlim⟩ := compactUltralimit u.val _
    (fun n => restrictNormalized (G n) (hG n)) normalized_restrictions_compact
    (Eventually.of_forall fun n => ⟨G n, hG n, rfl⟩)
  refine ⟨g, hg, (locUniform_iff isOpen_ball).mpr ⟨?_, ?_⟩⟩
  · intro K _ hK
    filter_upwards [hU] with n hn
    exact hK.trans (largestDisk_univalent f _ hd hi (hh n) _ hn.1).2.1
  · let : LocallyCompactSpace unitDisk := (isOpen_ball : IsOpen unitDisk).locallyCompactSpace
    apply denormalize_limit hg _ hEq hzero hone
    exact tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.mpr
      (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim)

open private iterate_holomorphic iterate_nonconstant from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.UniRadius
open private rat_identity from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
open GermSpec

private theorem ratIterate_continuous (f : Rat d) (k : ℕ) :
    Continuous (ratIterate f k) := by
  exact continuous_iff_continuousAt.mpr fun z =>
    ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ
      (ratIterate f k)).mp (iterate_holomorphic f k)).2 z (mem_univ z) |>.1

private theorem largestDiskIdentityTimeProof :
    RtLargestSpec.largestDiskIdentityTimeProp f hd hi x ℓ h η v := by
  intro l hh hs hlim
  by_contra hn
  obtain ⟨u, hul, hbad⟩ : ∃ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ l ∧
      ¬ Tendsto h (u : Filter ℕ) atTop := by
    by_contra! hcontra
    exact hn ((tendsto_iff_ultrafilter h l atTop).mpr hcontra)
  let L : Filter ℕ := u
  have : L.NeBot := u.neBot
  have hb : ∃ m : ℕ, ∀ᶠ n in L, h n < m := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ¬ ∀ᶠ n in L, m ≤ h n := by
      by_contra! hc
      exact hbad (Filter.tendsto_atTop.mpr hc)
    exact ⟨m, (u.em fun n => m ≤ h n).resolve_left hm |>.mono fun _ hn => lt_of_not_ge hn⟩
  obtain ⟨m, hm⟩ := hb
  obtain ⟨k, _, hk⟩ := (u.eventually_exists_mem_iff (is := Iio m)
      (P := fun k n => h n = k) (finite_lt_nat m)).mp (hm.mono fun n hn => ⟨h n, hn, rfl⟩)
  obtain ⟨n₀, hn₀⟩ := hk.exists
  have hkpos : 1 ≤ k := hn₀ ▸ hh n₀
  obtain ⟨_, hBound, hU, _, hone⟩ := largestDiskScaleProof f hd hi x ℓ h η v l hh hs
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hs.1.2
  obtain ⟨a, _, ha⟩ := compactUltralimit u (closedBall (0 : ℂ) C) x (isCompact_closedBall _ _)
    ((hC.filter_mono hul).mono fun n hn => by simpa only [mem_closedBall, dist_zero_right, norm_one, mul_one] using hn)
  obtain ⟨M, hM⟩ := Asymptotics.isBigO_iff.mp hBound.2
  obtain ⟨r, _, hr⟩ := compactUltralimit u (closedBall (0 : ℝ) M) R[hh] (isCompact_closedBall _ _)
    ((hM.filter_mono hul).mono fun n hn => by
      rw [mem_closedBall, dist_zero_right]
      rw [norm_one, mul_one] at hn
      exact hn)
  have hlim' := (locUniform_iff isOpen_ball).mp hlim |>.2
  have hvalue (z : ℂ) (hz : z ∈ unitDisk) :
      Tendsto (fun n => ratIterate f k (sphereFinite (x n + (R[hh] n : ℂ) * z))) L
        (𝓝 (sphereFinite (a + (r : ℂ) * z))) := by
    have hR := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
    have hHz := (hlim'.tendsto_at hz).mono_left hul
    have ht := D12Complex.continuous_sphereFinite.continuousAt.tendsto.comp
      (ha.add (hR.mul hHz))
    refine ht.congr' ?_
    filter_upwards [hk, (hU.filter_mono hul)] with n hn hUn
    have hf := ((largestDisk_univalent f (h n) hd hi (hh n) (x n) hUn.1).2.1 hz).2
    change sphereFinite (x n + (R[hh] n : ℂ) *
      ((finiteChart (ratIterate f (h n) (sphereFinite (x n + (R[hh] n : ℂ) * z))) - x n) /
      (R[hh] n : ℂ))) = ratIterate f k (sphereFinite (x n + (R[hh] n : ℂ) * z))
    have hRn : 0 < R[hh] n := hUn.1
    rw [affine_cancel _ _ _ (Complex.ofReal_ne_zero.mpr hRn.ne')]
    change finiteChart.symm (finiteChart _) = _
    have hf' : ratIterate f (h n) (sphereFinite (x n + (R[hh] n : ℂ) * z)) ∈
        finiteChart.source := hf
    rw [finiteChart.left_inv hf', hn]
  have hfix (z : ℂ) (hz : z ∈ unitDisk) :
      ratIterate f k (sphereFinite (a + (r : ℂ) * z)) = sphereFinite (a + (r : ℂ) * z) := by
    have hR := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
    have ht := ((ratIterate_continuous f k).comp D12Complex.continuous_sphereFinite)
      |>.continuousAt.tendsto.comp (ha.add (hR.mul_const z))
    exact tendsto_nhds_unique ht (hvalue z hz)
  have haf : ratIterate f k (sphereFinite a) = sphereFinite a := by
    simpa only [mul_zero, add_zero] using hfix 0 (mem_ball_self zero_lt_one)
  let W := (ratIterate f k ∘ sphereFinite) ⁻¹' finiteChart.source
  have hW : IsOpen W := D12Complex.finiteChart_homeomorph.1.preimage
    ((ratIterate_continuous f k).comp D12Complex.continuous_sphereFinite)
  have haW : a ∈ W := by
    change ratIterate f k (sphereFinite a) ∈ finiteChart.source
    rw [haf]
    exact OnePoint.coe_ne_infty a
  have hhol := finite_iterate_holomorphic f k hW (mapsTo_preimage _ _)
  have hdiff : DifferentiableOn ℂ (affineIterate f k) W :=
    fun z hz => (hhol.2 z hz).differentiableWithinAt
  have hcont := (hdiff.deriv hW).continuousOn a haW
  have hder : Tendsto (fun n => deriv (affineIterate f k) (x n)) L
      (𝓝 (deriv (affineIterate f k) a)) :=
    hcont.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ha, ha.eventually (hW.mem_nhds haW)⟩)
  have hder' : Tendsto (fun n => deriv (affineIterate f k) (x n)) L (𝓝 1) := by
    refine (hone.mono_left hul).congr' ?_
    filter_upwards [hk, hU.filter_mono hul] with n hn hUn
    rw [(largestDisk_univalent f _ hd hi (hh n) _ hUn.1).2.2, hn]
  have hda := tendsto_nhds_unique hder hder'
  have hnc : sphereFinite a ∉ criticalSet univ (ratIterate f k) := by
    have hdg := (Germs.derivative_order (M := .sphere) (N := .sphere)
      (c := .finite) (d := .finite) (x := sphereFinite a)
      (iterate_holomorphic f k) (iterate_nonconstant f k) (mem_univ _)
      (OnePoint.coe_ne_infty a) haW).2
    intro hc
    have h0 : deriv (affineIterate f k) a = 0 := hdg.mp hc
    exact one_ne_zero (hda.symm.trans h0)
  have hra : 0 < iterateUnivalenceRadius f k hd hi hkpos a :=
    (iterateUnivalenceRadius_pos_iff f k hd hi hkpos a).mpr ⟨by
      change ratIterate f k (sphereFinite a) ≠ sphereInfty
      rw [haf]; exact OnePoint.coe_ne_infty a, hnc⟩
  have hlip := iterateUnivalenceRadius_lipschitz f k hd hi hkpos
  have hrl : Tendsto (fun n => iterateUnivalenceRadius f k hd hi hkpos (x n)) L
      (𝓝 (iterateUnivalenceRadius f k hd hi hkpos a)) :=
    hlip.continuous.continuousAt.tendsto.comp ha
  have heq : r = iterateUnivalenceRadius f k hd hi hkpos a := by
    refine tendsto_nhds_unique (hr.congr' ?_) hrl
    filter_upwards [hk] with n hn
    rw [radius_eq_sSup, radius_eq_sSup, hn]
  have hrpos : 0 < r := heq.symm ▸ hra
  obtain ⟨F, hF⟩ := rat_iterate f k
  have hne : F.val ≠ id := by
    intro hid
    obtain ⟨I, hI⟩ := rat_identity
    have hd' := rat_degree_unique F I (hid.trans hI.symm)
    have hpow : 1 < d ^ k := one_lt_pow₀ (by omega) (by omega)
    omega
  have hfinite : {p | F.val p = p}.Finite := rat_fixedPoints_finite F hne
  have hu : ∀ w ∈ disk a r, sphereFinite w ∈ {p | F.val p = p} := by
    intro w hw
    let z := (w - a) / (r : ℂ)
    have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
    have hz : z ∈ unitDisk := affine_preimage_mem hrne (by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos, one_mul] using hw)
    have hf := hfix z hz
    change F.val (sphereFinite w) = sphereFinite w
    rw [hF]
    change ratIterate f k (sphereFinite w) = sphereFinite w
    simpa only [z, affine_cancel _ _ _ hrne] using hf
  exact (infinite_of_mem_nhds a (Metric.ball_mem_nhds a hrpos))
    ((hfinite.preimage D12Complex.sphereFinite_injective.injOn).subset hu)

theorem largestDiskScale : RtLargestSpec.largestDiskScale_type :=
  fun f hd hi x ℓ h η v => largestDiskScaleProof f hd hi x ℓ h η v

theorem largestDiskSubsequence : RtLargestSpec.largestDiskSubsequence_type :=
  fun f hd hi x ℓ h η v => largestDiskSubsequenceProof f hd hi x ℓ h η v

theorem largestDiskUltralimit : RtLargestSpec.largestDiskUltralimit_type :=
  fun f hd hi x ℓ h η v => largestDiskUltralimitProof f hd hi x ℓ h η v

theorem largestDiskIdentityTime : RtLargestSpec.largestDiskIdentityTime_type :=
  fun f hd hi x ℓ h η v => largestDiskIdentityTimeProof f hd hi x ℓ h η v

end YeChenII
