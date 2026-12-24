import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiPuncture
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiAction
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiInner
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiDiscreteAffine
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiInnerDisk
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceFill
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.Log

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiAction
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiInner
noncomputable section

namespace YeChenII
namespace HiPuncture

open Set Filter MeasureTheory
open scoped Topology
open DiskSpec HiDiscreteAffineSpec
open D12Complex (BiholomorphicPair DiskPhi)

private def period : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private theorem period_ne_zero : period ≠ 0 := by
  unfold period
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem exp_eq_exp_iff_shift {x y : ℂ} :
    Complex.exp x = Complex.exp y ↔ ∃ n : ℤ, x - y = (n : ℂ) * period := by
  rw [Complex.exp_eq_exp_iff_exp_sub_eq_one, Complex.exp_eq_one_iff]
  rfl

private theorem integerPeriods_discrete : IsDiscrete (range fun n : ℤ => (n : ℂ) * period) := by
  have he := (Homeomorph.mulRight₀ period period_ne_zero).isEmbedding.comp
    Complex.isClosedEmbedding_intCast.isEmbedding
  exact he.isInducing.isDiscrete_range

private theorem constant_log_difference {S : Set ℂ} {L G : ℂ → ℂ}
    (hS : IsPreconnected S) (hL : ContinuousOn L S) (hG : ContinuousOn G S)
    (he : EqOn (Complex.exp ∘ L) (Complex.exp ∘ G) S) :
    ∃ n : ℤ, ∀ z ∈ S, L z - G z = (n : ℂ) * period := by
  have hm : MapsTo (fun z => L z - G z) S (range fun n : ℤ => (n : ℂ) * period) :=
    fun z hz => by
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_shift.mp (he hz)
      exact ⟨n, hn.symm⟩
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hS.eqOn_const_of_mapsTo integerPeriods_discrete (hL.sub hG) hm
    ⟨0, ⟨0, by simp⟩⟩
  exact ⟨n, hn⟩

private def affinePerm (a : ℝ) (b : ℂ) (ha : a ≠ 0) : Equiv.Perm ℂ :=
  (Equiv.mulLeft₀ (a : ℂ) (Complex.ofReal_ne_zero.mpr ha)).trans (Equiv.addRight b)

private theorem affinePerm_apply (a : ℝ) (b : ℂ) (ha : a ≠ 0) (z : ℂ) :
    affinePerm a b ha z = (a : ℂ) * z + b := rfl

private theorem affine_coeff_unique {a a' : ℝ} {b b' : ℂ}
    (h : ∀ z : ℂ, (a : ℂ) * z + b = (a' : ℂ) * z + b') :
    a = a' ∧ b = b' := by
  have h0 : b = b' := by simpa using h 0
  have h1 := h 1
  simp only [h0, mul_one, add_left_inj, Complex.ofReal_inj] at h1
  exact ⟨h1, h0⟩

private theorem affine_identity_isolated {Γ : Set (ℝ × ℂ)}
    (hi : (1, 0) ∈ Γ) (hd : IsDiscrete Γ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a b, (a, b) ∈ Γ → |a - 1| + ‖b‖ < ε → a = 1 ∧ b = 0 := by
  have he : ∀ᶠ p in 𝓝[Γ] ((1, 0) : ℝ × ℂ), p = (1, 0) := by
    rw [hd.nhdsWithin _ hi]
    simp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨ε, hε, fun a b hp hnear => Prod.mk.inj (hball ⟨?_, hp⟩)⟩
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_zero_right]
  exact max_lt ((le_add_of_nonneg_right (norm_nonneg b)).trans_lt hnear)
    ((le_add_of_nonneg_left (abs_nonneg (a - 1))).trans_lt hnear)

private def fiberPermGroup (C : Set ℂ) (F : ℂ → ℂ)
    (hid : (1, 0) ∈ HiActionSpec.affineFiberGroup_value C F)
    (hmul : ∀ p ∈ HiActionSpec.affineFiberGroup_value C F, ∀ q ∈ HiActionSpec.affineFiberGroup_value C F,
      (p.1 * q.1, (p.1 : ℂ) * q.2 + p.2) ∈ HiActionSpec.affineFiberGroup_value C F)
    (hinv : ∀ p ∈ HiActionSpec.affineFiberGroup_value C F,
      (p.1⁻¹, -(p.1 : ℂ)⁻¹ * p.2) ∈ HiActionSpec.affineFiberGroup_value C F) :
    AffinePermGroup where
  carrier := {g | ∃ p ∈ HiActionSpec.affineFiberGroup_value C F,
    ∀ z, g z = (p.1 : ℂ) * z + p.2}
  one_mem' := ⟨(1, 0), hid, by intro z; simp⟩
  mul_mem' := by
    rintro g k ⟨p, hp, hgp⟩ ⟨q, hq, hkq⟩
    refine ⟨_, hmul p hp q hq, fun z => ?_⟩
    change g (k z) = _
    simp only [hgp, hkq, Complex.ofReal_mul]
    ring
  inv_mem' := by
    rintro g ⟨p, hp, hgp⟩
    refine ⟨_, hinv p hp, fun z => ?_⟩
    apply g.injective
    have hn : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.1
    change g (g.symm z) = _
    rw [Equiv.apply_symm_apply, hgp]
    push_cast
    field_simp
    ring

private theorem fiberPermGroup_discrete {C : Set ℂ} {F : ℂ → ℂ}
    {hid hmul hinv} (hd : IsDiscrete (HiActionSpec.affineFiberGroup_value C F)) :
    IsDiscreteRealAffineGroupOn C (fiberPermGroup C F hid hmul hinv) := by
  constructor
  · rintro g ⟨p, hp, hgp⟩ z hz
    rw [hgp]
    exact hp.2.1 ▸ mem_image_of_mem (fun z => (p.1 : ℂ) * z + p.2) hz
  · rintro g ⟨p, hp, hgp⟩
    exact ⟨p.1, p.2, hp.1, hgp⟩
  · obtain ⟨ε, hε, hnear⟩ := affine_identity_isolated hid hd
    refine ⟨ε, hε, ?_⟩
    rintro g ⟨p, hp, hgp⟩ a b hab h
    obtain ⟨ha, hb⟩ := affine_coeff_unique (fun z => (hab z).symm.trans (hgp z))
    have hp' : (a, b) ∈ HiActionSpec.affineFiberGroup_value C F := by simpa [ha, hb] using hp
    obtain ⟨rfl, rfl⟩ := hnear a b hp' h
    ext z
    simpa using hab z

private theorem halfTurn_sq {C : Set ℂ} {s : Equiv.Perm ℂ} (hs : IsInteriorHalfTurn C s) :
    s * s = 1 := by
  obtain ⟨p, _, h⟩ := hs
  ext z
  change s (s z) = z
  rw [h, h]
  ring

private theorem nonzero_character_injective {C : Set ℂ} {Γ : AffinePermGroup}
    (hC : IsDomain C) (hsc : IsSimplyConnected C) (hproper : C ≠ univ)
    (hΓ : IsDiscreteRealAffineGroupOn C Γ)
    (χ : Γ →* Multiplicative ℤ) (hne : ∃ g, χ g ≠ 1) :
    Function.Injective χ := by
  obtain ⟨g₀, hg₀⟩ := hne
  have half (s : Γ) (hs : IsInteriorHalfTurn C s.val) : χ s = 1 := by
    have he : s * s = 1 := Subtype.ext (halfTurn_sq hs)
    have h := congrArg (fun g => (χ g).toAdd) he
    simp only [map_mul, map_one, toAdd_mul, toAdd_one] at h
    exact Multiplicative.toAdd.injective (by change (χ s).toAdd = 0; omega)
  rcases discrete_real_affine_classification C Γ hC hsc hproper hΓ with hc | hc | hc | hc
  · have he : g₀ = 1 := Subtype.ext (by simpa [hc] using g₀.property)
    exact (hg₀ (he ▸ map_one χ)).elim
  · obtain ⟨s, hs, he⟩ := hc
    let S : Γ := ⟨s, by rw [he]; exact Subgroup.mem_zpowers s⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (show g₀.val ∈ Subgroup.zpowers s by rw [← he]; exact g₀.property)
    have hg : g₀ = S ^ n := Subtype.ext hn.symm
    exact (hg₀ (by rw [hg, map_zpow, half S hs, one_zpow])).elim
  · obtain ⟨t, ht, hi, _⟩ := hc
    let T : Γ := ⟨t, by rw [ht]; exact Subgroup.mem_zpowers t⟩
    have powers (g : Γ) : ∃ n : ℤ, g = T ^ n := by
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (show g.val ∈ Subgroup.zpowers t by rw [← ht]; exact g.property)
      exact ⟨n, Subtype.ext hn.symm⟩
    have hT : (χ T).toAdd ≠ 0 := by
      intro h
      obtain ⟨n, hn⟩ := powers g₀
      exact hg₀ (by rw [hn, map_zpow,
        Multiplicative.toAdd.injective (show (χ T).toAdd = (1 : Multiplicative ℤ).toAdd from h),
        one_zpow])
    apply (injective_iff_map_eq_one χ).mpr
    intro g hg
    obtain ⟨n, rfl⟩ := powers g
    have hn : n * (χ T).toAdd = 0 := by
      simpa [map_zpow, toAdd_zpow, zsmul_eq_mul] using
        congrArg Multiplicative.toAdd hg
    rw [(mul_eq_zero.mp hn).resolve_right hT, zpow_zero]
  · obtain ⟨t, ht, s, hs, hs', hrel, _, hall, _, _⟩ := hc
    let T : Γ := ⟨t, ht⟩
    let S : Γ := ⟨s, hs⟩
    have hsχ := half S hs'
    have hrel' : S * T * S = T⁻¹ := Subtype.ext hrel
    have h := congrArg (fun g => (χ g).toAdd) hrel'
    simp only [map_mul, map_inv, hsχ, toAdd_mul, toAdd_one, toAdd_inv, zero_add, add_zero] at h
    have htχ : χ T = 1 := Multiplicative.toAdd.injective
      (by change (χ T).toAdd = 0; omega)
    apply (hg₀ _).elim
    rcases hall g₀ g₀.property with ⟨n, hn⟩ | ⟨n, hn⟩
    · have he : g₀ = T ^ n := Subtype.ext hn
      simp [he, htχ]
    · have he : g₀ = T ^ n * S := Subtype.ext hn
      simp [he, htχ, hsχ]


open private radial_tendsto_stolz diskPhi_boundary from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiInnerDisk

private def stolz (x : ℂ) (K : ℝ) : Set ℂ :=
  {z ∈ unitDisk | dist z x ≤ K * (1 - ‖z‖)}

private theorem stolz_convex (x : ℂ) {K : ℝ} (hK : 0 ≤ K) : Convex ℝ (stolz x K) := by
  have h := ((convexOn_dist x (convex_univ : Convex ℝ (univ : Set ℂ))).add
    ((convexOn_norm (convex_univ : Convex ℝ (univ : Set ℂ))).smul hK)).convex_le K
  convert (convex_ball (0 : ℂ) 1).inter h using 1
  ext z
  change (_ ∧ dist z x ≤ K * (1 - ‖z‖)) ↔
    (_ ∧ z ∈ {x ∈ univ | dist x _ + K * ‖x‖ ≤ K})
  simp only [mem_ofPred_eq, mem_univ, true_and, mul_sub, mul_one, le_sub_iff_add_le]
  rfl

private theorem restrict_stolz {f : ℂ → ℂ} {θ : ℝ} {w : ℂ}
    (hf : HiReflectionSpec.nontangentialLimit f unitDisk
      (HiRadialWeightSpec.radialPoint 1 θ) w) :
    ∀ K : ℝ, 1 < K → Tendsto f (𝓝[stolz (circleMap 0 1 θ) K] (circleMap 0 1 θ)) (𝓝 w) := by
  intro K hK
  have hx : HiRadialWeightSpec.radialPoint 1 θ = circleMap 0 1 θ := by
    simp [HiRadialWeightSpec.radialPoint, circleMap, mul_comm]
  rw [hx] at hf
  refine (hf (K + 1) (by linarith)).mono_left (nhdsWithin_mono _ ?_)
  rintro z ⟨hz, hdist⟩
  refine ⟨hz, ?_⟩
  change ‖z - circleMap 0 1 θ‖ < _
  rw [← dist_eq_norm]
  have hn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  exact hdist.trans_lt (mul_lt_mul_of_pos_right (by linarith) (sub_pos.mpr hn))

/-- A continuous logarithm has a finite boundary limit wherever its exponential
has a nontangential limit of modulus one. -/
private theorem log_stolz_limit {H L : ℂ → ℂ} {θ : ℝ} {w : ℂ}
    (hL : ContinuousOn L unitDisk)
    (he : EqOn (Complex.exp ∘ L) H unitDisk) (hw : ‖w‖ = 1)
    (hH : ∀ K : ℝ, 1 < K → Tendsto H
      (𝓝[stolz (circleMap 0 1 θ) K] (circleMap 0 1 θ)) (𝓝 w)) :
    ∃ l : ℂ, l.re = 0 ∧ ∀ K : ℝ, 1 < K → Tendsto L
      (𝓝[stolz (circleMap 0 1 θ) K] (circleMap 0 1 θ)) (𝓝 l) := by
  let x := circleMap 0 1 θ
  have hwn : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; norm_num at hw
  let B := fun y : ℂ => Complex.log (y / w) + Complex.log w
  have hs : w / w ∈ Complex.slitPlane := by
    rw [div_self hwn]
    exact Complex.one_mem_slitPlane
  have contDiv : Continuous (fun y : ℂ => y / w) := continuous_id.div_const w
  have hB : ContinuousAt B w :=
    (contDiv.continuousAt.clog hs).add continuousAt_const
  have hBw : B w = Complex.log w := by simp [B, hwn]
  have hBr : (B w).re = 0 := by rw [hBw, Complex.log_re, hw, Real.log_one]
  have hl (K : ℝ) (hK : 1 < K) :
      ∃ l : ℂ, l.re = 0 ∧ Tendsto L (𝓝[stolz x K] x) (𝓝 l) := by
    have hevent : ∀ᶠ z in 𝓝[stolz x K] x, H z / w ∈ Complex.slitPlane :=
      ((hH K hK).div_const w).eventually (Complex.isOpen_slitPlane.mem_nhds hs)
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.mp hevent
    let S := Metric.ball x ε ∩ stolz x K
    have hpre : IsPreconnected S :=
      ((convex_ball _ _).inter (stolz_convex _ (by linarith))).isPreconnected
    have hsub : S ⊆ unitDisk := fun _ hz => hz.2.1
    have hcH : ContinuousOn H unitDisk := by
      exact (Complex.continuous_exp.comp_continuousOn hL).congr he.symm
    have hcB : ContinuousOn B (H '' S) := by
      rintro y ⟨z, hz, rfl⟩
      have hs' : H z / w ∈ Complex.slitPlane := hεs hz
      exact ((contDiv.continuousAt.clog hs').add continuousAt_const).continuousWithinAt
    have hc : ContinuousOn (B ∘ H) S :=
      hcB.comp (hcH.mono hsub) (mapsTo_image H S)
    have hExp : EqOn (Complex.exp ∘ L) (Complex.exp ∘ (B ∘ H)) S := by
      intro z hz
      simp only [Function.comp_apply, B, Complex.exp_add]
      rw [Complex.exp_log (Complex.slitPlane_ne_zero (hεs hz)), Complex.exp_log hwn,
        div_mul_cancel₀ _ hwn]
      exact he (hsub hz)
    obtain ⟨n, hn⟩ := constant_log_difference hpre (hL.mono hsub) hc hExp
    refine ⟨B w + (n : ℂ) * period, ?_, ?_⟩
    · simp [Complex.add_re, hBr, period, Complex.mul_re, Complex.mul_im]
    · have hlim := (hB.tendsto.comp (hH K hK)).add_const ((n : ℂ) * period)
      apply hlim.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε),
        eventually_mem_nhdsWithin] with z hz hz'
      simpa only [add_comm] using (eq_add_of_sub_eq (hn z ⟨hz, hz'⟩)).symm
  obtain ⟨l, hlr, hlim⟩ := hl 2 (by norm_num)
  refine ⟨l, hlr, fun K hK => ?_⟩
  -- Compare the two limits along the radial path, which belongs to both cones.
  let J := max K 2
  have hJ : 1 < J := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_right _ _)
  obtain ⟨l', _, hlim'⟩ := hl J hJ
  have mono {a b : ℝ} (h : a ≤ b) : stolz x a ⊆ stolz x b := by
    rintro z ⟨hz, hd⟩
    exact ⟨hz, hd.trans (mul_le_mul_of_nonneg_right h
      (sub_nonneg.mpr (mem_ball_zero_iff.mp hz).le))⟩
  have hrad := radial_tendsto_stolz θ
  have heq := tendsto_nhds_unique (hlim.comp hrad)
    ((hlim'.mono_left (nhdsWithin_mono _ (mono (le_max_right K 2)))).comp hrad)
  rw [heq]
  exact hlim'.mono_left (nhdsWithin_mono _ (mono (le_max_left K 2)))

private def halfPlane : Set ℂ := {w | 0 < w.re}
private def diskCoordinate (w : ℂ) : ℂ := (w - 1) / (w + 1)
private def halfPlaneCoordinate (w : ℂ) : ℂ := (1 + w) / (1 - w)

private theorem diskCoordinate_denominator {w : ℂ} (hw : 0 ≤ w.re) : w + 1 ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp at hh
  linarith

private theorem norm_add_sq_sub_norm_sub_sq (w : ℂ) :
    ‖w + 1‖ ^ 2 - ‖w - 1‖ ^ 2 = 4 * w.re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
    Complex.add_im, Complex.sub_im, Complex.one_re, Complex.one_im]
  ring

private theorem diskCoordinate_boundary {w : ℂ} (hw : w.re = 0) :
    ContinuousAt diskCoordinate w ∧ ‖diskCoordinate w‖ = 1 := by
  have hd := diskCoordinate_denominator hw.ge
  refine ⟨ContinuousAt.div (by fun_prop) (by fun_prop) hd, ?_⟩
  have hh := norm_add_sq_sub_norm_sub_sq w
  rw [hw] at hh
  have he : ‖w - 1‖ = ‖w + 1‖ := by nlinarith [norm_nonneg (w - 1), norm_nonneg (w + 1)]
  rw [diskCoordinate, norm_div, he, div_self (norm_ne_zero_iff.mpr hd)]

private theorem coordinatePair :
    BiholomorphicPair halfPlane unitDisk diskCoordinate halfPlaneCoordinate := by
  have hd (w : ℂ) (hw : w ∈ halfPlane) := diskCoordinate_denominator (show 0 < w.re from hw).le
  have hi (w : ℂ) (hw : w ∈ unitDisk) : 1 - w ≠ 0 := by
    intro h
    have hn := mem_ball_zero_iff.mp hw
    rw [(sub_eq_zero.mp h).symm, norm_one] at hn
    exact (lt_irrefl _ hn)
  have hm : MapsTo diskCoordinate halfPlane unitDisk := by
    intro w hw
    have hp : 0 < w.re := hw
    apply mem_ball_zero_iff.mpr
    rw [diskCoordinate, norm_div, div_lt_one (norm_pos_iff.mpr (hd w hw))]
    nlinarith [norm_add_sq_sub_norm_sub_sq w, norm_nonneg (w - 1), norm_nonneg (w + 1)]
  have hmi : MapsTo halfPlaneCoordinate unitDisk halfPlane := by
    intro w hw
    change 0 < ((1 + w) / (1 - w)).re
    rw [Complex.div_re, ← add_div, ← Complex.sq_norm, div_pos_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr (hi w hw)))]
    have hn := mem_ball_zero_iff.mp hw
    have hh := Complex.sq_norm w
    simp only [Complex.normSq_apply] at hh
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    nlinarith [norm_nonneg w]
  refine ⟨⟨isOpen_lt continuous_const Complex.continuous_re, fun w hw => ?_⟩,
    ⟨Metric.isOpen_ball, fun w hw => ?_⟩, hm, hmi, ?_, ?_⟩
  · exact (differentiableAt_id.sub_const 1).div (differentiableAt_id.add_const 1) (hd w hw)
  · exact (differentiableAt_const 1 |>.add differentiableAt_id).div
      (differentiableAt_const 1 |>.sub differentiableAt_id) (hi w hw)
  · intro w hw
    change (1 + diskCoordinate w) / (1 - diskCoordinate w) = w
    rw [div_eq_iff (hi _ (hm hw))]
    unfold diskCoordinate
    field_simp [hd w hw]
    ring
  · intro w hw
    change (halfPlaneCoordinate w - 1) / (halfPlaneCoordinate w + 1) = w
    rw [div_eq_iff (hd _ (hmi hw))]
    unfold halfPlaneCoordinate
    field_simp [hi w hw]
    ring

private theorem pair_comp {A B C : Set ℂ} {f fi g gi : ℂ → ℂ}
    (hf : BiholomorphicPair A B f fi) (hg : BiholomorphicPair B C g gi) :
    BiholomorphicPair A C (g ∘ f) (fi ∘ gi) := by
  rcases hf with ⟨hf, hfi, hm, hmi, hl, hr⟩
  rcases hg with ⟨hg, hgi, hn, hni, hL, hR⟩
  exact ⟨⟨hf.1, fun z hz => (hg.2 _ (hm hz)).comp z (hf.2 z hz)⟩,
    ⟨hgi.1, fun z hz => (hfi.2 _ (hni hz)).comp z (hgi.2 z hz)⟩, hn.comp hm, hmi.comp hni,
    fun z hz => show fi (gi (g (f z))) = z by rw [hL (hm hz), hl hz],
    fun z hz => show g (f (fi (gi z))) = z by rw [hr (hni hz), hR hz]⟩

private theorem pair_symm {A B : Set ℂ} {f g : ℂ → ℂ} (h : BiholomorphicPair A B f g) :
    BiholomorphicPair B A g f :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩

private theorem normalize_disk {α : ℝ} (hα : 0 < α) :
    BiholomorphicPair (disk 0 α) unitDisk (fun z => z / (α : ℂ)) (fun z => z * (α : ℂ)) := by
  have hne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  refine ⟨⟨Metric.isOpen_ball, fun z _ => differentiableAt_id.div_const _⟩,
    ⟨Metric.isOpen_ball, fun z _ => differentiableAt_id.mul_const _⟩, ?_, ?_, ?_, ?_⟩
  · intro z hz
    change z ∈ Metric.ball (0 : ℂ) α at hz
    apply mem_ball_zero_iff.mpr
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα, div_lt_one hα]
    exact mem_ball_zero_iff.mp hz
  · intro z hz
    change z * (α : ℂ) ∈ Metric.ball (0 : ℂ) α
    apply mem_ball_zero_iff.mpr
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα]
    exact mul_lt_of_lt_one_left hα (mem_ball_zero_iff.mp hz)
  · intro z _
    exact div_mul_cancel₀ z hne
  · intro z _
    exact mul_div_cancel_right₀ z hne

private theorem lift_injective {C : Set ℂ} {F Φ : ℂ → ℂ} {Γ : AffinePermGroup}
    (hC : IsDomain C) (hsc : IsSimplyConnected C) (hproper : C ≠ univ)
    (hΓ : IsDiscreteRealAffineGroupOn C Γ)
    (hpres : ∀ g ∈ Γ, ∀ z ∈ C, F (g z) = F z)
    (htrans : ∀ z ∈ C, ∀ w ∈ C, F z = F w → ∃ g ∈ Γ, g z = w)
    (hΦ : HolomorphicOn C Φ) (hm : MapsTo Φ C halfPlane)
    (ho : IsOpen (Φ '' C)) (hd : halfPlane ⊆ closure (Φ '' C))
    (hfiber : ∀ z ∈ C, ∀ w ∈ C, Complex.exp (Φ z) = Complex.exp (Φ w) ↔ F z = F w) :
    InjOn Φ C := by
  have shift (g : Γ) : ∃ n : ℤ, ∀ z ∈ C, Φ (g.val z) - Φ z = (n : ℂ) * period := by
    have hc : ContinuousOn Φ C := fun z hz => (hΦ.2 z hz).continuousAt.continuousWithinAt
    have hg : Continuous g.val := by
      obtain ⟨a, b, _, he⟩ := hΓ.affine g g.property
      rw [show (g.val : ℂ → ℂ) = fun z => (a : ℂ) * z + b from funext he]
      fun_prop
    exact constant_log_difference hC.2.2 (hc.comp hg.continuousOn (hΓ.preserves _ g.property))
      hc (fun z hz => (hfiber _ (hΓ.preserves _ g.property hz) _ hz).mpr (hpres _ g.property _ hz))
  choose n hn using shift
  obtain ⟨z₀, hz₀⟩ := hC.1
  have cast_inj : Function.Injective (fun k : ℤ => (k : ℂ) * period) :=
    fun i j hij => Int.cast_injective (mul_right_cancel₀ period_ne_zero hij)
  let χ : Γ →* Multiplicative ℤ :=
    { toFun := fun g => Multiplicative.ofAdd (n g)
      map_one' := by
        change n 1 = (0 : ℤ)
        apply cast_inj
        simpa using (hn 1 z₀ hz₀).symm
      map_mul' := by
        intro g h
        change n (g * h) = n g + n h
        apply cast_inj
        simp only [Int.cast_add, add_mul]
        rw [← hn (g * h) z₀ hz₀, ← hn h z₀ hz₀,
          ← hn g (h.val z₀) (hΓ.preserves _ h.property hz₀)]
        change Φ (g.val (h.val z₀)) - Φ z₀ = _
        ring }
  -- An open dense image meets each of its integer-period translates.
  have honto : Function.Surjective χ := by
    intro k
    let c := (k.toAdd : ℂ) * period
    have hre : c.re = 0 := by simp [c, period, Complex.mul_re, Complex.mul_im]
    have hd₀ : Φ z₀ + c ∈ halfPlane := by
      change 0 < (Φ z₀ + c).re
      rw [Complex.add_re, hre, add_zero]
      exact hm hz₀
    have hU : IsOpen ((fun z : ℂ => z + c) '' (Φ '' C)) :=
      (Homeomorph.addRight c).isOpenMap _ ho
    obtain ⟨_, ⟨v, ⟨z, hz, rfl⟩, rfl⟩, ⟨w, hw, hzw⟩⟩ :=
      mem_closure_iff_nhds.mp (hd hd₀) _ (hU.mem_nhds ⟨Φ z₀, mem_image_of_mem _ hz₀, rfl⟩)
    have hexp : Complex.exp (Φ z) = Complex.exp (Φ w) := by
      apply exp_eq_exp_iff_shift.mpr
      exact ⟨-k.toAdd, by rw [hzw]; push_cast; dsimp [c]; ring⟩
    obtain ⟨g, hg, hgw⟩ := htrans z hz w hw ((hfiber z hz w hw).mp hexp)
    refine ⟨⟨g, hg⟩, ?_⟩
    apply Multiplicative.toAdd.injective
    apply cast_inj
    change (n ⟨g, hg⟩ : ℂ) * period = c
    rw [← hn ⟨g, hg⟩ z hz]
    change Φ (g z) - Φ z = _
    rw [hgw, hzw]
    dsimp [c]
    ring
  have hinj := nonzero_character_injective hC hsc hproper hΓ χ (by
    obtain ⟨g, hg⟩ := honto (Multiplicative.ofAdd 1)
    exact ⟨g, by rw [hg]; decide⟩)
  intro z hz w hw he
  obtain ⟨g, hg, hgw⟩ := htrans z hz w hw ((hfiber z hz w hw).mp (congrArg Complex.exp he))
  have hχ : χ ⟨g, hg⟩ = 1 := by
    apply Multiplicative.toAdd.injective
    apply cast_inj
    change (n ⟨g, hg⟩ : ℂ) * period = ((0 : ℤ) : ℂ) * period
    rw [← hn ⟨g, hg⟩ z hz]
    change Φ (g z) - Φ z = ((0 : ℤ) : ℂ) * period
    rw [hgw, he]
    simp
  have hg1 := hinj (hχ.trans (map_one χ).symm)
  have heval := congrArg (fun v : Γ => v.val z) hg1
  exact heval.symm.trans hgw

private theorem puncture {C : Set ℂ} {F : ℂ → ℂ} {α : ℝ}
    (hα : 0 < α) (hC : IsDomain C) (hsc : IsSimplyConnected C) (hproper : C ≠ univ)
    (hF : HolomorphicOn C F) (hm : MapsTo F C (disk 0 α))
    {Γ : AffinePermGroup} (hΓ : IsDiscreteRealAffineGroupOn C Γ)
    (hpres : ∀ g ∈ Γ, ∀ z ∈ C, F (g z) = F z)
    (htrans : ∀ z ∈ C, ∀ w ∈ C, F z = F w → ∃ g ∈ Γ, g z = w)
    {ψ φ : ℂ → ℂ} (hψ : BiholomorphicPair unitDisk C ψ φ)
    (hb : ∀ᵐ θ : ℝ ∂volume, ∃ w ∈ unitCircle,
      HiReflectionSpec.nontangentialLimit (fun z => F (ψ z) / (α : ℂ)) unitDisk
        (HiRadialWeightSpec.radialPoint 1 θ) w)
    {a : ℂ} (ha : a ∈ disk 0 α) (ha' : a ∉ F '' C) :
    ∃ M Mi Φ Φi : ℂ → ℂ, BiholomorphicPair (disk 0 α) unitDisk M Mi ∧ M a = 0 ∧
      BiholomorphicPair C halfPlane Φ Φi ∧ EqOn (M ∘ F) (fun z => Complex.exp (-Φ z)) C := by
  let b := a / (α : ℂ)
  have hN := normalize_disk hα
  have hb' : b ∈ unitDisk := hN.2.2.1 ha
  let M := DiskPhi b ∘ fun z => z / (α : ℂ)
  have hM := pair_comp hN (D12Complex.DiskAutomorphisms.phi_biholomorphicPair b hb')
  have hMa : M a = 0 := by simp [M, D12Complex.DiskPhi, b]
  have hM_inj : InjOn M (disk 0 α) := hM.2.2.2.2.1.injOn
  have hMF : HolomorphicOn C (M ∘ F) :=
    ⟨hC.2.1, fun z hz => (hM.1.2 _ (hm hz)).comp z (hF.2 z hz)⟩
  obtain ⟨L, hL, hLog⟩ := (simply_connected_planar_calculus C hC hsc).2.1
    (M ∘ F) hMF (fun z hz h => ha' ⟨z, hz, hM_inj (hm hz) ha (h.trans hMa.symm)⟩)
  let Φ := fun z => -L z
  have hΦ : HolomorphicOn C Φ := ⟨hL.1, fun z hz => (hL.2 z hz).neg⟩
  have hΦm : MapsTo Φ C halfPlane := by
    intro z hz
    have h := mem_ball_zero_iff.mp (hM.2.2.1 (hm hz))
    change ‖(M ∘ F) z‖ < 1 at h
    rw [← hLog z hz, Complex.norm_exp, Real.exp_lt_one_iff] at h
    change 0 < (-L z).re
    simpa using neg_pos.mpr h
  let Q := diskCoordinate ∘ (Φ ∘ ψ)
  have hQm : MapsTo Q unitDisk unitDisk :=
    coordinatePair.2.2.1.comp (hΦm.comp hψ.2.2.1)
  have hQ : HolomorphicOn unitDisk Q :=
    ⟨hψ.1.1, fun z hz => (coordinatePair.1.2 _ (hΦm (hψ.2.2.1 hz))).comp z
      ((hΦ.2 _ (hψ.2.2.1 hz)).comp z (hψ.1.2 z hz))⟩
  have hQb : HiInnerDiskSpec.HasInnerBoundaryValues Q := by
    have hbr := ae_restrict_of_ae (s := Ioc (0 : ℝ) (2 * Real.pi)) hb
    filter_upwards [hbr] with θ hθ
    obtain ⟨w, hw, hwlim⟩ := hθ
    have hwn : ‖w‖ = 1 := by
      change w ∈ frontier (Metric.ball (0 : ℂ) 1) at hw
      rw [frontier_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0), Metric.mem_sphere, dist_zero_right] at hw
      exact hw
    obtain ⟨hc, hunit⟩ := diskPhi_boundary hb' hwn
    have hlim (K : ℝ) (hK : 1 < K) :
        Tendsto (M ∘ (F ∘ ψ)) (𝓝[stolz (circleMap 0 1 θ) K] (circleMap 0 1 θ))
          (𝓝 (DiskPhi b w)) := hc.tendsto.comp (restrict_stolz hwlim K hK)
    obtain ⟨l, hl, hllim⟩ := log_stolz_limit
      (L := L ∘ ψ)
      (fun z hz => ((hL.2 _ (hψ.2.2.1 hz)).comp z (hψ.1.2 z hz)).continuousAt.continuousWithinAt)
      (fun z hz => hLog (ψ z) (hψ.2.2.1 hz)) hunit hlim
    obtain ⟨hcd, hnd⟩ := diskCoordinate_boundary (w := -l) (by simp [hl])
    exact ⟨diskCoordinate (-l), hnd, fun K hK => hcd.tendsto.comp ((hllim K hK).neg)⟩
  have hdQ := innerDisk_dense Q hQ hQm hQb
  have hdΦ : halfPlane ⊆ closure (Φ '' C) := by
    intro w hw
    have hc : ContinuousAt halfPlaneCoordinate (diskCoordinate w) :=
      (coordinatePair.2.1.2 _ (coordinatePair.2.2.1 hw)).continuousAt
    have hh := mem_closure_image hc (hdQ (coordinatePair.2.2.1 hw))
    rw [coordinatePair.2.2.2.2.1 hw] at hh
    refine closure_mono ?_ hh
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨ψ z, hψ.2.2.1 hz, (coordinatePair.2.2.2.2.1 (hΦm (hψ.2.2.1 hz))).symm⟩
  have hoΦ : IsOpen (Φ '' C) := by
    have hd : DifferentiableOn ℂ Φ C := fun z hz => (hΦ.2 z hz).differentiableWithinAt
    rcases (hd.analyticOnNhd hC.2.1).is_constant_or_isOpen hC.2.2 with ⟨c, hc⟩ | ho
    · have hsub : Φ '' C ⊆ {c} := by
        rintro _ ⟨z, hz, rfl⟩
        exact hc z hz
      have h : halfPlane ⊆ {c} := by
        have hh := hdΦ.trans (closure_mono hsub)
        rwa [isClosed_singleton.closure_eq] at hh
      have h1 : (1 : ℂ) = c := h (by norm_num [halfPlane])
      have h2 : (2 : ℂ) = c := h (by norm_num [halfPlane])
      exact (by norm_num : (1 : ℂ) ≠ 2) (h1.trans h2.symm) |>.elim
    · exact ho C subset_rfl hC.2.1
  have hfiber (z : ℂ) (hz : z ∈ C) (w : ℂ) (hw : w ∈ C) :
      Complex.exp (Φ z) = Complex.exp (Φ w) ↔ F z = F w := by
    simp only [Φ, Complex.exp_neg, inv_inj, hLog z hz, hLog w hw, Function.comp_apply]
    exact ⟨hM_inj (hm hz) (hm hw), congrArg M⟩
  have hΦi := lift_injective hC hsc hproper hΓ hpres htrans hΦ hΦm hoΦ hdΦ hfiber
  have hQi : InjOn Q unitDisk := coordinatePair.2.2.2.2.1.injOn.comp
    (hΦi.comp hψ.2.2.2.2.1.injOn hψ.2.2.1) (hΦm.comp hψ.2.2.1)
  obtain ⟨Qi, hQi'⟩ := innerDisk_automorphism Q ⟨hQ, hQi⟩ hQm hQb
  let Ψ := ψ ∘ (Qi ∘ diskCoordinate)
  have hΨ := pair_comp (pair_comp (pair_symm hψ) hQi') (pair_symm coordinatePair)
  have hEq : EqOn (halfPlaneCoordinate ∘ (Q ∘ φ)) Φ C := by
    intro z hz
    change halfPlaneCoordinate (diskCoordinate (Φ (ψ (φ z)))) = Φ z
    rw [hψ.2.2.2.2.2 hz, coordinatePair.2.2.2.2.1 (hΦm hz)]
  refine ⟨M, _, Φ, Ψ, hM, hMa, ?_, fun z hz => by simpa [Φ] using (hLog z hz).symm⟩
  refine ⟨hΦ, hΨ.2.1, hΦm, hΨ.2.2.2.1, ?_, ?_⟩
  · intro z hz
    rw [← hEq hz]
    exact hΨ.2.2.2.2.1 hz
  · intro w hw
    rw [← hEq (show Ψ w ∈ C from hΨ.2.2.2.1 hw)]
    exact hΨ.2.2.2.2.2 hw

end HiPuncture

open Set DiskSpec HiDiscreteAffineSpec HiPuncture HiRescaledSpec

theorem rescaledFiberPuncture_conditional :
    HiActionSpec.rescaledFiberGroup_fibers_type →
    HiActionSpec.rescaledFiberGroup_geometry_type →
    HiInnerSpec.rescaledFiberInner_type →
    HiPunctureSpec.rescaledFiberPuncture_type := by
  intro fibers geometry inner d f u h α hp h₀ hα a ha ha'
  let C := h.positiveComponent α
  let U := h.kernel ∩ h.F ⁻¹' disk 0 α
  have hCsub : C ⊆ U := connectedComponentIn_subset _ _
  have hF : HolomorphicOn h.kernel h.F := hp.1.2.2.2.2.2.2.1.1
  have hFc : ContinuousOn h.F h.kernel := fun z hz => (hF.2 z hz).continuousAt.continuousWithinAt
  have hU : IsOpen U := hFc.isOpen_inter_preimage hF.1 Metric.isOpen_ball
  have hK₀ : (0 : ℂ) ∈ h.kernel := mem_connectedComponentIn hp.1.2.2.2.1.2.1
  have h₀C : (0 : ℂ) ∈ C := mem_connectedComponentIn
    (show (0 : ℂ) ∈ U from ⟨hK₀, mem_ball_zero_iff.mpr h₀⟩)
  have hC : IsDomain C := ⟨⟨0, h₀C⟩, hU.connectedComponentIn,
    isPreconnected_connectedComponentIn⟩
  have hsc := positiveSourceSimplyConnected h hp α h₀ hα
  have hm : MapsTo h.F C (disk 0 α) := fun z hz => (hCsub hz).2
  have hproper : C ≠ univ := by
    intro he
    have hdi : Differentiable ℂ h.F := fun z => hF.2 z (hCsub (he ▸ mem_univ z)).1
    have hr : range h.F ⊆ disk 0 α := by
      rintro _ ⟨z, rfl⟩
      exact hm (he ▸ mem_univ z)
    obtain ⟨c, hc⟩ := hdi.exists_eq_const_of_bounded (Metric.isBounded_ball.subset hr)
    obtain ⟨z, _, w, _, hn⟩ := hp.1.2.2.2.2.2.2.2.1
    exact hn (by simp [hc])
  obtain ⟨φ, ψ, hψ, _⟩ := normalized_riemann_pair C hC hsc hproper 0 h₀C
  have hce : HiActionSpec.rescaledFiberDomain_value h α = C := by
    simp [HiActionSpec.rescaledFiberDomain_value, hp.2.1, C]
  have hgeom := geometry (h := h) α (Or.inl hp) (fun _ => ⟨h₀, hα⟩)
  have hfib := fibers (h := h) α (Or.inl hp) (fun _ => ⟨h₀, hα⟩)
  dsimp only at hgeom hfib
  rw [hce] at hgeom hfib
  obtain ⟨_, hid, hmul, hinv, hd, _, _⟩ := hgeom
  let Γ := fiberPermGroup C h.F hid hmul hinv
  have hΓ : IsDiscreteRealAffineGroupOn C Γ := fiberPermGroup_discrete hd
  have hpres : ∀ g ∈ Γ, ∀ z ∈ C, h.F (g z) = h.F z := by
    rintro g ⟨p, hp, he⟩ z hz
    rw [he]
    exact (hp.2.2 hz).symm
  have htrans : ∀ z ∈ C, ∀ w ∈ C, h.F z = h.F w → ∃ g ∈ Γ, g z = w := by
    intro z hz w hw he
    obtain ⟨p, hp, hzw⟩ := (hfib.1 z hz w hw he).1
    exact ⟨affinePerm p.1 p.2 hp.1, ⟨p, hp, affinePerm_apply _ _ _⟩, hzw⟩
  have hψ' := pair_symm hψ
  exact puncture ((norm_nonneg _).trans_lt h₀) hC hsc hproper
    ⟨hC.2.1, fun z hz => hF.2 z (hCsub hz).1⟩ hm hΓ hpres htrans hψ'
    (inner (h := h) α hp h₀ hα ψ φ hψ').2.2 ha ha'

end YeChenII

theorem _root_.«YeChenII».«rescaledFiberPuncture» : _root_.«YeChenII».«HiPunctureSpec».«rescaledFiberPuncture_type» :=
  @_root_.«YeChenII».«rescaledFiberPuncture_conditional» (@_root_.«YeChenII».«rescaledFiberGroup_fibers») (@_root_.«YeChenII».«rescaledFiberGroup_geometry») (@_root_.«YeChenII».«rescaledFiberInner»)
