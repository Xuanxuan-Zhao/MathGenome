import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CRestrict
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLossDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Metric D12Complex

namespace YeChenExp

open private pair_norm_deriv_mul from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk

private theorem koebeFunction_univalent :
    UnivalentOn unitDisk (fun w : ℂ => w / (1 - w) ^ 2) := by
  have hden {w : ℂ} (hw : w ∈ unitDisk) : 1 - w ≠ 0 := by
    have hn : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    intro he
    have ew : w = 1 := (sub_eq_zero.mp he).symm
    simp [ew] at hn
  refine ⟨⟨isOpen_ball, fun w hw => ?_⟩, ?_⟩
  · exact differentiableAt_id.div ((differentiableAt_const _ |>.sub differentiableAt_id).pow 2)
      (pow_ne_zero _ (hden hw))
  · intro a ha b hb hab
    have he := (div_eq_div_iff (pow_ne_zero 2 (hden ha))
      (pow_ne_zero 2 (hden hb))).mp hab
    -- The second factor cannot vanish on the disk.
    have hf : (a - b) * (1 - a * b) = 0 := by linear_combination he
    rcases mul_eq_zero.mp hf with hd | hd
    · exact sub_eq_zero.mp hd
    · have hn : ‖a‖ * ‖b‖ < 1 :=
        (mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.mp hb).le).trans_lt
          (mem_ball_zero_iff.mp ha)
      have heq : a * b = 1 := (sub_eq_zero.mp hd).symm
      rw [← norm_mul, heq, norm_one] at hn
      exact (lt_irrefl _ hn).elim

private theorem koebeFunction_deriv :
    HasDerivAt (fun w : ℂ => w / (1 - w) ^ 2) 1 0 := by
  have h := (hasDerivAt_id (0 : ℂ)).div
    (((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (0 : ℂ))).pow 2)
    (by simp)
  change HasDerivAt (fun w : ℂ => w / (1 - w) ^ 2) _ 0 at h
  simpa using h

private theorem koebe_growth_upper_scaled {f : ℂ → ℂ}
    (hf : UnivalentOn unitDisk f) (hf0 : f 0 = 0) (hd : deriv f 0 ≠ 0)
    {w : ℂ} (hw : w ∈ unitDisk) :
    ‖f w‖ ≤ ‖deriv f 0‖ * (‖w‖ / (1 - ‖w‖) ^ 2) := by
  let c := deriv f 0
  let F := fun t => c⁻¹ * f t
  have hF : UnivalentOn unitDisk F :=
    ⟨⟨hf.1.1, fun t ht => (hf.1.2 t ht).const_mul _⟩,
      fun _ hx _ hy he => hf.2 hx hy (mul_left_cancel₀ (inv_ne_zero hd) he)⟩
  have hF0 : F 0 = 0 := by simp [F, hf0]
  have hF' : deriv F 0 = 1 := by
    have h := ((hf.1.2 0 (mem_ball_self zero_lt_one)).hasDerivAt.const_mul c⁻¹).deriv
    exact h.trans (inv_mul_cancel₀ hd)
  have h := (koebe_growth F hF hF0 hF' w hw).2
  change ‖c⁻¹ * f w‖ ≤ _ at h
  rw [norm_mul, norm_inv, ← div_eq_inv_mul] at h
  simpa [mul_comm] using (div_le_iff₀ (norm_pos_iff.mpr hd)).mp h

private theorem X_neg_log {r : ℝ} (hr : 0 < r) :
    X (-Real.log r) = (1 - r) ^ 2 / (4 * r) := by
  let e := Real.exp (Real.log r / 2)
  have he : 0 < e := Real.exp_pos _
  have he2 : e ^ 2 = r := by
    rw [pow_two]
    change Real.exp (Real.log r / 2) * Real.exp (Real.log r / 2) = r
    rw [← Real.exp_add, show Real.log r / 2 + Real.log r / 2 = Real.log r by ring,
      Real.exp_log hr]
  change Real.sinh (-Real.log r / 2) ^ 2 = _
  rw [Real.sinh_eq, neg_div, neg_neg, Real.exp_neg]
  change ((e⁻¹ - e) / 2) ^ 2 = _
  have heq : (e⁻¹ - e) / 2 = (1 - r) / (2 * e) := by
    rw [← he2]
    field_simp
  rw [heq, div_pow, mul_pow, he2]
  norm_num

private theorem restriction_in_disk {h : ℂ → ℂ} (hh : UnivalentOn unitDisk h)
    (hm : MapsTo h unitDisk unitDisk) (h0 : h 0 = 0) (hd : deriv h 0 ≠ 0)
    {w : ℂ} (hw : w ∈ unitDisk) (hw₀ : w ≠ 0) :
    X (-Real.log ‖w‖) ≤ ‖deriv h 0‖ * X (-Real.log ‖h w‖) := by
  have hz : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hv₀ : h w ≠ 0 := fun he => hw₀ (hh.2 hw hz (he.trans h0.symm))
  -- Rotate the target so the image of the marked point is on the positive radius.
  let a : ℂ := (‖h w‖ : ℂ) / h w
  have ha : ‖a‖ = 1 := by simp [a, norm_ne_zero_iff.mpr hv₀]
  have ha₀ : a ≠ 0 := by intro he; simp [he] at ha
  let g := fun t => a * h t
  have hg : UnivalentOn unitDisk g :=
    ⟨⟨hh.1.1, fun t ht => (hh.1.2 t ht).const_mul _⟩,
      fun _ hx _ hy he => hh.2 hx hy (mul_left_cancel₀ ha₀ he)⟩
  have hgm : MapsTo g unitDisk unitDisk := by
    intro t ht
    exact mem_ball_zero_iff.mpr (by simpa [g, norm_mul, ha] using
      (mem_ball_zero_iff.mp (hm ht)))
  have hg0 : g 0 = 0 := by simp [g, h0]
  have hgw : g w = (‖h w‖ : ℂ) := by
    change (‖h w‖ : ℂ) / h w * h w = _
    exact div_mul_cancel₀ _ hv₀
  let k : ℂ → ℂ := fun t => t / (1 - t) ^ 2
  let f := k ∘ g
  have hk : UnivalentOn unitDisk k := koebeFunction_univalent
  have hf : UnivalentOn unitDisk f :=
    ⟨⟨hh.1.1, fun t ht => (hk.1.2 _ (hgm ht)).comp t (hg.1.2 t ht)⟩,
      hk.2.comp hg.2 hgm⟩
  have hf0 : f 0 = 0 := by simp [f, k, hg0]
  have hg' : HasDerivAt g (a * deriv h 0) 0 :=
    (hh.1.2 0 hz).hasDerivAt.const_mul a
  have hf' : deriv f 0 = a * deriv h 0 := by
    have hkg : HasDerivAt k 1 (g 0) := hg0.symm ▸ koebeFunction_deriv
    simpa [f] using (hkg.comp 0 hg').deriv
  have hnorm : ‖deriv f 0‖ = ‖deriv h 0‖ := by rw [hf', norm_mul, ha, one_mul]
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw₀
  have hs : 0 < ‖h w‖ := norm_pos_iff.mpr hv₀
  have hr' : 0 < 1 - ‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw)
  have hs' : 0 < 1 - ‖h w‖ := sub_pos.mpr (mem_ball_zero_iff.mp (hm hw))
  have hfw : ‖f w‖ = ‖h w‖ / (1 - ‖h w‖) ^ 2 := by
    change ‖k (g w)‖ = _
    rw [hgw]
    simp [k, norm_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, abs_of_pos hs']
  have hgrowth := koebe_growth_upper_scaled hf hf0
    (by rw [hf']; exact mul_ne_zero ha₀ hd) hw
  rw [hnorm, hfw] at hgrowth
  have hbound := (div_le_div_iff₀ (sq_pos_of_pos hs') (sq_pos_of_pos hr')).mp
    (show ‖h w‖ / (1 - ‖h w‖) ^ 2 ≤ (‖deriv h 0‖ * ‖w‖) / (1 - ‖w‖) ^ 2
      by rwa [mul_div_assoc])
  rw [X_neg_log hr, X_neg_log hs, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    (1 - ‖w‖) ^ 2 * (4 * ‖h w‖) =
        4 * (‖h w‖ * (1 - ‖w‖) ^ 2) := by ring
    _ ≤ 4 * ((‖deriv h 0‖ * ‖w‖) * (1 - ‖h w‖) ^ 2) := by gcongr
    _ = (‖deriv h 0‖ * (1 - ‖h w‖) ^ 2) * (4 * ‖w‖) := by ring

theorem cost_of_restriction : Specs.YeChenExp.CRestrict.cost_of_restriction_type := by
  intro Y V z p hYo hYs hYp hVo hVs hVp hYV hz hpz
  have hY := isRiemannComponent_of_domain hYo hYs hYp hz
  have hV := isRiemannComponent_of_domain hVo hVs hVp (hYV hz)
  by_cases hp : p ∈ connectedComponentIn Y z
  · let ψY := (normalizedRiemannPair Y z).1
    let φY := (normalizedRiemannPair Y z).2
    let ψV := (normalizedRiemannPair V z).1
    let φV := (normalizedRiemannPair V z).2
    obtain ⟨_, hy, hy0, _⟩ := normalized_riemann_pair hY
    obtain ⟨_, hv, hv0, _⟩ := normalized_riemann_pair hV
    have hsub := connectedComponentIn_mono z hYV
    have hψ : MapsTo ψY unitDisk (connectedComponentIn V z) :=
      fun _ ht => hsub (hy.2.2.1 ht)
    let h := φV ∘ ψY
    have hh : UnivalentOn unitDisk h :=
      ⟨⟨isOpen_ball, fun t ht => (hv.2.1.2 _ (hψ ht)).comp t (hy.1.2 t ht)⟩,
        (hv.2.2.2.2.2.injOn).comp (hy.2.2.2.2.1.injOn) hψ⟩
    have hm : MapsTo h unitDisk unitDisk := hv.2.2.2.1.comp hψ
    have hz₀ : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
    have h0 : h 0 = 0 := by
      change φV (ψY 0) = 0
      rw [show ψY 0 = z from hy0, ← show ψV 0 = z from hv0]
      exact hv.2.2.2.2.1 hz₀
    have hr : ‖deriv h 0‖ = conformalRadius Y z / conformalRadius V z := by
      have hprod := pair_norm_deriv_mul hv hz₀
      rw [hv0] at hprod
      have hratio : ‖deriv φV z‖ = (conformalRadius V z)⁻¹ := by
        change ‖deriv φV z‖ = ‖deriv ψV 0‖⁻¹
        exact eq_inv_of_mul_eq_one_left hprod
      rw [show h = φV ∘ ψY from rfl,
        deriv_comp 0 (hv.2.1.2 _ (hψ hz₀)) (hy.1.2 0 hz₀), norm_mul,
        show ψY 0 = z from hy0, hratio, div_eq_inv_mul]
      rfl
    have hd : deriv h 0 ≠ 0 := norm_pos_iff.mp (by
      rw [hr]
      exact div_pos (conformalRadius_pos hY) (conformalRadius_pos hV))
    have hw : φY p ∈ unitDisk := hy.2.2.2.1 hp
    have hw₀ : φY p ≠ 0 := by
      intro he
      apply hpz
      calc
        p = ψY (φY p) := (hy.2.2.2.2.2 hp).symm
        _ = z := he ▸ hy0
    have hhwp : h (φY p) = φV p := congrArg φV (hy.2.2.2.2.2 hp)
    rw [planeGreen_eq_riemann hY hy hy0 hp hpz,
      planeGreen_eq_riemann hV hv hv0 (hsub hp) hpz, ← hr]
    change X (-Real.log ‖φY p‖) ≤ ‖deriv h 0‖ * X (-Real.log ‖φV p‖)
    rw [← hhwp]
    exact restriction_in_disk hh hm h0 hd hw hw₀
  · rw [planeGreen_zero hp]
    change Real.sinh (0 / 2) ^ 2 ≤ _
    simp only [zero_div, Real.sinh_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg _)

private theorem planeGreen_swap_domain {U : Set ℂ} {z p : ℂ}
    (ho : IsOpen U) (hs : IsSimplyConnected U) (hU : U ≠ univ) (hz : z ∈ U) :
    planeGreen U p z = planeGreen U z p := by
  by_cases hp : p ∈ U
  · exact (planeGreen_symm (isRiemannComponent_of_domain ho hs hU hz)
      (by rwa [hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hz])).symm
  · have hzp : z ∉ connectedComponentIn U p := by
      simp [connectedComponentIn_eq_empty hp]
    have hpz : p ∉ connectedComponentIn U z :=
      fun he => hp (connectedComponentIn_subset U z he)
    exact (planeGreen_zero hzp).trans (planeGreen_zero hpz).symm

theorem cost_of_restriction_zero : Specs.YeChenExp.CRestrict.cost_of_restriction_zero_type := by
  intro Y V z hYo hYs hYp hVo hVs hVp hYV hz hz₀
  change X (planeGreen Y 0 z) ≤ (conformalRadius Y z / conformalRadius V z) *
    X (planeGreen V 0 z)
  rw [planeGreen_swap_domain hYo hYs hYp hz, planeGreen_swap_domain hVo hVs hVp (hYV hz)]
  exact cost_of_restriction hYo hYs hYp hVo hVs hVp hYV hz (Ne.symm hz₀)

end YeChenExp
