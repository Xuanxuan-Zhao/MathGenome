import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Cusp
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ArrayMetric
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section

open Set
open scoped Real

namespace YeChenExp

open Specs.YeChenExp.Cusp
open private hyperbolicComponent_of_two_omissions from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ArrayMetric

private theorem density_contract_on {U V : Set ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hu : IsHyperbolicComponent U z) (hv : IsHyperbolicComponent V (f z))
    (hz : z ∈ U) (hf : ∀ w ∈ U, DifferentiableAt ℂ f w) (hm : MapsTo f U V) :
    hyperbolicDensity V (f z) * ‖deriv f z‖ ≤ hyperbolicDensity U z := by
  have hc : ContinuousOn f U := fun w hw => (hf w hw).continuousAt.continuousWithinAt
  apply hyperbolicDensity_contract hu hv
    ⟨hu.1.connectedComponentIn, fun w hw => hf w (connectedComponentIn_subset U z hw)⟩
  intro w hw
  apply connectedComponentIn_mono (f z) (mapsTo_iff_image_subset.mp hm)
  exact hc.image_connectedComponentIn_subset hz (mem_image_of_mem _ hw)

private theorem complex_rank_gt_one : 1 < Module.rank ℝ ℂ :=
  Complex.rank_real_complex ▸ Nat.one_lt_ofNat

private theorem twicePunctured_density_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ ({0, 1} : Set ℂ)ᶜ,
      c / (‖z‖ * (1 + |Real.log ‖z‖|)) ≤ hyperbolicDensity ({0, 1} : Set ℂ)ᶜ z := by
  let V : Set ℂ := ({0, 1} : Set ℂ)ᶜ
  let W : Set ℂ := Complex.exp ⁻¹' V
  have hoV : IsOpen V := ((finite_singleton (1 : ℂ)).insert 0).isClosed.isOpen_compl
  have hoW : IsOpen W := Complex.continuous_exp.isOpen_preimage V hoV
  let a : ℤ → ℂ := fun n => (n : ℂ) * (2 * π * Complex.I)
  have hW : W = (range a)ᶜ := by
    ext w
    have he : Complex.exp w = 1 ↔ w ∈ range a := by
      simpa [a, mem_range, eq_comm] using
        (Complex.exp_eq_one_iff (x := w))
    change Complex.exp w ∈ V ↔ w ∈ (range a)ᶜ
    simp [V, Complex.exp_ne_zero, he]
  have hcW : IsConnected W := hW ▸
    (countable_range a).isConnected_compl_of_one_lt_rank complex_rank_gt_one
  have hcV : IsConnected V :=
    ((finite_singleton (1 : ℂ)).insert 0).countable.isConnected_compl_of_one_lt_rank
      complex_rank_gt_one
  have hm : MapsTo Complex.exp W V := fun _ hw => hw
  have hsurj : Function.Surjective (hm.restrict Complex.exp W V) := by
    intro w
    have h0 : w.val ≠ 0 := fun h => by simpa [V, h] using w.property
    have he := Complex.exp_log h0
    exact ⟨⟨w.val.log, by change w.val.log.exp ∈ V; rw [he]; exact w.property⟩,
      Subtype.ext he⟩
  have htop : IsCoveringMap (hm.restrict Complex.exp W V) := by
    have M : IsCoveringMapOn Complex.exp V :=
      Complex.isCoveringMapOn_exp.mono (fun w hw => by
        simpa [V, and_comm] using (show w ≠ 0 from fun h => by simp [V, h] at hw))
    exact M.isCoveringMap_restrictPreimage
  have hp : PlaneHolomorphicCover W V Complex.exp :=
    Cover.plane_cover_of_noncritical hoV
      ⟨⟨hoW, fun w _ => Complex.differentiable_exp w⟩,
        fun w _ => by rw [Complex.deriv_exp]; exact Complex.exp_ne_zero w⟩ hm hsurj htop
  have harray (n : ℤ) : (0 : ℂ) + (0 + 2 * π * (n : ℝ) : ℝ) * Complex.I ∉ W := by
    rw [hW]
    refine notMem_compl_iff.mpr ⟨n, ?_⟩
    push_cast [a]
    ring
  obtain ⟨c, hc, hbound⟩ := hyperbolicDensity_vertical_array
  refine ⟨c, hc, ?_⟩
  intro z hz
  have h0 : z ≠ 0 := fun h => by simp [h] at hz
  have he := Complex.exp_log h0
  have hw : z.log ∈ W := by change z.log.exp ∈ V; rw [he]; exact hz
  have hne : a 0 ≠ a 1 := by simp [a, Real.pi_ne_zero]
  have hh : IsHyperbolicComponent W z.log :=
    hyperbolicComponent_of_two_omissions hoW hne
      (by rw [hW]; exact notMem_compl_iff.mpr (mem_range_self _))
      (by rw [hW]; exact notMem_compl_iff.mpr (mem_range_self _)) hw
  have hpc : PlaneHolomorphicCover (connectedComponentIn W z.log)
      (connectedComponentIn V z.log.exp) Complex.exp := by
    rw [hcW.2.connectedComponentIn hw, hcV.2.connectedComponentIn (hm hw)]
    exact hp
  have hd := hyperbolicDensity_pullback_cover hoV hh hpc
  rw [Complex.deriv_exp, he] at hd
  have hl := hbound hoW harray z.log hw
  rw [sub_zero, Complex.log_re, ← hd] at hl
  change _ ≤ hyperbolicDensity V z
  rw [mul_comm ‖z‖, ← div_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr h0)).mpr hl

theorem hyperbolicDensity_finite_cusp : hyperbolicDensity_finite_cusp_type := by
  intro U p q ho hpq hp hq hpuncture
  obtain ⟨R, hR, hsub⟩ := hpuncture
  obtain ⟨c, hc, hlower⟩ := twicePunctured_density_lower
  let D := ‖q - p‖
  have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
  let L := 1 + |Real.log D| + 2 * |Real.log R|
  let ε := min (R / 2) (min (Real.exp (-L)) (1 / 2))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (Real.exp_pos _) (by norm_num))
  have hεR : ε ≤ R / 2 := min_le_left _ _
  have hεL : ε ≤ Real.exp (-L) := (min_le_right _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, c / 2, 2, hε, by linarith, by positivity, by norm_num, ?_⟩
  intro z hr hrε
  let r := ‖z - p‖
  change 0 < r at hr
  change r < ε at hrε
  have hrR : r < R := by linarith
  have hzU := hsub (show z ∈ {z : ℂ | 0 < ‖z - p‖ ∧ ‖z - p‖ < R} from ⟨hr, hrR⟩)
  have hlog : Real.log r < -L := by
    apply Real.log_lt_iff_lt_exp hr |>.mpr
    exact hrε.trans_le hεL
  have hL : 1 ≤ L := by dsimp [L]; linarith [abs_nonneg (Real.log D), abs_nonneg (Real.log R)]
  have hlogr : 0 < -Real.log r := by linarith
  have hlogrepr : Real.log (1 / r) = -Real.log r := by rw [one_div, Real.log_inv]
  have hu := hyperbolicComponent_of_two_omissions ho hpq hp hq hzU
  refine ⟨hzU, ?_, ?_⟩
  · let V : Set ℂ := ({0, 1} : Set ℂ)ᶜ
    let f : ℂ → ℂ := fun w => (w - p) / (q - p)
    have hΔ : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
    have hf (w : ℂ) : HasDerivAt f (1 / (q - p)) w :=
      ((hasDerivAt_id w).sub_const p).div_const _
    have hm : MapsTo f U V := by
      intro w hw
      have hw0 : w - p ≠ 0 := sub_ne_zero.mpr (fun e => hp (e ▸ hw))
      have hw1 : (w - p) / (q - p) ≠ 1 := by
        intro e
        have e' : w - p = q - p := by simpa using (div_eq_iff hΔ).mp e
        exact hq (sub_left_inj.mp e' ▸ hw)
      simpa [f, V, div_ne_zero hw0 hΔ] using hw1
    have hoV : IsOpen V := ((finite_singleton (1 : ℂ)).insert 0).isClosed.isOpen_compl
    have hv := hyperbolicComponent_of_two_omissions hoV zero_ne_one
      (show (0 : ℂ) ∉ V by simp [V]) (show (1 : ℂ) ∉ V by simp [V]) (hm hzU)
    have hcontract := density_contract_on hu hv hzU (fun w _ => (hf w).differentiableAt) hm
    rw [(hf z).deriv, norm_div, norm_one, ← div_eq_mul_one_div] at hcontract
    change hyperbolicDensity V (f z) / D ≤ hyperbolicDensity U z at hcontract
    have hnorm : ‖f z‖ = r / D := norm_div _ _
    have hest := div_le_div_of_nonneg_right (hlower (f z) (hm hzU)) hD.le
    rw [hnorm, Real.log_div hr.ne' hD.ne', div_div] at hest
    have habs : 1 + |Real.log r - Real.log D| ≤ 2 * (-Real.log r) := by
      have ht := abs_sub_le (Real.log r) 0 (Real.log D)
      rw [sub_zero, zero_sub, abs_neg, abs_of_neg (neg_pos.mp hlogr)] at ht
      dsimp [L] at hlog
      linarith [abs_nonneg (Real.log R)]
    have hden : (r / D * (1 + |Real.log r - Real.log D|)) * D =
        r * (1 + |Real.log r - Real.log D|) := by field_simp
    rw [hden] at hest
    have hmpos : 0 < r * (1 + |Real.log r - Real.log D|) :=
      mul_pos hr (by linarith [abs_nonneg (Real.log r - Real.log D)])
    change c / 2 / (r * Real.log (1 / r)) ≤ _
    rw [hlogrepr, div_div]
    exact (div_le_div_of_nonneg_left hc.le hmpos (by nlinarith)).trans
      (hest.trans hcontract)
  · let V : Set ℂ := {w | 0 < ‖w‖ ∧ ‖w‖ < R}
    let f : ℂ → ℂ := fun w => w + p
    have hoV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
    have hw : z - p ∈ V := ⟨hr, hrR⟩
    have hv : IsHyperbolicComponent V (z - p) :=
      hyperbolicComponent_of_two_omissions hoV (show (0 : ℂ) ≠ (R : ℂ) by
        exact_mod_cast hR.ne) (by simp [V]) (by simp [V, Complex.norm_real, abs_of_pos hR]) hw
    have hm : MapsTo f V U := fun w hw => hsub (by simpa [f] using (show 0 < ‖w‖ ∧ ‖w‖ < R from hw))
    have hf (w : ℂ) : HasDerivAt f 1 w := (hasDerivAt_id w).add_const p
    have he : f (z - p) = z := sub_add_cancel z p
    have hcontr := density_contract_on hv (show IsHyperbolicComponent U (f (z - p)) by
      rw [he]; exact hu) hw (fun w _ => (hf w).differentiableAt) hm
    rw [(hf _).deriv, norm_one, mul_one, he] at hcontr
    refine hcontr.trans ?_
    change hyperbolicDensity {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < R} (z - p) ≤ _
    have heρ : hyperbolicDensity V (z - p) = 1 / (‖z - p‖ * Real.log (R / ‖z - p‖)) :=
      hyperbolicDensity_puncturedDisk hr hrR
    rw [heρ]
    change 1 / (r * Real.log (R / r)) ≤ 2 / (r * Real.log (1 / r))
    rw [Real.log_div hR.ne' hr.ne', hlogrepr]
    have hlow : -Real.log r ≤ 2 * (Real.log R - Real.log r) := by
      dsimp [L] at hlog
      linarith [neg_abs_le (Real.log R), abs_nonneg (Real.log D)]
    refine (div_le_div_iff₀ (mul_pos hr (by linarith)) (mul_pos hr hlogr)).mpr ?_
    nlinarith [mul_le_mul_of_nonneg_left hlow hr.le]


theorem hyperbolicDensity_infinite_cusp : hyperbolicDensity_infinite_cusp_type := by
  intro Z hZ htwo
  obtain ⟨p, hp, q, hq, hpq⟩ := htwo
  let f : ℂ → ℂ := fun z => (z - p)⁻¹
  let g : ℂ → ℂ := fun w => w⁻¹ + p
  let S := f '' (Z \ {p})
  let U := Zᶜ
  let V := (insert 0 S)ᶜ
  have hS : S.Finite := (hZ.subset sdiff_subset).image f
  have hoU : IsOpen U := hZ.isClosed.isOpen_compl
  have hoV : IsOpen V := (hS.insert 0).isClosed.isOpen_compl
  have h0S : (0 : ℂ) ∉ S := by
    rintro ⟨u, hu, he⟩
    have hu' : u ≠ p := hu.2
    exact (inv_ne_zero (sub_ne_zero.mpr hu')) he
  have hqS : f q ∈ S := ⟨q, ⟨hq, hpq.symm⟩, rfl⟩
  have hq0 : 0 ≠ f q := fun h => h0S (h ▸ hqS)
  have h0V : (0 : ℂ) ∉ V := by simp [V]
  have hqV : f q ∉ V := by simp [V, hqS]
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hS.isClosed.isOpen_compl 0 h0S
  have hlocal : {w : ℂ | 0 < ‖w - 0‖ ∧ ‖w - 0‖ < R} ⊆ V := by
    intro w hw
    have hw0 : w ≠ 0 := by
      have := hw.1
      simpa [sub_zero, norm_pos_iff] using this
    have hwS : w ∉ S := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hw.2)
    simpa [V, hw0] using hwS
  obtain ⟨ε, c, C, hε, _, hc, hC, hcmp⟩ :=
    hyperbolicDensity_finite_cusp hoV hq0 h0V hqV ⟨R, hR, hlocal⟩
  have hfg (w : ℂ) : f (g w) = w := by simp [f, g]
  have hgf (z : ℂ) : g (f z) = z := by simp [f, g]
  have hfm : MapsTo f U V := by
    intro z hz
    have hz' : z ≠ p := fun h => hz (h.symm ▸ hp)
    have hfz : f z ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hz')
    have hfS : f z ∉ S := by
      rintro ⟨w, hw, he⟩
      have hwz : w = z := by simpa only [hgf] using congrArg g he
      exact hz (hwz ▸ hw.1)
    simpa [V, hfz] using hfS
  have hgm : MapsTo g V U := by
    intro w hw hgw
    have hw0 : w ≠ 0 := fun he => h0V (he ▸ hw)
    have hgp : g w ≠ p := by simpa [g] using inv_ne_zero hw0
    exact hw (Or.inr ⟨g w, ⟨hgw, hgp⟩, hfg w⟩)
  have hf' {z : ℂ} (hz : z ≠ p) :
      HasDerivAt f (-((z - p) ^ 2)⁻¹) z := by
    simpa [f, Function.comp_def] using
      (hasDerivAt_inv (sub_ne_zero.mpr hz)).comp z ((hasDerivAt_id z).sub_const p)
  have hg' {w : ℂ} (hw : w ≠ 0) : HasDerivAt g (-(w ^ 2)⁻¹) w :=
    (hasDerivAt_inv hw).add_const p
  refine ⟨4 + 2 * ‖p‖ + 2 / ε, c / 4, 4 * C, ?_, by positivity, by positivity, ?_⟩
  · linarith [norm_nonneg p, div_pos (by norm_num : (0 : ℝ) < 2) hε]
  intro z hz
  let s := ‖z - p‖
  let t := ‖z‖
  change 4 + 2 * ‖p‖ + 2 / ε < t at hz
  have hpos := div_pos (by norm_num : (0 : ℝ) < 2) hε
  have ht : 4 < t := by linarith [norm_nonneg p]
  have hst₁ : t / 2 ≤ s := by
    have hn : t ≤ s + ‖p‖ := by simpa only [sub_add_cancel] using norm_add_le (z - p) p
    linarith
  have hst₂ : s ≤ 2 * t := by
    have hn : s ≤ t + ‖p‖ := norm_sub_le _ _
    linarith
  have hs : 1 < s := by linarith
  have hz' : z ≠ p := fun he => by norm_num [s, he] at hs
  have hnorm : ‖f z‖ = s⁻¹ := norm_inv _
  have hsmall : s⁻¹ < ε := by
    have hlarge : ε⁻¹ < s := by
      rw [← one_div]
      have hsplit : 2 / ε = 2 * (1 / ε) := by ring
      rw [hsplit] at hz
      linarith [norm_nonneg p]
    simpa only [inv_inv] using (inv_lt_inv₀ (by linarith : 0 < s) (inv_pos.mpr hε)).mpr hlarge
  obtain ⟨hw, hlow, hupp⟩ := hcmp (f z)
    (by rw [sub_zero, hnorm]; positivity) (by rwa [sub_zero, hnorm])
  have hzU : z ∈ U := hgf z ▸ hgm hw
  have hu := hyperbolicComponent_of_two_omissions hoU hpq (notMem_compl_iff.mpr hp) (notMem_compl_iff.mpr hq) hzU
  have hv := hyperbolicComponent_of_two_omissions hoV hq0 h0V hqV hw
  have hdf := density_contract_on hu hv hzU
    (fun u (hu : u ∈ U) => (hf' (show u ≠ p from fun h => hu (h.symm ▸ hp))).differentiableAt) hfm
  have hdg := density_contract_on hv (show IsHyperbolicComponent U (g (f z)) by
    rw [hgf]; exact hu) hw (fun w hw => (hg' (fun he => h0V (he ▸ hw))).differentiableAt) hgm
  have hdf' : hyperbolicDensity V (f z) / s ^ 2 ≤ hyperbolicDensity U z := by
    simpa only [(hf' hz').deriv, norm_neg, norm_inv, norm_pow, div_eq_mul_inv, s] using hdf
  have hdg' : hyperbolicDensity U z * s ^ 2 ≤ hyperbolicDensity V (f z) := by
    simpa only [hgf, (hg' (show f z ≠ 0 from inv_ne_zero (sub_ne_zero.mpr hz'))).deriv, norm_neg, norm_inv,
      norm_pow, hnorm, inv_pow, inv_inv] using hdg
  have heq : hyperbolicDensity U z = hyperbolicDensity V (f z) / s ^ 2 :=
    le_antisymm ((le_div_iff₀ (by positivity)).mpr hdg') hdf'
  have hslog : 0 < Real.log s := Real.log_pos hs
  have htlog : 0 < Real.log t := Real.log_pos (by linarith)
  have hlog₁ : Real.log t / 2 ≤ Real.log s := by
    have hmono := Real.log_le_log (by positivity : 0 < t / 2) hst₁
    rw [Real.log_div (by positivity) (by norm_num)] at hmono
    have h4 := Real.log_le_log (by norm_num : (0 : ℝ) < 4) ht.le
    have he : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [he] at h4
    linarith
  have hlog₂ : Real.log s ≤ 2 * Real.log t := by
    have hmono := Real.log_le_log (by positivity : 0 < s) hst₂
    rw [Real.log_mul (by norm_num) (by positivity)] at hmono
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ t by linarith)]
  have hnormDen : ‖f z - 0‖ * Real.log (1 / ‖f z - 0‖) = s⁻¹ * Real.log s := by
    rw [sub_zero, hnorm, one_div, inv_inv]
  rw [hnormDen] at hlow hupp
  have heDen : s⁻¹ * Real.log s * s ^ 2 = s * Real.log s := by
    field_simp
  have hl := div_le_div_of_nonneg_right hlow (sq_nonneg s)
  have hh := div_le_div_of_nonneg_right hupp (sq_nonneg s)
  rw [div_div, heDen, ← heq] at hl
  rw [div_div, heDen, ← heq] at hh
  have hden₁ : (t * Real.log t) / 4 ≤ s * Real.log s := by
    have hm := mul_le_mul hst₁ hlog₁ (by positivity : 0 ≤ Real.log t / 2) (by positivity : 0 ≤ s)
    linarith
  have hden₂ : s * Real.log s ≤ 4 * (t * Real.log t) := by
    have hm := mul_le_mul hst₂ hlog₂ hslog.le (by positivity : 0 ≤ 2 * t)
    linarith
  change z ∈ U ∧ _ / (t * Real.log t) ≤ _ ∧ _ ≤ _ / (t * Real.log t)
  refine ⟨hzU, ?_, ?_⟩
  · rw [div_div]
    exact (div_le_div_of_nonneg_left hc.le (mul_pos (by positivity) hslog)
      (by linarith)).trans hl
  · apply hh.trans
    apply (div_le_div_iff₀ (mul_pos (by positivity) hslog) (mul_pos (by positivity) htlog)).mpr
    have hm := mul_le_mul_of_nonneg_left hden₁ hC.le
    nlinarith only [hm]

theorem hyperbolicDensity_two_punctures_bounded :
    hyperbolicDensity_two_punctures_bounded_type := by
  intro p q hpq R
  let U : Set ℂ := ({p, q} : Set ℂ)ᶜ
  have ho : IsOpen U := ((finite_singleton q).insert p).isClosed.isOpen_compl
  have hp : p ∉ U := by simp [U]
  have hq : q ∉ U := by simp [U]
  have hlocal (a b : ℂ) (hab : a ≠ b) :
      ∃ r : ℝ, 0 < r ∧ {z : ℂ | 0 < ‖z - a‖ ∧ ‖z - a‖ < r} ⊆ ({a, b} : Set ℂ)ᶜ := by
    refine ⟨‖b - a‖, norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm), ?_⟩
    intro z hz
    have hza : z ≠ a := fun he => by
      have h := hz.1
      simp [he] at h
    have hzb : z ≠ b := fun he => by
      have h := hz.2
      simp [he] at h
    simpa using And.intro hza hzb
  obtain ⟨εp, cp, _Cp, hεp, hεp', hcp, _, hcp'⟩ :=
    hyperbolicDensity_finite_cusp ho hpq hp hq (hlocal p q hpq)
  obtain ⟨εq, cq, _Cq, hεq, hεq', hcq, _, hcq'⟩ :=
    hyperbolicDensity_finite_cusp ho hpq.symm hq hp (by
      simpa only [pair_comm q p] using hlocal q p hpq.symm)
  let K : Set ℂ := Metric.closedBall 0 R ∩
    ({z : ℂ | εp ≤ ‖z - p‖} ∩ {z : ℂ | εq ≤ ‖z - q‖})
  have hK : IsCompact K := (isCompact_closedBall 0 R).inter_right
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))
  have hKU : K ⊆ U := by
    intro w hw
    have hwp : w ≠ p := fun he => by
      have h := hw.2.1
      simp [he] at h
      linarith
    have hwq : w ≠ q := fun he => by
      have h := hw.2.2
      simp [he] at h
      linarith
    simpa [U] using And.intro hwp hwq
  have hh (z : ℂ) (hz : z ∈ U) : IsHyperbolicComponent U z :=
    hyperbolicComponent_of_two_omissions ho hpq hp hq hz
  obtain ⟨c, hc, hcK⟩ := hK.exists_forall_le'
    ((hyperbolicDensity_contDiffOn ho hh).continuousOn.mono hKU)
    (fun z hz => hyperbolicDensity_pos (hh z (hKU hz)))
  have hsmall {r k : ℝ} (hr : 0 < r) (hr1 : r < 1) (hk : 0 < k) :
      k ≤ k / (r * Real.log (1 / r)) := by
    have h1 : 1 < 1 / r := (lt_div_iff₀ hr).mpr (by simpa using hr1)
    rw [le_div_iff₀ (mul_pos hr (Real.log_pos h1))]
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / r)
    have hm := mul_le_mul_of_nonneg_left hlog hr.le
    have he : r * (1 / r - 1) = 1 - r := by field_simp
    rw [he] at hm
    nlinarith only [mul_le_mul_of_nonneg_left (show r * Real.log (1 / r) ≤ 1 by linarith) hk.le]
  refine ⟨min c (min cp cq), lt_min hc (lt_min hcp hcq), ?_⟩
  intro z hz hzR
  have hzne : z ≠ p ∧ z ≠ q := by simpa using hz
  by_cases hpz : ‖z - p‖ < εp
  · have hpos : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne.1)
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans
      ((hsmall hpos (hpz.trans hεp') hcp).trans (hcp' z hpos hpz).2.1)
  by_cases hqz : ‖z - q‖ < εq
  · have hpos : 0 < ‖z - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne.2)
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans
      ((hsmall hpos (hqz.trans hεq') hcq).trans (hcq' z hpos hqz).2.1)
  exact (min_le_left _ _).trans (hcK z
    ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hzR, le_of_not_gt hpz, le_of_not_gt hqz⟩)

end YeChenExp
