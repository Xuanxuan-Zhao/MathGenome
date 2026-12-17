import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TowerFamily
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Zoom
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseSymmetry
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PowerCuts

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.TowerFamily

open ShiftSpec DecisionDataSpec ApproximationSpec NoiseSpec NoiseDataSpec
open PowerCutsSpec ZoomSpec PolynomialSpec ReadPhaseSpec PhaseModelSpec TowerFamilySpec

private theorem towerScale_small : Tendsto towerScale atTop smallScales := by
  apply tendsto_comap_iff.mpr
  have h := tendsto_inv_atTop_nhdsGT_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_PNat_val_atTop_atTop)
  simpa [towerScale, one_div, Function.comp_def] using h

private theorem logRatio {X R : ℕ → ℝ} {a : ℝ}
    (hX : Tendsto X atTop atTop) (hR : Tendsto R atTop atTop)
    (h : Tendsto (fun j => Real.log (X j) / Real.log (R j)) atTop (𝓝 a))
    (ha : a < 1) : ∀ᶠ j in atTop, X j ≤ R j := by
  filter_upwards [h.eventually (gt_mem_nhds ha), hX.eventually_gt_atTop 0,
    hR.eventually_gt_atTop 1] with j hj hXj hRj
  have hlog := (div_lt_iff₀ (Real.log_pos hRj)).mp hj
  exact (Real.log_le_log_iff (by positivity : 0 < X j) (by linarith : 0 < R j)).mp
    (by simpa using hlog.le)

private theorem roundCutoff {R : ℕ → Positive} {t X : ℕ → ℝ} {l : Positive} {v : ℝ}
    (hR : Tendsto (fun j => (R j : ℕ)) atTop atTop)
    (hX : Tendsto X atTop atTop) (ha : (towerScale l : ℝ) < 1)
    (hlog : Tendsto (fun j => Real.log (X j) / Real.log (R j : ℕ)) atTop
      (𝓝 (towerScale l : ℝ)))
    (hsmall : Tendsto (fun j => X j ^ ((l : ℕ) - 1) / |t j|) atTop (𝓝[>] 0))
    (hsigned : Tendsto (fun j => t j / X j ^ (l : ℕ)) atTop (𝓝 v)) :
    ∃ M : ℕ → Positive, (∀ᶠ j in atTop, (M j : ℕ) = ⌊X j⌋₊) ∧
      IsPowerCut R M (towerScale l) ∧ HasPolynomialScale l v M t := by
  let M (j : ℕ) : Positive := ⟨min (R j : ℕ) (max 1 ⌊X j⌋₊), by
    exact lt_min (R j).property (zero_lt_one.trans_le (le_max_left _ _))⟩
  have hR' : Tendsto (fun j => ((R j : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hR
  have hfloor : ∀ᶠ j in atTop, (M j : ℕ) = ⌊X j⌋₊ := by
    filter_upwards [logRatio hX hR' hlog ha, hX.eventually_ge_atTop 1] with j hj hj1
    dsimp [M]
    rw [max_eq_right ((Nat.le_floor_iff (by linarith)).mpr (by simpa using hj1))]
    exact min_eq_right (by exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ X j)).trans hj)
  have hratio : Tendsto (fun j => ((M j : ℕ) : ℝ) / X j) atTop (𝓝 1) := by
    have hdiff : Tendsto (fun j => (X j - (M j : ℕ)) / X j) atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ (tendsto_inv_atTop_zero.comp hX)
      filter_upwards [hfloor, hX.eventually_gt_atTop 0] with j hj hj0
      simp only [Function.comp_apply]
      rw [hj, Real.norm_eq_abs, abs_of_nonneg (div_nonneg
        (sub_nonneg.mpr (Nat.floor_le hj0.le)) hj0.le), ← one_div]
      exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (X j)]) hj0.le
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [hX.eventually_gt_atTop 0] with j hj
    field_simp
    ring
  have hlogratio : Tendsto (fun j => Real.log ((M j : ℕ) / X j)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log (x := 1) one_ne_zero).tendsto.comp hratio
  have hlogM : Tendsto (fun j => Real.log (M j : ℕ) / Real.log (R j : ℕ)) atTop
      (𝓝 (towerScale l : ℝ)) := by
    have h := hlog.add (hlogratio.div_atTop (Real.tendsto_log_atTop.comp hR'))
    apply (by simpa only [add_zero] using h : Tendsto _ _ _).congr'
    filter_upwards [hX.eventually_gt_atTop 0] with j hj
    have hm : ((M j : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply]
    rw [Real.log_div hm hj.ne', ← add_div]
    ring
  refine ⟨M, hfloor, ⟨hR, fun j => show (M j : ℕ) ≤ (R j : ℕ) from min_le_left _ _, hlogM⟩, ?_, ?_⟩
  · have h₀ : Tendsto (fun j => |t j| / X j ^ ((l : ℕ) - 1)) atTop atTop := by
      have h := hsmall.inv_tendsto_nhdsGT_zero
      change Tendsto (fun j => (X j ^ ((l : ℕ) - 1) / |t j|)⁻¹) atTop atTop at h
      simpa only [inv_div] using h
    have h₁ := (hratio.pow ((l : ℕ) - 1)).inv₀ (by simp)
    simp only [one_pow, inv_one] at h₁
    apply (h₁.pos_mul_atTop zero_lt_one h₀).congr'
    filter_upwards [hX.eventually_gt_atTop 0] with j hj
    have hm : ((M j : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [div_pow, inv_div]
    field_simp
  · have h := hsigned.div (hratio.pow (l : ℕ)) (by simp)
    simp only [one_pow, div_one] at h
    apply h.congr'
    filter_upwards [hX.eventually_gt_atTop 0] with j hj
    have hm : ((M j : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Pi.div_apply, div_pow]
    field_simp

private theorem logPower_div_rpow {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (z : Bool) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun j => (if z then Real.log (R j) else 1) ^ n / R j ^ a) atTop (𝓝 0) := by
  cases z
  · simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop ha).comp hR)
  · simpa only [ite_true, ← Real.rpow_natCast, Function.comp_def] using
      ((isLittleO_log_rpow_rpow_atTop (n : ℝ) ha).tendsto_div_nhds_zero.comp hR)

private theorem realCutoffLimits {R t : ℕ → ℝ} {l : Positive} {v ξ d : ℝ}
    (hR : Tendsto R atTop atTop)
    (hd : 0 < d) (hξ : ξ = -1 ∨ ξ = 1)
    (ht : Tendsto (fun j => t j / R j) atTop (𝓝 (ξ * d)))
    (hv : ξ * v > 0 ∨ v = 0) :
    let X (j : ℕ) := if v = 0 then |t j| ^ (towerScale l : ℝ) * Real.log (R j)
      else (|t j| / |v|) ^ (towerScale l : ℝ)
    Tendsto X atTop atTop ∧
    Tendsto (fun j => Real.log (X j) / Real.log (R j)) atTop (𝓝 (towerScale l : ℝ)) ∧
    Tendsto (fun j => X j ^ ((l : ℕ) - 1) / |t j|) atTop (𝓝[>] 0) ∧
    Tendsto (fun j => t j / X j ^ (l : ℕ)) atTop (𝓝 v) := by
  let a : ℝ := towerScale l
  let c : ℝ := if v = 0 then 1 else |v|
  let L (j : ℕ) : ℝ := if v = 0 then Real.log (R j) else 1
  let K (j : ℕ) := (|t j| / R j) / c
  let Y (j : ℕ) := (|t j| / c) ^ a
  let X (j : ℕ) := Y j * L j
  have ha : 0 < a := (towerScale l).property.1
  have hc : 0 < c := by dsimp [c]; split <;> simp_all [abs_pos]
  have hn : a * ((l : ℕ) : ℝ) = 1 := by
    dsimp [a, towerScale]
    field_simp
  have absξ : |ξ| = 1 := by rcases hξ with rfl | rfl <;> norm_num
  have hξsq : ξ * ξ = 1 := by rcases hξ with rfl | rfl <;> norm_num
  have hk : Tendsto K atTop (𝓝 (d / c)) := by
    have habs := ht.abs.div_const c
    rw [abs_mul, absξ, one_mul, abs_of_pos hd] at habs
    apply habs.congr'
    filter_upwards [hR.eventually_gt_atTop 0] with j hj
    simp [K, abs_div, abs_of_pos hj]
  have hKpos : ∀ᶠ j in atTop, 0 < K j := hk.eventually (lt_mem_nhds (div_pos hd hc))
  have heq : ∀ᶠ j in atTop, |t j| / c = K j * R j := by
    filter_upwards [hR.eventually_gt_atTop 0] with j hj
    dsimp [K]
    field_simp
  have hYeq : ∀ᶠ j in atTop, Y j = K j ^ a * R j ^ a := by
    filter_upwards [heq, hKpos, hR.eventually_gt_atTop 0] with j hj hk' hr
    dsimp [Y]
    rw [hj, Real.mul_rpow hk'.le hr.le]
  have hKpow : Tendsto (fun j => K j ^ a) atTop (𝓝 ((d / c) ^ a)) :=
    hk.rpow_const (Or.inl (ne_of_gt (div_pos hd hc)))
  have hY : Tendsto Y atTop atTop :=
    (hKpow.pos_mul_atTop (Real.rpow_pos_of_pos (div_pos hd hc) _) ((tendsto_rpow_atTop ha).comp hR)).congr'
      (Filter.EventuallyEq.symm hYeq)
  have hL : ∀ᶠ j in atTop, 1 ≤ L j := by
    filter_upwards [(Real.tendsto_log_atTop.comp hR).eventually_ge_atTop 1] with j hj
    by_cases hv0 : v = 0 <;> simp [L, hv0, show 1 ≤ Real.log (R j) from hj]
  have hX : Tendsto X atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hY
    filter_upwards [hL] with j hj
    exact le_mul_of_one_le_right (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hc.le) _) hj
  have hXeq : ∀ᶠ j in atTop, X j = (if v = 0 then |t j| ^ a * Real.log (R j)
      else (|t j| / |v|) ^ a) := by
    by_cases hv0 : v = 0 <;> simp [X, Y, L, c, hv0]
  suffices h : Tendsto X atTop atTop ∧
      Tendsto (fun j => Real.log (X j) / Real.log (R j)) atTop (𝓝 a) ∧
      Tendsto (fun j => X j ^ ((l : ℕ) - 1) / |t j|) atTop (𝓝[>] 0) ∧
      Tendsto (fun j => t j / X j ^ (l : ℕ)) atTop (𝓝 v) by
    exact ⟨h.1.congr' hXeq, h.2.1.congr' (hXeq.mono fun _ hj => by rw [hj]),
      h.2.2.1.congr' (hXeq.mono fun _ hj => by rw [hj]),
      h.2.2.2.congr' (hXeq.mono fun _ hj => by rw [hj])⟩
  have hYpow : ∀ j, Y j ^ (l : ℕ) = |t j| / c := by
    intro j
    rw [show Y j = (|t j| / c) ^ a from rfl,
      ← Real.rpow_mul_natCast (div_nonneg (abs_nonneg _) hc.le), hn, Real.rpow_one]
  have hYpos := hY.eventually_gt_atTop 0
  have htpos : ∀ᶠ j in atTop, 0 < |t j| := by
    filter_upwards [heq, hKpos, hR.eventually_gt_atTop 0] with j he hk' hr
    exact (div_pos_iff_of_pos_right hc).mp (he ▸ mul_pos hk' hr)
  refine ⟨hX, ?_, ?_, ?_⟩
  · have hlogR := Real.tendsto_log_atTop.comp hR
    have hklog := ((Real.continuousAt_log (ne_of_gt (div_pos hd hc))).tendsto.comp hk).div_atTop hlogR
    have hllog : Tendsto (fun j => Real.log (L j) / Real.log (R j)) atTop (𝓝 0) := by
      by_cases hv0 : v = 0
      · simpa [L, hv0, Function.comp_def] using
          Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlogR
      · simp [L, hv0]
    have hh := ((hklog.const_add 1).const_mul a).add hllog
    simp only [add_zero, mul_one] at hh
    apply hh.congr'
    filter_upwards [hYeq, hKpos, hL, hR.eventually_gt_atTop 1] with j hj hjk hjl hjr
    have hlog : Real.log (R j) ≠ 0 := (Real.log_pos hjr).ne'
    have hr : 0 < R j := by linarith
    have hlj : 0 < L j := by linarith
    simp only [Function.comp_apply]
    rw [show X j = Y j * L j from rfl, hj,
      Real.log_mul (by positivity) hlj.ne',
      Real.log_mul (Real.rpow_pos_of_pos hjk _).ne' (Real.rpow_pos_of_pos hr _).ne',
      Real.log_rpow hjk, Real.log_rpow hr]
    field_simp
    ring
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hLsmall : Tendsto (fun j => L j ^ ((l : ℕ) - 1) / R j ^ a) atTop (𝓝 0) := by
        by_cases hv0 : v = 0
        · simpa [L, hv0] using logPower_div_rpow hR true ((l : ℕ) - 1) ha
        · simpa [L, hv0] using logPower_div_rpow hR false ((l : ℕ) - 1) ha
      have h := hLsmall.div (hKpow.const_mul c) (by positivity)
      simp only [zero_div] at h
      apply h.congr'
      filter_upwards [hYeq, hYpos, htpos, hR.eventually_gt_atTop 0, hKpos] with j hy hy0 ht0 hr hk0
      have hn' : (l : ℕ) - 1 + 1 = (l : ℕ) := Nat.sub_add_cancel (l.property)
      have hmul : Y j ^ ((l : ℕ) - 1) * Y j = |t j| / c := by
        simpa only [← pow_succ, hn'] using hYpow j
      have hkne := (Real.rpow_pos_of_pos hk0 a).ne'
      have hrne := (Real.rpow_pos_of_pos hr a).ne'
      change (L j ^ ((l : ℕ) - 1) / R j ^ a) / (c * K j ^ a) = X j ^ ((l : ℕ) - 1) / |t j|
      rw [show X j = Y j * L j from rfl, mul_pow]
      rw [show Y j ^ ((l : ℕ) - 1) = (|t j| / c) / Y j from
        (eq_div_iff hy0.ne').2 hmul, hy]
      field_simp
    · filter_upwards [hL, hYpos, htpos] with j hjL hjY hjt
      exact div_pos (pow_pos (mul_pos hjY (zero_lt_one.trans_le hjL)) _) hjt
  · have hsign : ∀ᶠ j in atTop, t j / |t j| = ξ := by
      have h := ht.const_mul ξ
      rw [← mul_assoc, hξsq, one_mul] at h
      filter_upwards [h.eventually (lt_mem_nhds hd), hR.eventually_gt_atTop 0] with j hj hr
      have hs : 0 < ξ * t j :=
        (div_pos_iff_of_pos_right hr).mp (by simpa [mul_div_assoc] using hj)
      rcases hξ with rfl | rfl
      · have hneg : t j < 0 := by linarith
        rw [abs_of_neg hneg, div_neg, div_self hneg.ne]
      · have hpos : 0 < t j := by linarith
        rw [abs_of_pos hpos, div_self hpos.ne']
    have he : ∀ᶠ j in atTop, t j / X j ^ (l : ℕ) = ξ * c / L j ^ (l : ℕ) := by
      filter_upwards [hsign, htpos, hL] with j hj ht0 hLj
      rw [show X j = Y j * L j from rfl, mul_pow, hYpow, ← div_div,
        div_div_eq_mul_div, mul_comm (t j) c, mul_div_assoc, hj, mul_comm ξ]
    refine Tendsto.congr' (Filter.EventuallyEq.symm he) ?_
    by_cases hv0 : v = 0
    · rw [hv0]
      apply Tendsto.const_div_atTop
      have hlogpow : Tendsto (fun j : ℕ => Real.log (R j) ^ (l : ℕ)) atTop atTop :=
        (tendsto_pow_atTop (α := ℝ) l.property.ne').comp (Real.tendsto_log_atTop.comp hR)
      simpa only [L, ite_eq_left hv0] using hlogpow
    · have hcv : ξ * c = v := by
        have hs := hv.resolve_right hv0
        rcases hξ with rfl | rfl
        · have hvneg : v < 0 := by linarith
          simp [c, hv0, abs_of_neg hvneg]
        · have hvpos : 0 < v := by linarith
          simp [c, hv0, abs_of_pos hvpos]
      simp [L, hv0, hcv]

private theorem towerCutoffs {R : ℕ → Positive} {t : ℕ → ℝ} {l : Positive} {v ξ d : ℝ}
    (hl : 1 < (l : ℕ)) (hR : Tendsto (fun j => (R j : ℕ)) atTop atTop)
    (hd : 0 < d) (hξ : ξ = -1 ∨ ξ = 1)
    (ht : Tendsto (fun j => t j / ((R j : ℕ) : ℝ)) atTop (𝓝 (ξ * d)))
    (hv : ξ * v > 0 ∨ v = 0) :
    ∃ M : ℕ → Positive, (∀ᶠ j in atTop, (M j : ℕ) = ⌊towerCutoffReal l v (R j) (t j)⌋₊) ∧
      IsPowerCut R M (towerScale l) ∧ HasPolynomialScale l v M t := by
  obtain ⟨hX, hlog, hsmall, hsigned⟩ :=
    realCutoffLimits ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hR) hd hξ ht hv
  have ha : (towerScale l : ℝ) < 1 := by
    exact (div_lt_one (by positivity)).2 (by exact_mod_cast hl)
  exact roundCutoff hR hX ha hlog hsmall hsigned

private theorem firstPower_eq {g : Phase} {R : ℕ → Positive} {b : Positive}
    (hb : b ∈ decidedPowers g R)
    (hgroup : signedDecidedPowers g R = (AddSubgroup.zmultiples ((b : ℕ) : ℤ) : Set ℤ)) :
    firstDecidedPower g R ⟨b, hb⟩ = b := by
  classical
  let b₀ := firstDecidedPower g R ⟨b, hb⟩
  have hmem : ((b₀ : ℕ) : ℤ) ∈ signedDecidedPowers g R :=
    Or.inr ⟨b₀, PNat.find_spec ⟨b, hb⟩, Or.inl rfl⟩
  rw [hgroup] at hmem
  have hdvd := Int.natCast_dvd_natCast.mp (Int.mem_zmultiples_iff.mp hmem)
  exact le_antisymm (PNat.find_min' ⟨b, hb⟩ hb) (Nat.le_of_dvd b₀.property hdvd)

theorem towerFamily : towerFamilyStatement := by
  intro g R b r ξ χ t w centre m hexact hξ hdec hgroup _hdiv ht hdata
  have hb : b ∈ decidedPowers g R := ⟨_, hdata⟩
  have hne : (decidedPowers g R).Nonempty := ⟨b, hb⟩
  have hfirst : DecisionDataSpec.firstDecidedPower g R hne = b := firstPower_eq hb hgroup
  have hμ : IsNoiseIntensity m.intensity := hdata.2.2.2.2.2.2.1
  obtain ⟨J, hJ, hJu⟩ := jumpLawExistsUnique m.jump
  choose ρ hρ hρu using fun a => zoomNoiseExistsUnique m.intensity a J hμ
  have hFourier (u : ℤ) : ∀ᶠ l : Positive in atTop, fourierMoment (ρ (towerScale l)) u ≠ 0 :=
    towerScale_small.eventually ((zoomSmallLimit m.intensity m.jump J ρ hμ hJ hρ).2 u).2
  refine ⟨J, ρ, hJ, hρ, ?_, hFourier⟩
  filter_upwards [hFourier 1, eventually_ge_atTop (2 : Positive)] with l hlF hl
  refine ⟨?_, ?_⟩
  · have hs : (1 : ℤ) ∈ NoiseSymmetrySpec.fourierSupportGroup (ρ (towerScale l)) :=
      AddSubgroup.subset_closure hlF
    rw [NoiseSymmetry.stabilizer_eq_annihilator]
    ext z
    constructor
    · intro hz
      simpa using hz 1 hs
    · intro hz
      simp only [Set.mem_singleton_iff] at hz
      subst z
      simp
  · intro v hv
    have hlt : 1 < (l : ℕ) := hl
    have hd : 0 < ((b : ℕ) : ℝ) / (r : ℕ) := by positivity
    have ht' : Tendsto (fun j => t j / ((R j : ℕ) : ℝ)) atTop
        (𝓝 (ξ * (((b : ℕ) : ℝ) / (r : ℕ)))) := by simpa [mul_div_assoc] using ht
    obtain ⟨M, hM, hcut, hscale⟩ := towerCutoffs hlt hdec.1 hd hξ ht' hv
    have hm := PowerCuts.movingLimit g R M (towerScale l) hexact hdec hcut hne χ t w 1
      (ξ * (b : ℕ) / (r : ℕ)) centre m
    dsimp only at hm
    rw [hfirst] at hm
    obtain ⟨J', ρ', hJ', hρ', hlim⟩ := hm hdata l v hscale
    obtain rfl := hJu J' hJ'
    obtain rfl := hρu (towerScale l) ρ' hρ'
    exact ⟨M, hM, hcut, hscale, hlim⟩

end ComplexShiftLimits.TowerFamily
