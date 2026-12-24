import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrRadial
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRayBands
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrRadialClear
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrRadialEst
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRayRelation

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRayBands
open Filter Set Metric MeasureTheory Function
open scoped Topology

noncomputable section

namespace YeChenII

open DiskSpec HistorySpec HiRadialDataSpec HiRescaledSpec HiRayHistoriesSpec
open HiRayBandsSpec HiRayRelationSpec HiBandSpec HiRayWidthSpec HiProfileSpec
open TrRadialClearSpec TrRadialEstSpec TrRadialSpec LimitSpec RatdefsSpec

open private target_univalent radialBase_ball radialScale_pos deriv_ne_of_univalent
  analytic_of_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRayRelation
open private terminalChart_injective from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Relation
open private radial_parametrization_bounded from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrRadialClear

private theorem criticalCoordinates {d : ℕ} {f : Rat d} (hd : 2 ≤ d) :
    ∃ M : HistoryCriticalPoint f → S → S, IsRadialCriticalCoordinates M := by
  classical
  have hex (c : HistoryCriticalPoint f) :
      ∃ M : S → S, ∃ p : HistoryCriticalPoint f, p ≠ c ∧
        D12Complex.Mobius.IsMobiusTransformation M ∧ M c.val = sphereFinite 0 ∧
          M p.val = sphereInfty := by
    obtain ⟨p, hp, hpc, M, hM, h0, hi⟩ := exists_critical_mobius hd f c.val c.property
    exact ⟨M, ⟨p, hp⟩, fun e => hpc (congrArg Subtype.val e), hM, h0, hi⟩
  choose M hM using hex
  exact ⟨M, hM⟩

private theorem movingClearance {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} {data : HiRadialDataSpec.RadialData h}
    {C : HistoryCriticalPoint f → S → S} {M : S → S → S}
    (hM : ∀ c : HistoryCriticalPoint f, M c.val = C c) {θ : ℝ}
    (hc : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ico (0 : ℝ) 1, ∀ Z : ℕ → ℂ,
      Tendsto Z (freeFilter u) (𝓝 (data.sourcePoint θ t)) →
      ∃ m : ℝ, ε ≤ m ∧
        Tendsto (fun n => radialPrefixMinimum h C n (Z n)) (freeFilter u) (𝓝 m)) :
    HasMovingRadialClearance data θ M := by
  obtain ⟨ε, hε, hclear⟩ := hc
  refine ⟨ε / 2, half_pos hε, fun t ht Z hZ => ?_⟩
  obtain ⟨m, hm, hconv⟩ := hclear t ht Z hZ
  filter_upwards [hconv.eventually (eventually_gt_nhds (by linarith : ε / 2 < m))] with n hn
  intro l hl hN c
  rw [hM c]
  refine hn.le.trans (csInf_le ?_ (Or.inr ⟨l, c, hl, hN, rfl⟩))
  refine ⟨0, ?_⟩
  rintro r (hr | ⟨l', c', _, _, rfl⟩)
  · exact zero_le_one.trans hr.ge
  · exact le_min zero_le_one (norm_nonneg _)

private theorem dyadicSize_eq (g : ℂ → ℂ) (m : ℕ) (θ : ℝ) :
    dyadicDerivative g m θ = radialSize g θ m := by
  simp [dyadicDerivative, dyadicPoint, dyadicRadius, radialSize, radialBase, radialScale,
    radialCoordinate, HiRadialWeightSpec.radialPoint, inv_pow]

private theorem dyadicSize_decay {g : ℂ → ℂ} {θ B : ℝ}
    (hb : ∀ᶠ m : ℕ in atTop, dyadicDerivative g m θ ≤ B * (1 / 2 : ℝ) ^ ((m : ℝ) / 4)) :
    Tendsto (radialSize g θ) atTop (𝓝 0) := by
  have hp : (1 / 2 : ℝ) ^ (1 / 4 : ℝ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (1 / 4 : ℝ)) hp).const_mul B
  rw [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall fun m => by unfold radialSize radialScale; positivity) _ hlim
  filter_upwards [hb] with m hm
  rwa [← dyadicSize_eq, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2),
    show (1 / 4 : ℝ) * m = (m : ℝ) / 4 by ring]

private theorem targetTail {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} (data : HiRadialDataSpec.RadialData h) {θ C c : ℝ} {m : ℕ}
    (htail : (∀ t ∈ Ico (dyadicRadius m) 1,
      ‖data.targetMap (HiRadialWeightSpec.radialPoint t θ) -
        data.targetMap (dyadicPoint m θ)‖ ≤ C * dyadicDerivative data.targetMap m θ) ∧
      disk (data.targetMap (dyadicPoint m θ)) (c * dyadicDerivative data.targetMap m θ) ⊆
        data.targetMap '' disk (dyadicPoint m θ) (((2 : ℝ) ^ m)⁻¹ / 4)) :
    goodTail data θ C c m := by
  have hp : 0 < radialSize data.targetMap θ m := mul_pos (radialScale_pos m)
    (norm_pos_iff.mpr (deriv_ne_of_univalent (target_univalent data)
      (radialBase_ball θ m (mem_ball_self (radialScale_pos m)))))
  refine ⟨hp, ?_, ?_⟩
  · simpa only [dyadicSize_eq, dyadicPoint, dyadicRadius, inv_pow, radialBase, radialScale,
      radialSize, radialCoordinate, HiRadialWeightSpec.radialPoint, rayParameter, rayTime,
      tailScale, dist_eq_norm] using htail.1
  · simpa only [dyadicSize_eq, dyadicPoint, dyadicRadius, inv_pow, radialBase, radialScale,
      radialSize, radialCoordinate, HiRadialWeightSpec.radialPoint, rayParameter, rayTime,
      tailScale] using htail.2

private theorem inverseChart_cancel {Q : ℂ → S} {y : S} (hy : y ∈ range Q) :
    Q (chartInverse univ Q y) = y := by
  obtain ⟨x, rfl⟩ := hy
  exact Function.invFunOn_apply_eq (mem_univ x)

private theorem returnInSmallerDisk {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} {n j : ℕ} {Z : ℂ} {κ e R D E : ℝ} {I : S → S}
    (hR : 0 < R) (hsub : R ≤ κ * e / terminalScale h n / 2)
    (hQ : Injective (h.terminalChart n))
    (hp : h.terminalChart n (h.prefix 0 n Z) = h.physicalPrefix 0 n Z)
    (hI : SphereUnivalentOn (sphericalDisk (h.physicalPrefix 0 n Z) (κ * e)) I)
    (hIcenter : I (h.physicalPrefix 0 n Z) = h.physicalPrefix j n Z)
    (hInv : EqOn (ratIterate f j ∘ I) id
      (sphericalDisk (h.physicalPrefix 0 n Z) (κ * e)))
    (hmap : MapsTo (h.terminalChart n)
      (disk (h.prefix 0 n Z) (3 * (κ * e / terminalScale h n) / 4))
      (sphericalDisk (h.physicalPrefix 0 n Z) (κ * e)))
    (hrange : MapsTo (I ∘ h.terminalChart n)
      (disk (h.prefix 0 n Z) (3 * (κ * e / terminalScale h n) / 4))
      (range (h.terminalChart n)))
    {J : ℂ → ℂ}
    (hJ : J = chartInverse univ (h.terminalChart n) ∘ I ∘ h.terminalChart n)
    (hhol : HolomorphicOn (disk (h.prefix 0 n Z) (3 * (κ * e / terminalScale h n) / 4)) J)
    (hD : ∀ w ∈ disk (h.prefix 0 n Z) (3 * (κ * e / terminalScale h n) / 4), dist (J w) w ≤ D)
    (hE : ∀ w ∈ disk (h.prefix 0 n Z) (κ * e / terminalScale h n / 2), ‖deriv J w - 1‖ ≤ E) :
    IsChartReturn (h := h) n j Z R D E J := by
  let p := h.prefix 0 n Z
  have hm : ball p R ⊆ disk p (3 * (κ * e / terminalScale h n) / 4) :=
    ball_subset_ball (by linarith)
  have hcancel (w : ℂ) (hw : w ∈ ball p R) :
      h.terminalChart n (J w) = I (h.terminalChart n w) := by
    rw [hJ]
    exact inverseChart_cancel (hrange (hm hw))
  refine ⟨⟨p, hp⟩, ⟨⟨isOpen_ball, fun w hw => hhol.2 w (hm hw)⟩, ?_⟩, ?_, ?_, ?_⟩
  · intro w hw v hv he
    apply hQ
    apply hI.2 (hmap (hm hw)) (hmap (hm hv))
    rw [← hcancel w hw, ← hcancel v hv, he]
  · rw [hcancel p (mem_ball_self hR), hp, hIcenter]
  · intro w hw
    rw [hcancel w hw]
    exact hInv (hmap (hm hw))
  · intro w hw
    exact ⟨by simpa only [dist_eq_norm] using hD w (hm hw), hE w (ball_subset_ball hsub hw)⟩

private theorem affineRelationOn {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u} {j : RescaledLag h} {V : Set ℂ} {T : ℂ → ℂ}
    (hT : IsRescaledLocalRelation j V T) {a : ℝ} {b : ℂ}
    (haff : EqOn T (fun z => (a : ℂ) * z + b) V) :
    IsRescaledLocalRelation j V (fun z => (a : ℂ) * z + b) := by
  obtain ⟨hV, hK, hTu, hmap, H, hH, hEq⟩ := hT
  refine ⟨hV, hK, ⟨⟨hTu.1.1, fun z _ => ?_⟩, ?_⟩, ?_, H, hH, ?_⟩
  · exact ((differentiableAt_id.const_mul (a : ℂ)).add_const b)
  · intro x hx y hy hxy
    exact hTu.2 hx hy ((haff hx).trans (hxy.trans (haff hy).symm))
  · intro x hx
    rw [← haff hx]
    exact hmap hx
  · intro x hx
    exact (hEq hx).trans (congrArg h.F (haff hx))

set_option maxHeartbeats 800000 in
theorem radialBoundaryTest_conditional
    (returningBands : rayReturningBands_type) : radialBoundaryTest_type := by
  classical
  intro d f u h data α hcase hα hgap
  have hh : HasRescaledHistory h := hcase.elim And.left And.left
  obtain ⟨Ccrit, hCcrit⟩ := criticalCoordinates (f := f) (h.levels.history 0).admissible.1
  let M : S → S → S := fun x =>
    if hx : x ∈ DegreeDefsSpec.criticalSet univ f.val then Ccrit ⟨x, hx⟩ else id
  have hM (c : HistoryCriticalPoint f) : M c.val = Ccrit c := by
    rcases c with ⟨x, hx⟩
    simp [M, hx]
  have hMcrit (c : HistoryCriticalPoint f) :
      D12Complex.Mobius.IsMobiusTransformation (M c.val) ∧ M c.val c.val = sphereFinite 0 := by
    obtain ⟨p, hpc, hp, h0, hi⟩ := hCcrit c
    rw [hM]
    exact ⟨hp, h0⟩
  obtain ⟨C, c, hC, hc, hest⟩ := radialEstimates
  obtain ⟨_, _, _, hGest⟩ := hest data.targetMap (target_univalent data)
  obtain ⟨_, _, _, huest⟩ := hest data.parametrization data.parametrization_univalent
  obtain ⟨σ, hσ, hsep⟩ := hgap.2
  obtain ⟨A, hA, hrelation⟩ := rayPrefixRelation
  obtain ⟨ε₀, hε₀, hrelation⟩ := hrelation c hc
  filter_upwards [radialClearance data Ccrit hcase hCcrit hgap, hGest, huest,
    radial_parametrization_bounded data.parametrization_univalent] with θ hclear hG hu hbounded
  intro hbad
  obtain ⟨⟨BG, _, hBG⟩, hGtail⟩ := hG
  obtain ⟨⟨Bu, _, hBu⟩, _⟩ := hu
  have hu0 := dyadicSize_decay hBu
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hu0.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨B, hB, hbounded⟩ := hbounded
  have hgood : ∀ b : ℕ, ∃ m ≥ b, goodTail data θ C c m := by
    intro b
    obtain ⟨m, hm, htail⟩ := hGtail b
    exact ⟨m, hm, targetTail data htail⟩
  obtain ⟨κ, K, hκ, hK, hbands⟩ :=
    returningBands data α θ hcase hα hbad M hMcrit (movingClearance hM hclear)
      C c hC hc (dyadicSize_decay hBG) hgood
  have hKpos : 0 < K := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos hκ.le hn]
  let L := 1 + 4 * K + 16 / κ
  have hL : 0 < L := by dsimp [L]; positivity
  let ε := min (ε₀ / 2) (σ / (2 * A * ((B : ℝ) + 2)))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεsmall : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hbudget : A * ε * ((B : ℝ) + 2) ≤ σ / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * A * ((B : ℝ) + 2))).mp
      (min_le_right (ε₀ / 2) (σ / (2 * A * ((B : ℝ) + 2))))
    change ε * (2 * A * ((B : ℝ) + 2)) ≤ σ at h
    linarith only [h, show ε * (2 * A * ((B : ℝ) + 2)) =
      2 * (A * ε * ((B : ℝ) + 2)) by ring]
  let ξ := min (κ / 2) (ε / L)
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hξsmall : ξ < κ := (min_le_left _ _).trans_lt (half_lt_self hκ)
  have hξε : L * ξ ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hL).mp (min_le_right _ _)
  have hDε : 4 * ξ * K ≤ ε := by
    calc
      4 * ξ * K = (4 * K) * ξ := by ring
      _ ≤ L * ξ := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith [show 0 ≤ 16 / κ by positivity]) hξ.le
      _ ≤ ε := hξε
  have hEε : 16 * ξ / κ ≤ ε := by
    calc
      16 * ξ / κ = (16 / κ) * ξ := by ring
      _ ≤ L * ξ := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) hξ.le
      _ ≤ ε := hξε
  obtain ⟨m, hm, htail, t, ht, Z, hZ, hbranches⟩ := hbands ξ hξ hξsmall b
  let ζ := radialBase θ m
  let q := data.parametrization ζ
  let s := tailScale data θ m
  have hs : 0 < s := htail.1
  let R := κ * K * s / 2
  have hR : 0 < R := by dsimp [R]; positivity
  let D := 4 * ξ * K * s
  let E := 16 * ξ / κ
  have htail' : GoodTail data.targetMap θ m C c :=
    ⟨hC.le, hc, fun v hv => by
      simpa only [dist_eq_norm, radialCoordinate, radialBase, radialSize, radialScale,
        rayParameter, rayTime, tailScale] using htail.2.1 v hv, htail.2.2⟩
  have hR' : (2 * C + 1) * radialSize data.targetMap θ m < R := by
    change (2 * C + 1) * s < κ * K * s / 2
    calc
      (2 * C + 1) * s < (κ * K / 2) * s := mul_lt_mul_of_pos_right (by linarith) hs
      _ = κ * K * s / 2 := by ring
  have hreturns : ∀ᶠ n in freeFilter u, ∃ (j : ℕ) (J : ℂ → ℂ),
      j ≤ (h.levels.history n).length ∧ 0 < j ∧ IsChartReturn (h := h) n j (Z n) R D E J := by
    filter_upwards [hbranches, terminalChart_injective hh] with n hbranch hQ
    obtain ⟨hsn, hp, k, j, e₀, I, hj, hjN, hlo, _, hI, hIcenter, hInv, _, hmap, hrange,
      hhol, hdispl, hder⟩ := hbranch
    have hsub : R ≤ κ * historyBandScale e₀ k / terminalScale h n / 2 := by
      dsimp [R]
      rw [mul_div_assoc κ]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hlo hκ.le
    exact ⟨j, _, hjN.trans (Nat.sub_le _ _), hj, returnInSmallerDisk hR hsub hQ hp hI
      hIcenter hInv hmap hrange rfl hhol hdispl hder⟩
  let P (n j : ℕ) (J : ℂ → ℂ) :=
    j ≤ (h.levels.history n).length ∧ 0 < j ∧ IsChartReturn (h := h) n j (Z n) R D E J
  have hchoice (n : ℕ) : ∃ (j : ℕ) (J : ℂ → ℂ), (∃ j J, P n j J) → P n j J := by
    by_cases he : ∃ j J, P n j J
    · obtain ⟨j, J, h⟩ := he
      exact ⟨j, J, fun _ => h⟩
    · exact ⟨0, id, fun h => (he h).elim⟩
  choose js J hjs using hchoice
  have hj : ∀ᶠ n in freeFilter u, P n (js n) (J n) :=
    hreturns.mono fun n hn => hjs n hn
  let j : RescaledLagSequence h := ⟨js, hj.mono fun _ hn => hn.1⟩
  obtain ⟨r, hr, J₀, H, _, hJ₀, _, hdisp, hder, hH, hEq⟩ :=
    rayPrefixContinuation hcase data θ t m C c R D E Z j J ⟨ht.1.le, ht.2⟩ htail' hR' hZ
      (hj.mono fun _ hn => hn.2)
  have hJanalytic : AnalyticAt ℂ J₀ (data.targetMap ζ) :=
    analytic_of_holomorphic hJ₀ _ (mem_ball_self hs)
  have hpos : IsPositiveRescaledLag (Quotient.mk _ j) :=
    ⟨j, rfl, hj.mono fun _ hn => hn.2.1⟩
  have hdisp' : ‖J₀ (data.targetMap ζ) - data.targetMap ζ‖ ≤ ε * s :=
    hdisp.trans (mul_le_mul_of_nonneg_right hDε hs.le)
  have hder' : ‖deriv J₀ (data.targetMap ζ) - 1‖ ≤ ε := hder.trans hEε
  have hev : ∀ᶠ z in 𝓝 q, z ∈ ball q r := ball_mem_nhds q hr
  have hEq' : H =ᶠ[𝓝 q] J₀ ∘ h.F := hev.mono fun _ hz => hEq hz
  obtain ⟨T₀, T, r₀, r₁, _, hr₁, _, _, _, _, _, hT, hsub, hmap, _,
    a, b', ha, haff, hader, hTdisp⟩ :=
    hrelation hh data θ m ε J₀ H (Quotient.mk _ j) hε.le hεsmall hpos hH
      htail'.2.2.2 hJanalytic hdisp' hder' hEq'
  have hgap' := hsep (Quotient.mk _ j) (ball q r₁) a b' hpos ha hsub
    (fun z hz => by rw [← haff hz]; exact hmap hz) (affineRelationOn hT haff)
  have hqB : ‖q‖ ≤ B :=
    hbounded (rayTime m) ⟨by
      exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)), by
      exact sub_lt_self _ (radialScale_pos m)⟩
  have hdu : radialScale m * ‖deriv data.parametrization ζ‖ ≤ 1 := (hb m hm).le
  have hTdisp' : ‖T q - q‖ ≤ A * ε := by
    calc
      ‖T q - q‖ ≤ A * ε * radialScale m * ‖deriv data.parametrization ζ‖ := hTdisp
      _ = A * ε * (radialScale m * ‖deriv data.parametrization ζ‖) := by ring
      _ ≤ A * ε := by simpa using mul_le_mul_of_nonneg_left hdu (mul_nonneg hA.le hε.le)
  have hform : b' = (T q - q) - ((a : ℂ) - 1) * q := by
    rw [haff (mem_ball_self hr₁)]
    ring
  have hb' : ‖b'‖ ≤ A * ε + (A * ε) * B := by
    rw [hform]
    refine (norm_sub_le _ _).trans (add_le_add hTdisp' ?_)
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hader hqB (norm_nonneg _) (mul_nonneg hA.le hε.le)
  have hsum : |a - 1| + ‖b'‖ ≤ A * ε * ((B : ℝ) + 2) := by
    calc
      _ ≤ A * ε + (A * ε + (A * ε) * B) := add_le_add hader hb'
      _ = _ := by ring
  linarith [hsum.trans hbudget]

end YeChenII

theorem _root_.«YeChenII».«radialBoundaryTest» : _root_.«YeChenII».«TrRadialSpec».«radialBoundaryTest_type» :=
  @_root_.«YeChenII».«radialBoundaryTest_conditional» (@_root_.«YeChenII».«rayReturningBands»)
