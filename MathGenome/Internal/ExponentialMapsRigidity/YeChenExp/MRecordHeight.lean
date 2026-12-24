import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRecordHeight
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAdjacent
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeight
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NoTrapping
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Poisson
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Metric Function D12Complex
open scoped ENNReal

namespace YeChenExp

open private green_growth puzzlePiece_riemannComponent from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeight
open private ball_riemann from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
open private iterate_lagPoint from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef

private theorem quarter_subset {U : Set ℂ} (hU : IsRiemannComponent U 0)
    (hcomp : connectedComponentIn U 0 = U) :
    ball 0 (conformalRadius U 0 / 4) ⊆ U := by
  obtain ⟨_, hp, hcenter, _⟩ := normalized_riemann_pair hU
  let ψ := (normalizedRiemannPair U 0).1
  have hUniv : UnivalentOn unitDisk ψ := ⟨hp.1, hp.2.2.2.2.1.injOn⟩
  intro z hz
  have hz' : z ∈ disk (ψ 0) (1 * ‖deriv ψ 0‖ / 4) := by
    rw [show ψ 0 = 0 from hcenter, one_mul]
    exact hz
  obtain ⟨w, hw, rfl⟩ := quarter ψ 0 1 zero_lt_one hUniv hz'
  rw [← hcomp]
  exact hp.2.2.1 hw

private theorem harnack_variation_from_mark {h : ℂ → ℝ} {R u : ℝ}
    (hR : 0 < R) (hh : HarmonicOn (ball 0 R) h)
    (hnonneg : ∀ z ∈ ball 0 R, 0 ≤ h z) {y z : ℂ}
    (hy : ‖y‖ ≤ R / 2) (hz : ‖z‖ ≤ R / 2) (hu : h y ≤ u) :
    h 0 - 12 * ‖z‖ / R * u ≤ h z := by
  have hyb : y ∈ ball (0 : ℂ) R := by rw [mem_ball, dist_zero_right]; linarith
  have hzb : z ∈ ball (0 : ℂ) R := by rw [mem_ball, dist_zero_right]; linarith
  have h0 := hnonneg 0 (mem_ball_self hR)
  have hy' := (harnack_disk h 0 R hR hh hnonneg y hyb).1
  have hz' := (harnack_disk h 0 R hR hh hnonneg z hzb).1
  rw [sub_zero] at hy' hz'
  have hc : 1 / 3 ≤ (R - ‖y‖) / (R + ‖y‖) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have h0u : h 0 ≤ 3 * u := by
    have := (mul_le_mul_of_nonneg_right hc h0).trans (hy'.trans hu)
    linarith
  have herror : 0 ≤ 2 * ‖z‖ / R := by positivity
  have hcoef : 1 - 2 * ‖z‖ / R ≤ (R - ‖z‖) / (R + ‖z‖) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hsq : 0 ≤ (2 * ‖z‖ / R) * ‖z‖ := by positivity
    have he : (2 * ‖z‖ / R) * R = 2 * ‖z‖ := div_mul_cancel₀ _ hR.ne'
    nlinarith
  have hlow := (mul_le_mul_of_nonneg_right hcoef h0).trans hz'
  have hupper := mul_le_mul_of_nonneg_left h0u herror
  have huu : 0 ≤ u := (hnonneg y hyb).trans hu
  have hlast : 2 * ‖z‖ / R * (3 * u) ≤ 12 * ‖z‖ / R * u := by
    calc
      _ = 6 * (‖z‖ / R * u) := by ring
      _ ≤ _ := by
        have : 0 ≤ ‖z‖ / R * u := by positivity
        linarith only [this, show 12 * (‖z‖ / R * u) = 12 * ‖z‖ / R * u by ring]
  linarith only [hlow, hupper, hlast,
    show (1 - 2 * ‖z‖ / R) * h 0 = h 0 - (2 * ‖z‖ / R) * h 0 by ring]

private theorem green_traps_closedBall {V : Set ℂ} {F : ℂ → ℂ} {R u : ℝ} {y : ℂ}
    (hV : IsRiemannComponent V 0) (hcomp : connectedComponentIn V 0 = V)
    (hR : 0 < R) (hball : ball 0 R ⊆ V)
    (hF : HolomorphicOn (ball 0 R) F)
    (hmap : MapsTo F (ball 0 R) (V \ {0}))
    (hy : ‖y‖ ≤ R / 2) (hu : planeGreen V 0 (F y) ≤ u)
    (ha : ‖F 0‖ ≤ R / 16)
    (hsmall : 24 * ‖F 0‖ / R * u ≤ Real.log (5 / 4)) :
    MapsTo F (closedBall 0 (2 * ‖F 0‖)) (ball 0 (2 * ‖F 0‖)) := by
  let h := planeGreen V 0 ∘ F
  have hh : HarmonicOn (ball 0 R) h := by
    have hG := planeGreen_harmonic hV
    rw [hcomp] at hG
    exact harmonic_pullback _ _ _ _ hG hF hmap
  have hn : ∀ z ∈ ball 0 R, 0 ≤ h z := fun _ _ => ENNReal.toReal_nonneg
  have hyb : y ∈ ball (0 : ℂ) R := by rw [mem_ball, dist_zero_right]; linarith
  have hu0 : 0 ≤ u := (hn y hyb).trans hu
  have h0m := hmap (mem_ball_self hR)
  have h0ne : F 0 ≠ 0 := h0m.2
  have ham : F 0 ∈ ball (0 : ℂ) R := by rw [mem_ball, dist_zero_right]; linarith
  have hmono := planeGreen_mono (ball_riemann hR (mem_ball_self hR)) hV hball (y := F 0)
  have hdisk : planeGreen (ball 0 R) 0 (F 0) = -Real.log (‖F 0‖ / R) := by
    change Specs.YeChenExp.Green.planeGreen (ball 0 R) 0 (F 0) = _
    simpa [Specs.YeChenExp.Base.disk, norm_div, Complex.norm_real, abs_of_pos hR] using
      (planeGreen_disk hR (mem_ball_self hR : (0 : ℂ) ∈ ball 0 R) ham)
  change planeGreen (ball 0 R) 0 (F 0) ≤ h 0 at hmono
  rw [hdisk] at hmono
  let r₀ := Real.exp (-h 0)
  have hr₀p : 0 < r₀ := Real.exp_pos _
  have hr₀ : r₀ ≤ 1 / 16 := by
    calc
      r₀ ≤ Real.exp (Real.log (‖F 0‖ / R)) :=
        Real.exp_le_exp.mpr (by linarith [show -Real.log (‖F 0‖ / R) ≤ h 0 from hmono])
      _ = ‖F 0‖ / R := Real.exp_log (div_pos (norm_pos_iff.mpr h0ne) hR)
      _ ≤ _ := (div_le_iff₀ hR).mpr (by linarith)
  intro z hz
  rw [mem_closedBall, dist_zero_right] at hz
  have hzhalf : ‖z‖ ≤ R / 2 := by linarith
  have hzb : z ∈ ball (0 : ℂ) R := by rw [mem_ball, dist_zero_right]; linarith
  have hzm := hmap hzb
  have hvar := harnack_variation_from_mark hR hh hn hy hzhalf hu
  have hscale : 12 * ‖z‖ / R * u ≤ 24 * ‖F 0‖ / R * u := by
    apply mul_le_mul_of_nonneg_right _ hu0
    apply div_le_div_of_nonneg_right _ hR.le
    linarith
  let r := Real.exp (-h z)
  have hrp : 0 < r := Real.exp_pos _
  have hr : r ≤ (5 / 4) * r₀ := calc
    r ≤ Real.exp (Real.log (5 / 4) + -h 0) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num : 0 < (5 : ℝ) / 4)]
  have hr8 : r ≤ 1 / 8 := by linarith
  have hS := conformalRadius_pos hV
  have hc₀ : F 0 ∈ connectedComponentIn V 0 := by rw [hcomp]; exact h0m.1
  have hcz : F z ∈ connectedComponentIn V 0 := by rw [hcomp]; exact hzm.1
  have h₁ := (green_growth hV hc₀ h0ne).1
  have h₂ := (green_growth hV hcz (show F z ≠ 0 from hzm.2)).2
  simp only [sub_zero] at h₁ h₂
  change r₀ / (1 + r₀) ^ 2 ≤ ‖F 0‖ / conformalRadius V 0 at h₁
  change ‖F z‖ / conformalRadius V 0 ≤ r / (1 - r) ^ 2 at h₂
  have hlower : r₀ / (17 / 16) ^ 2 ≤ ‖F 0‖ / conformalRadius V 0 := by
    refine le_trans (div_le_div_of_nonneg_left hr₀p.le (by positivity) ?_) h₁
    nlinarith [mul_nonneg (show 0 ≤ 1 / 16 - r₀ by linarith)
      (show 0 ≤ 17 / 16 + (1 + r₀) by positivity)]
  have hupper : ‖F z‖ / conformalRadius V 0 ≤ ((5 / 4) * r₀) / (7 / 8) ^ 2 := by
    refine h₂.trans (le_trans (b := r / (7 / 8) ^ 2)
      (div_le_div_of_nonneg_left hrp.le (by norm_num) ?_) ?_)
    · nlinarith [mul_nonneg (show 0 ≤ 1 / 8 - r by linarith)
        (show 0 ≤ 7 / 8 + (1 - r) by linarith)]
    · exact div_le_div_of_nonneg_right hr (by norm_num)
  rw [mem_ball, dist_zero_right]
  apply (div_lt_div_iff_of_pos_right hS).mp
  rw [mul_div_assoc]
  norm_num at hlower hupper
  linarith

open private lagPiece_mapsTo_iterate from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep

private theorem record_height_bound_of_earlier_return
    (hearlier : ∀ (c : ℂ) (μ : ℂ → ℂ), Specs.YeChenExp.MRegime.MRegime c μ →
      ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ), 2 ≤ n → ∀ y : ℂ,
        ‖(f c)^[n] y‖ ≤ ‖y‖ →
          ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ ‖a c j‖ ≤ B * ‖y‖) :
    Specs.YeChenExp.MRecordHeight.record_height_bound_type := by
  intro c μ Γ hreg hΓ
  have hne : c ≠ 0 := hΓ.1
  have hnh : ¬ Hyperbolic ⟨c, hne⟩ :=
    not_hyperbolic_of_all_repelling hreg.1.2.2.1
  obtain ⟨B, hB, hearlier⟩ := hearlier c μ hreg
  obtain ⟨w, hw⟩ := hΓ.2.1
  let d := min 1 (‖c‖ * Real.exp (-1))
  let L := Real.log (5 / 4 : ℝ)
  have hd : 0 < d := lt_min zero_lt_one (mul_pos (norm_pos_iff.mpr hne) (Real.exp_pos _))
  have hL : 0 < L := Real.log_pos (by norm_num)
  let M := 8 + 64 * B + 96 * B / L + 4 * ‖w‖ / d
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM, ?_⟩
  intro x q m hadm _hterm hrecord i hi hiq hine
  let H : ℕ → ℝ≥0∞ := lagHeight c Γ x q m
  let J := (Finset.Icc 1 q).filter fun k => lagPoint c x q k ≠ 0
  classical
  have hJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi, hiq⟩, hine⟩
  obtain ⟨n, hnJ, hmax⟩ := Finset.exists_max_image J H ⟨i, hJ⟩
  obtain ⟨hn, hnq⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hnJ).1
  have hyne := (Finset.mem_filter.mp hnJ).2
  refine (hmax i hJ).trans ?_
  by_contra! hlarge
  have hfin : H n ≠ ⊤ := fun ht =>
    hyne ((lagHeight_eq_top_iff c Γ x q m n hadm hnq).mp ht)
  let u := (H n).toReal
  have hMu : M < u := by
    have hlt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin).mpr hlarge
    rwa [ENNReal.toReal_ofReal hM.le] at hlt
  have hu8 : 8 < u := by
    dsimp [M] at hMu
    linarith [show 0 ≤ 64 * B by positivity, show 0 ≤ 96 * B / L by positivity,
      show 0 ≤ 4 * ‖w‖ / d by positivity]
  have hu : 0 < u := by linarith
  have h64 : 64 * B < u := by
    dsimp [M] at hMu
    linarith [show 0 ≤ 96 * B / L by positivity, show 0 ≤ 4 * ‖w‖ / d by positivity]
  have h96 : 96 * B / L < u := by
    dsimp [M] at hMu
    linarith [show 0 ≤ 64 * B by positivity, show 0 ≤ 4 * ‖w‖ / d by positivity]
  have hwdu : 4 * ‖w‖ / d < u := by
    dsimp [M] at hMu
    linarith [show 0 ≤ 64 * B by positivity, show 0 ≤ 96 * B / L by positivity]
  have hactive : PuzzleActive c Γ x q m n := by
    by_contra h
    have he : H n = 0 := (lagHeight_inactive hΓ hadm hnq h).1
    simp [u, he] at hu
  let U := lagPiece c Γ x q m n
  let s := conformalRadius U 0
  let y := lagPoint c x q n
  obtain ⟨hU, hUcomp⟩ := puzzlePiece_riemannComponent hΓ (hadm n hnq) hactive.2
  have hs : 0 < s := conformalRadius_pos hU
  have hquarter : ball 0 (s / 4) ⊆ U := quarter_subset hU hUcomp
  have hwU : w ∉ U := by
    intro h
    exact (connectedComponentIn_subset _ _ h) (puzzleBoundaryAt_mono hΓ
      (Nat.zero_le (m + n)) (by change (f c)^[0] w ∈ Γ; simpa using hw))
  have hsupper : s ≤ 4 * ‖w‖ := by
    by_contra! h
    exact hwU (hquarter (by rw [mem_ball, dist_zero_right]; linarith))
  have hzdef : PuzzlePieceDefined c Γ (m + n) 0 :=
    recurs_centralOrbitAvoids hΓ hreg.2 (m + n)
  have hsqrt := lagHeight_le_sqrt hΓ hadm hnq hyne hzdef
  have hUeq := (puzzleActive_iff hnq (hadm n hnq)).mp hactive
  have hsqrt' : u ≤ Real.sqrt (s / ‖y‖) := by
    change U = centralPiece c Γ (m + n) at hUeq
    change u ≤ Real.sqrt (conformalRadius U 0 / ‖y‖)
    rw [hUeq]
    exact hsqrt
  have hyp : 0 < ‖y‖ := norm_pos_iff.mpr hyne
  have hsq : ‖y‖ * u ^ 2 ≤ s := by
    have hsq' := mul_self_le_mul_self hu.le hsqrt'
    rw [← pow_two, ← pow_two, Real.sq_sqrt (by positivity)] at hsq'
    nlinarith only [(le_div_iff₀ hyp).mp hsq']
  have hyu : ‖y‖ * u ≤ s / u :=
    (le_div_iff₀ hu).mpr (by nlinarith only [hsq])
  have hys : ‖y‖ * u ≤ s := hyu.trans (div_le_self hs.le (by linarith))
  have hyd : ‖y‖ < d := by
    apply (lt_of_mul_lt_mul_right _ hu.le)
    exact hys.trans_lt (hsupper.trans_lt ((div_lt_iff₀ hd).mp hwdu |>.trans_eq (mul_comm u d)))
  have hret : (f c)^[n] y = lagPoint c x q 0 := by
    simpa only [Nat.sub_zero] using iterate_lagPoint c x (Nat.zero_le n) hnq
  have hy0 : ‖(f c)^[n] y‖ ≤ ‖y‖ := by rw [hret]; exact hrecord n hnq hyne
  have hn2 : 2 ≤ n := by
    by_contra! hh
    have he : n = 1 := by omega
    have hnorm : ‖f c y‖ = ‖c‖ * Real.exp y.re := by
      simp [f, Complex.norm_exp]
    have hre : -1 ≤ y.re := by
      have habs := Complex.abs_re_le_norm y
      have h1 := hyd.trans_le (min_le_left (1 : ℝ) (‖c‖ * Real.exp (-1)))
      linarith [neg_le_abs y.re]
    have hh' : d ≤ ‖f c y‖ := (min_le_right _ _).trans (by
      rw [hnorm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg _))
    rw [he, iterate_one] at hy0
    linarith
  obtain ⟨j, hjpos, hjn', haj⟩ := hearlier n hn2 y hy0
  let k := n - j
  let V := lagPiece c Γ x q m k
  let F := (f c)^[j]
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hkn : k < n := by dsimp [k]; omega
  have hkq : k ≤ q := hkn.le.trans hnq
  have hmaps : MapsTo F U V := by
    simpa only [F, U, V, show n - k = j by dsimp [k]; omega] using
      (lagPiece_mapsTo_iterate hadm hkn.le hnq)
  have h0U : 0 ∈ U := hactive.2
  have hVcenter : 0 ∈ V := by
    have hcentdef : PuzzlePieceDefined c Γ (m + k) 0 :=
      recurs_centralOrbitAvoids hΓ hreg.2 (m + k)
    have h0C : 0 ∈ centralPiece c Γ (m + k) := mem_connectedComponentIn hcentdef
    have hajU : F 0 ∈ U := hquarter (by
      rw [mem_ball, dist_zero_right]
      change ‖a c j‖ < s / 4
      have hprod := mul_le_mul_of_nonneg_right haj hu.le
      have hBu := mul_le_mul_of_nonneg_left hys hB.le
      nlinarith [mul_lt_mul_of_pos_right h64 hs])
    have hUC : U ⊆ centralPiece c Γ (m + k) :=
      puzzlePiece_nested hΓ (Nat.add_le_add_left hkn.le m) ⟨0, h0U, h0C⟩
    have hjC := hUC hajU
    have hjV := hmaps h0U
    change F 0 ∈ connectedComponentIn _ 0 at hjC
    change F 0 ∈ connectedComponentIn _ (lagPoint c x q k) at hjV
    have he := (connectedComponentIn_eq hjV).trans (connectedComponentIn_eq hjC).symm
    change 0 ∈ connectedComponentIn _ (lagPoint c x q k)
    rw [he]
    exact h0C
  obtain ⟨hV, hVcomp⟩ := puzzlePiece_riemannComponent hΓ (hadm k hkq) hVcenter
  have hUV : U ⊆ V := puzzlePiece_nested hΓ (Nat.add_le_add_left hkn.le m)
    ⟨0, h0U, hVcenter⟩
  have hFne (z : ℂ) : F z ≠ 0 := iterate_ne_zero hne hjpos z
  have hFy : F y = lagPoint c x q k := by
    simpa only [F, y, show n - k = j by dsimp [k]; omega] using
      iterate_lagPoint c x hkn.le hnq
  have hku : planeGreen V 0 (F y) ≤ u := by
    have hkJ : k ∈ J := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hk, hkq⟩, hFy ▸ hFne y⟩
    rw [hFy]
    exact ENNReal.toReal_mono hfin (hmax k hkJ)
  have hyR : ‖y‖ ≤ (s / 4) / 2 := by
    nlinarith only [hys, mul_nonneg (norm_nonneg y) (show 0 ≤ u - 8 by linarith)]
  have haR : ‖F 0‖ ≤ (s / 4) / 16 := by
    change ‖a c j‖ ≤ _
    have hprod := mul_le_mul_of_nonneg_right haj hu.le
    have hBu := mul_le_mul_of_nonneg_left hys hB.le
    have hbU := mul_le_mul_of_nonneg_right h64.le hs.le
    by_contra! hh
    have hcontra := mul_lt_mul_of_pos_right hh hu
    nlinarith only [hprod, hBu, hbU, hcontra]
  have hsmall : 24 * ‖F 0‖ / (s / 4) * u ≤ L := by
    have hprod := mul_le_mul_of_nonneg_right haj hu.le
    have hBu := mul_le_mul_of_nonneg_left hyu hB.le
    have hLu : 96 * B < u * L := (div_lt_iff₀ hL).mp h96
    have hmul : 96 * (‖F 0‖ * u) ≤ L * s := by
      change 96 * (‖a c j‖ * u) ≤ _
      have hBdiv : 96 * (B * (s / u)) ≤ L * s := by
        have hle : 96 * B / u ≤ L := (div_le_iff₀ hu).mpr (by simpa [mul_comm] using hLu.le)
        calc
          _ = (96 * B / u) * s := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hle hs.le
      nlinarith only [hprod, hBu, hBdiv]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity : 0 < s / 4)).mpr (by linarith)
  have htrap := green_traps_closedBall hV hVcomp (show 0 < s / 4 by positivity)
    (hquarter.trans hUV) ⟨isOpen_ball, fun z _ => ((Complex.differentiable_exp.const_mul c : Differentiable ℂ (f c)).iterate j) z⟩
    (fun z hz => ⟨hmaps (hquarter hz), hFne z⟩) hyR hku haR hsmall
  have hnormpos := norm_pos_iff.mpr (hFne 0)
  exact (no_trapping_closedBall hnh hjpos (by positivity : 0 < 2 * ‖F 0‖)
    (x := 0)) htrap

/-- Only the comparison at a positive return whose endpoint has no larger
modulus is needed to find the earlier singular return. -/
theorem record_height_bound_of_diagonal_return
    (hadj : Specs.YeChenExp.MAdjacent.adjacent_return_bound_type)
    (hreturn : ∀ (c : ℂ) (μ : ℂ → ℂ), Specs.YeChenExp.MRegime.MRegime c μ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ), 2 ≤ n → ∀ y : ℂ,
        ‖(f c)^[n] y‖ ≤ ‖y‖ → δ * (b c n).toReal ≤ ‖y‖) :
    Specs.YeChenExp.MRecordHeight.record_height_bound_type := by
  apply record_height_bound_of_earlier_return
  intro c μ hreg
  obtain ⟨A, hA, hadj⟩ := hadj c μ hreg
  obtain ⟨δ, hδ, hreturn⟩ := hreturn c μ hreg
  let B := A / δ
  refine ⟨B, div_pos hA hδ, ?_⟩
  intro n hn2 y hy0
  have hb : (b c (n - 1)).toReal ≤ B * ‖y‖ := by
    have hbound := hreturn n hn2 y hy0
    calc
      _ ≤ A * (b c n).toReal := hadj n hn2
      _ ≤ A * (‖y‖ / δ) := mul_le_mul_of_nonneg_left
        ((le_div_iff₀ hδ).mpr (by simpa only [mul_comm] using hbound)) hA.le
      _ = _ := by dsimp [B]; ring
  have hI : (Finset.Icc 1 (n - 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨j, hj, hjb⟩ := Finset.exists_mem_eq_inf (Finset.Icc 1 (n - 1)) hI
    (fun k => ENNReal.ofReal ‖a c k‖)
  obtain ⟨hjpos, hjn⟩ := Finset.mem_Icc.mp hj
  have hjn' : j < n := by omega
  have haj : ‖a c j‖ ≤ B * ‖y‖ := by
    change b c (n - 1) = ENNReal.ofReal ‖a c j‖ at hjb
    rwa [hjb, ENNReal.toReal_ofReal (norm_nonneg _)] at hb
  exact ⟨j, hjpos, hjn', haj⟩

/-- Equations (9.7) and (9.1) from the manuscript give the uniform height bound. -/
theorem record_height_bound_of_disk_avoidance
    (hadj : Specs.YeChenExp.MAdjacent.adjacent_return_bound_type)
    (havoid : Specs.YeChenExp.MAvoid.disk_avoidance_type) :
    Specs.YeChenExp.MRecordHeight.record_height_bound_type := by
  apply record_height_bound_of_diagonal_return hadj
  intro c μ hreg
  obtain ⟨δ, hδ, hav⟩ := havoid c μ hreg
  refine ⟨δ, hδ, ?_⟩
  intro n hn y hy
  have hbound := hav n n (by omega) le_rfl y
  change δ * (b c n).toReal ≤ max ‖y‖ ‖(f c)^[n] y‖ at hbound
  rwa [max_eq_left hy] at hbound

theorem record_height_bound : Specs.YeChenExp.MRecordHeight.record_height_bound_type :=
  record_height_bound_of_disk_avoidance adjacent_return_bound disk_avoidance

end YeChenExp
