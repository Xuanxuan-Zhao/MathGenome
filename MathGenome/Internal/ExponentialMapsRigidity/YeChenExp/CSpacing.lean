import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CSpacing
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CWeighted
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CEnergyDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
import Mathlib.Analysis.Complex.Schwarz
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.OpenMapping
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.SchwarzPick
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CWeighted
noncomputable section

open Function Set Metric D12Complex Filter
open scoped Topology ENNReal

namespace YeChenExp

open Specs.YeChenExp.CSpacing (central_visit_spacing_type)
open Specs.YeChenExp.CWeighted (separated_returns_type)
open private radius_disk_conjugate from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open private puzzlePiece_eq_of_mem from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle

noncomputable def greenReturnTime_conditional : Specs.YeChenExp.CSpacing.greenReturnTime_type :=
  Specs.YeChenExp.CSpacing.greenReturnTime

private theorem greenReturnTime_le_of_return {c : ℂ} {Γ : Set ℂ} {n t : ℕ} {ε : ℝ}
    (ht : 1 ≤ t) (h : ε ≤ (green (centralPiece c Γ n) 0 (a c t)).toReal) :
    Specs.YeChenExp.CSpacing.greenReturnTime c Γ n ε ≤ (t : ℕ∞) := by
  unfold Specs.YeChenExp.CSpacing.greenReturnTime
  exact iInf_le (fun t : {t : ℕ // 1 ≤ t ∧
    ε ≤ (green (centralPiece c Γ n) 0 (a c t)).toReal} => (t.val : ℕ∞)) ⟨t, ht, h⟩

private theorem greenReturnTime_return {c : ℂ} {Γ : Set ℂ} {n t : ℕ} {ε : ℝ}
    (h : Specs.YeChenExp.CSpacing.greenReturnTime c Γ n ε = (t : ℕ∞)) :
    1 ≤ t ∧ ε ≤ (green (centralPiece c Γ n) 0 (a c t)).toReal := by
  unfold Specs.YeChenExp.CSpacing.greenReturnTime at h
  obtain ⟨⟨s, hs⟩, heq⟩ := (ENat.iInf_eq_natCast_iff.mp h).1
  obtain rfl := ENat.natCast_inj.mp heq
  exact hs

private theorem piece_riemann {c : ℂ} {Γ : Set ℂ} {n : ℕ} {z w : ℂ}
    (hΓ : PuzzleBoundary c Γ) (hz : PuzzlePieceDefined c Γ n z)
    (hw : w ∈ puzzlePiece c Γ n z) : IsRiemannComponent (puzzlePiece c Γ n z) w := by
  obtain ⟨hD, hs, hp⟩ := puzzlePiece_domain hΓ hz
  exact isRiemannComponent_of_domain hD.2.1 hs hp hw

private theorem central_defined_mono {c : ℂ} {Γ : Set ℂ} {m n : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hmn : m ≤ n)
    (hn : PuzzlePieceDefined c Γ n 0) : PuzzlePieceDefined c Γ m 0 :=
  fun h => hn (puzzleBoundaryAt_mono hΓ hmn h)

private theorem central_nested {c : ℂ} {Γ : Set ℂ} {m n : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hmn : m ≤ n)
    (hn : PuzzlePieceDefined c Γ n 0) :
    centralPiece c Γ n ⊆ centralPiece c Γ m :=
  puzzlePiece_nested hΓ hmn
    ⟨0, mem_connectedComponentIn hn, mem_connectedComponentIn (central_defined_mono hΓ hmn hn)⟩

private theorem block_energy_bound
    {ε K : ℝ}
    (weighted : ∀ {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m b d : ℕ},
        PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m →
        b ≤ d → d ≤ q →
        (∀ i ∈ Finset.Icc b d, lagPoint c x q i ≠ 0) →
        (∀ i ∈ Finset.Icc b d, ∀ j ∈ Finset.Icc b d, i < j →
          PuzzleActive c Γ x q m i → PuzzleActive c Γ x q m j →
          (green (lagPiece c Γ x q m i) 0 (a c (j - i))).toReal ≤ ε) →
        (∀ M : ℝ, (∀ i ∈ Finset.Icc b d, (lagHeight c Γ x q m i).toReal ≤ M) →
          (∑ i ∈ Finset.Icc b d, (lagHeight c Γ x q m i).toReal ^ (3 / 2 : ℝ)) ≤
            K * max 1 (M ^ (3 / 2 : ℝ))))
    {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m lo hi b d : ℕ} {rStar M₀ : ℝ}
    (hI : EnergyInterval c Γ x q m lo hi rStar)
    (hcentral : PuzzlePieceDefined c Γ (m + hi) 0)
    (hheight : intervalMaxHeight c Γ x q m lo hi ≤ M₀)
    (hlob : lo ≤ b) (hbd : b ≤ d) (hdhi : d ≤ hi)
    (hlength : ((d + 1 - b : ℕ) : ℕ∞) ≤
      Specs.YeChenExp.CSpacing.greenReturnTime c Γ (m + lo) ε) :
    intervalEnergy c Γ x q m b d ≤
      (K * max 1 (M₀ ^ (3 / 2 : ℝ))) * intervalMaxHeight c Γ x q m b d ^ (1 / 2 : ℝ) := by
  obtain ⟨hΓ, hadm, _, hlohi, hhiq, hr, hmark⟩ := hI
  have hsub : Finset.Icc b d ⊆ Finset.Icc lo hi := by
    intro i hi'
    obtain ⟨hib, hid⟩ := Finset.mem_Icc.mp hi'
    exact Finset.mem_Icc.mpr ⟨hlob.trans hib, hid.trans hdhi⟩
  have hnonzero : ∀ i ∈ Finset.Icc b d, lagPoint c x q i ≠ 0 := by
    intro i hi' he
    have hh := hmark i (hsub hi')
    change rStar ≤ ‖lagPoint c x q i‖ at hh
    simp [he, hr.not_ge] at hh
  have hsep : ∀ i ∈ Finset.Icc b d, ∀ j ∈ Finset.Icc b d, i < j →
      PuzzleActive c Γ x q m i → PuzzleActive c Γ x q m j →
      (green (lagPiece c Γ x q m i) 0 (a c (j - i))).toReal ≤ ε := by
    intro i hi' j hj' hij hai _
    obtain ⟨hib, hid⟩ := Finset.mem_Icc.mp hi'
    obtain ⟨hjb, hjd⟩ := Finset.mem_Icc.mp hj'
    have h0 := central_defined_mono hΓ (show m + lo ≤ m + hi by omega) hcentral
    have hUi : lagPiece c Γ x q m i = centralPiece c Γ (m + i) :=
      (puzzleActive_iff hai.1 (hadm i hai.1)).mp hai
    have hnest : lagPiece c Γ x q m i ⊆ centralPiece c Γ (m + lo) := by
      rw [hUi]
      exact central_nested hΓ (by omega)
        (central_defined_mono hΓ (show m + i ≤ m + hi by omega) hcentral)
    have hmono := planeGreen_mono
      (piece_riemann hΓ (hadm i hai.1) hai.2)
      (piece_riemann hΓ h0 (mem_connectedComponentIn h0))
      (y := a c (j - i)) hnest
    have hlt : (green (centralPiece c Γ (m + lo)) 0 (a c (j - i))).toReal < ε := by
      refine lt_of_not_ge fun hge => ?_
      have hle := hlength.trans (greenReturnTime_le_of_return (by omega) hge)
      have hn := ENat.natCast_le_natCast.mp hle
      omega
    exact hmono.trans hlt.le
  have hpow := weighted hΓ hadm hbd (hdhi.trans hhiq) hnonzero hsep M₀
    (fun i hi' => ((intervalMaxHeight_spec c Γ x q m lo hi hlohi).2 i (hsub hi')).trans hheight)
  let u := fun i => (lagHeight c Γ x q m i).toReal
  let δ := intervalMaxHeight c Γ x q m b d
  have hδ := (intervalMaxHeight_spec c Γ x q m b d hbd).2
  change (∑ i ∈ Finset.Icc b d, u i ^ 2) ≤ (K * max 1 (M₀ ^ (3 / 2 : ℝ))) * δ ^ (1 / 2 : ℝ)
  calc
    _ ≤ ∑ i ∈ Finset.Icc b d, u i ^ (3 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi'
      have hu : 0 ≤ u i := ENNReal.toReal_nonneg
      rw [← Real.rpow_natCast, show ((2 : ℕ) : ℝ) = 3 / 2 + 1 / 2 by norm_num,
        Real.rpow_add' hu (by norm_num)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hu (hδ i hi') (by norm_num)) (Real.rpow_nonneg hu _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (ENNReal.toReal_nonneg.trans
        (hδ b (Finset.mem_Icc.mpr ⟨le_rfl, hbd⟩))) _)

private theorem shift_active_of_return
    {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m lo hi s T : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hadm : PuzzleAdmissible c Γ x q m)
    (hret : a c T ∈ centralPiece c Γ (m + hi))
    (hcentral : PuzzlePieceDefined c Γ (m + hi) 0)
    (hslo : lo + T ≤ s) (hshi : s ≤ hi)
    (hs : PuzzleActive c Γ x q m s) :
    PuzzleActive c Γ x q m (s - T) ∧ lagPiece c Γ x q m s ⊆ lagPiece c Γ x q m (s - T) := by
  have hn : m + (s - T) + T = m + s := by omega
  have hmark : (f c)^[T] (lagPoint c x q s) = lagPoint c x q (s - T) := by
    change (f c)^[T] ((f c)^[q - s] x) = (f c)^[q - (s - T)] x
    rw [← iterate_add_apply, show T + (q - s) = q - (s - T) by have := hs.1; omega]
  have hp := puzzlePiece_mapsTo (n := m + (s - T)) (k := T)
    (z := lagPoint c x q s) (hn.symm ▸ hadm s hs.1)
  rw [hn, hmark] at hp
  have hA : a c T ∈ lagPiece c Γ x q m (s - T) := hp hs.2
  have hB := central_nested hΓ (show m + (s - T) ≤ m + hi by omega) hcentral hret
  have heq : lagPiece c Γ x q m (s - T) = centralPiece c Γ (m + (s - T)) :=
    (puzzlePiece_eq_of_mem hA).trans (puzzlePiece_eq_of_mem hB).symm
  have hst : PuzzleActive c Γ x q m (s - T) :=
    (puzzleActive_iff ((Nat.sub_le ..).trans hs.1) (hadm _ ((Nat.sub_le ..).trans hs.1))).mpr heq
  exact ⟨hst, puzzlePiece_nested hΓ (by omega) ⟨0, hs.2, hst.2⟩⟩


open private norm_gap from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.SchwarzPick

/-- A disk map with its value at zero close to the boundary stays close to
that value on smaller disks. -/
private theorem disk_value_lower_bound {g : ℂ → ℂ} {R : ℝ}
    (hg : HolomorphicOn unitDisk g) (hm : MapsTo g unitDisk unitDisk)
    (hR : R < 1) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖g 0‖ - R * (1 - ‖g 0‖ ^ 2) / (1 - R) ≤ ‖g z‖ := by
  have h0 : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hzD : z ∈ unitDisk := mem_ball_zero_iff.mpr (hz.trans_lt hR)
  have ha := hm h0
  have hb := hm hzD
  have ha1 := mem_ball_zero_iff.mp ha
  have hn := DiskAutomorphisms.denominator_ne_zero (g 0) ha (g z) hb
  have hsp := SchwarzPick.value_le g hg hm 0 h0 z hzD
  simp only [sub_zero, star_zero, zero_mul, div_one, norm_div] at hsp
  have hmul := (div_le_iff₀ (norm_pos_iff.mpr hn)).mp hsp
  have hden : ‖1 - star (g 0) * g z‖ ≤ 1 - ‖g 0‖ ^ 2 + ‖g z - g 0‖ := by
    rw [show 1 - star (g 0) * g z =
        (1 - star (g 0) * g 0) - star (g 0) * (g z - g 0) by ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_gap ha, norm_mul, norm_star]
    exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg (g z - g 0)) ha1.le) _
  have hdist : ‖g z - g 0‖ ≤ R * (1 - ‖g 0‖ ^ 2) / (1 - R) := by
    apply (le_div_iff₀ (sub_pos.mpr hR)).mpr
    have h := hmul.trans ((mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hden ((norm_nonneg z).trans hz)))
    linarith
  have htri := norm_sub_le (g z) (g z - g 0)
  rw [show g z - (g z - g 0) = g 0 by abel] at htri
  linarith

private theorem disk_image_of_large_derivative {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hR : R < 1) :
    ∃ j₀ : ℝ, 0 < j₀ ∧
      ∀ F : ℂ → ℂ, HolomorphicOn unitDisk F → MapsTo F unitDisk unitDisk →
        F 0 = 0 → Real.exp (-j₀) ≤ ‖deriv F 0‖ →
        closedBall 0 r ⊆ F '' ball 0 R := by
  let B := fun d : ℝ => d - R * (1 - d ^ 2) / (1 - R)
  have hRp : 0 < R := hr.trans hrR
  have hB : Continuous B := by unfold B; fun_prop
  have hnear : ∀ᶠ j : ℝ in 𝓝 0, r / R < B (Real.exp (-2 * j)) := by
    have hcont : Continuous (fun j : ℝ => B (Real.exp (-2 * j))) := by fun_prop
    apply (isOpen_lt continuous_const hcont).mem_nhds
    simpa [B] using (div_lt_one hRp).mpr hrR
  obtain ⟨η, hη, hηnear⟩ := Metric.mem_nhds_iff.mp hnear
  let j₀ := η / 2
  have hj₀ : 0 < j₀ := half_pos hη
  have hB₀ : r / R < B (Real.exp (-2 * j₀)) :=
    hηnear (mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs, abs_of_pos hj₀]; dsimp [j₀]; linarith))
  refine ⟨j₀, hj₀, ?_⟩
  intro F hF hm hF0 hFd
  let k := Real.exp (-j₀)
  have hk : 0 < k := Real.exp_pos _
  have hk1 : k < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hj₀)
  have h0 : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hdiff : DifferentiableOn ℂ F unitDisk := fun z hz => (hF.2 z hz).differentiableWithinAt
  have hclosed : MapsTo F unitDisk (closedBall (F 0) 1) := by
    rw [hF0]
    exact hm.mono_right ball_subset_closedBall
  let g := fun z => (k : ℂ) * dslope F 0 z
  have hgs : DifferentiableOn ℂ (dslope F 0) unitDisk :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hdiff
  have hg : HolomorphicOn unitDisk g :=
    ⟨isOpen_ball, fun z hz => (differentiableAt_const (c := (k : ℂ))).mul
      (hgs.differentiableAt (isOpen_ball.mem_nhds hz))⟩
  have hgm : MapsTo g unitDisk unitDisk := by
    intro z hz
    have hb : ‖dslope F 0 z‖ ≤ 1 := by
      simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hdiff hclosed hz
    apply mem_ball_zero_iff.mpr
    rw [show g z = (k : ℂ) * dslope F 0 z by rfl, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hk]
    exact (mul_le_of_le_one_right hk.le hb).trans_lt hk1
  have hg0 : Real.exp (-2 * j₀) ≤ ‖g 0‖ := by
    change _ ≤ ‖(k : ℂ) * dslope F 0 0‖
    rw [dslope_same, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk,
      show -2 * j₀ = -j₀ + -j₀ by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left hFd hk.le
  have hBg : B (Real.exp (-2 * j₀)) ≤ B ‖g 0‖ := by
    have hsq : Real.exp (-2 * j₀) ^ 2 ≤ ‖g 0‖ ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hg0 2
    dsimp [B]
    gcongr
  have hboundary : ∀ z ∈ sphere (0 : ℂ) R, r < ‖F z‖ := by
    intro z hz
    have hzR : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
    have hzn : z ≠ 0 := by
      intro he
      exact hRp.ne' (by simpa [he] using hzR.symm)
    have hzbound := disk_value_lower_bound hg hgm hR hzR.le
    have hlarge : r / R < ‖g z‖ := (hB₀.trans_le hBg).trans_le hzbound
    have hgz : ‖g z‖ = k * (‖F z‖ / R) := by
      rw [show g z = (k : ℂ) * dslope F 0 z by rfl, dslope_of_ne _ hzn,
        slope_def_field, sub_zero, hF0, sub_zero, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hk, norm_div, hzR]
    rw [hgz] at hlarge
    exact (div_lt_div_iff_of_pos_right hRp).mp
      (hlarge.trans_le (mul_le_of_le_one_left (by positivity) hk1.le))
  have hsource : ball (0 : ℂ) R ⊆ unitDisk := ball_subset_ball hR.le
  have hclosedSource : closedBall (0 : ℂ) R ⊆ unitDisk := closedBall_subset_ball hR
  have hnonconst : ¬ ∃ w : ℂ, ∀ z ∈ unitDisk, F z = w := by
    rintro ⟨w, hw⟩
    have heq : F =ᶠ[𝓝 0] fun _ => w := Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) hw
    have hzero : deriv F 0 = 0 := heq.deriv_eq.trans (deriv_const _ _)
    exact hk.not_ge (by simpa [hzero, k] using hFd)
  have hopen : IsOpen (F '' ball (0 : ℂ) R) :=
    OpenMapping.image_open_of_nonconstant unitDisk F
      ⟨⟨0, h0⟩, isOpen_ball, (convex_ball 0 1).isPreconnected⟩ hF hnonconst
      _ isOpen_ball hsource
  have hcompact : IsClosed (F '' closedBall (0 : ℂ) R) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (hdiff.continuousOn.mono hclosedSource)).isClosed
  apply IsPreconnected.subset_left_of_subset_union hopen hcompact.isOpen_compl
    (disjoint_compl_right_iff_subset.mpr (image_mono ball_subset_closedBall)) _ _
    (convex_closedBall 0 r).isPreconnected
  · intro w hw
    by_cases hmem : w ∈ F '' closedBall (0 : ℂ) R
    · left
      obtain ⟨z, hz, rfl⟩ := hmem
      refine ⟨z, mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz) ?_), rfl⟩
      intro hnorm
      exact ((mem_closedBall_zero_iff.mp hw).not_gt
        (hboundary z (mem_sphere_zero_iff_norm.mpr hnorm)))
    · exact Or.inr hmem
  · exact ⟨0, mem_closedBall_self hr.le, ⟨0, mem_ball_self hRp, hF0⟩⟩


private theorem green_height_retained {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀ : ℝ, 0 < j₀ ∧
    ∀ {U V : Set ℂ} {w : ℂ}, IsRiemannComponent U 0 → IsRiemannComponent V 0 →
      V ⊆ U → w ≠ 0 → Real.log (conformalRadius U 0 / conformalRadius V 0) ≤ j₀ →
      ε ≤ Specs.YeChenExp.Green.planeGreen U 0 w →
      w ∈ V ∧ ε / 2 ≤ Specs.YeChenExp.Green.planeGreen V 0 w := by
  let r := Real.exp (-ε)
  let R := Real.exp (-(ε / 2))
  have hr : 0 < r := Real.exp_pos _
  have hrR : r < R := Real.exp_lt_exp.mpr (by linarith)
  have hR : R < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨j₀, hj₀, hcover⟩ := disk_image_of_large_derivative hr hrR hR
  refine ⟨j₀, hj₀, ?_⟩
  intro U V w hU hV hVU hw hJ hg
  let p := normalizedRiemannPair V 0
  let q := normalizedRiemannPair U 0
  let F := q.2 ∘ p.1
  have hp : IsNormalizedRiemannPair V 0 p.1 p.2 := normalized_riemann_pair hV
  have hq : IsNormalizedRiemannPair U 0 q.1 q.2 := normalized_riemann_pair hU
  have hsub := connectedComponentIn_mono (0 : ℂ) hVU
  have hF : HolomorphicOn unitDisk F ∧ MapsTo F unitDisk unitDisk ∧ F 0 = 0 ∧
      ‖deriv F 0‖ * conformalRadius U 0 = conformalRadius V 0 := by
    simpa only [id_eq, id_comp, deriv_id, norm_one, one_mul, F, p, q] using
      (radius_disk_conjugate (f := id) hV hU
        ⟨hV.1.connectedComponentIn, fun _ _ => differentiableAt_id⟩ hsub)
  have hRU : 0 < conformalRadius U 0 := conformalRadius_pos hU
  have hRV : 0 < conformalRadius V 0 := conformalRadius_pos hV
  have hquot : 0 < conformalRadius U 0 / conformalRadius V 0 := div_pos hRU hRV
  have hFd : Real.exp (-j₀) ≤ ‖deriv F 0‖ := by
    have hle := (Real.log_le_iff_le_exp hquot).mp hJ
    rw [Real.exp_neg]
    apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).2
    have hh := (div_le_iff₀ hRV).mp hle
    calc
      1 = conformalRadius U 0 / conformalRadius U 0 := (div_self hRU.ne').symm
      _ ≤ ‖deriv F 0‖ * Real.exp j₀ := by
        apply (div_le_iff₀ hRU).mpr
        rw [← hF.2.2.2] at hh
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hh
  have hwU : w ∈ connectedComponentIn U 0 := by
    by_contra hnot
    rw [planeGreen_zero hnot] at hg
    exact hε.not_ge hg
  have hcoord : ‖q.2 w‖ ≤ r := by
    have hlog := planeGreen_eq_riemann hU hq.2.1 hq.2.2.1 hwU hw
    rw [hlog] at hg
    have hnorm : 0 < ‖q.2 w‖ := norm_pos_iff.mpr fun hzero =>
      hw (by rw [← hq.2.1.2.2.2.2.2 hwU, hzero, hq.2.2.1])
    exact (Real.log_le_iff_le_exp hnorm).mp (by linarith)
  obtain ⟨z, hz, hzq⟩ := hcover F hF.1 hF.2.1 hF.2.2.1 hFd
    (mem_closedBall_zero_iff.mpr hcoord)
  have hzD : z ∈ unitDisk := ball_subset_ball hR.le hz
  have hpz := hp.2.1.2.2.1 hzD
  have heq : p.1 z = w := by
    have hinv : LeftInvOn q.1 q.2 (connectedComponentIn U 0) := hq.2.1.2.2.2.2.2
    exact hinv.injOn (hsub hpz) hwU hzq
  have hwV : w ∈ connectedComponentIn V 0 := heq ▸ hpz
  have hpw : p.2 w = z := by rw [← heq]; exact hp.2.1.2.2.2.2.1 hzD
  refine ⟨connectedComponentIn_subset _ _ hwV, ?_⟩
  rw [planeGreen_eq_riemann hV hp.2.1 hp.2.2.1 hwV hw, hpw]
  have hz0 : z ≠ 0 := fun h => hw (heq.symm.trans (h ▸ hp.2.2.1))
  have hzR : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
  have hlog := (Real.log_le_iff_le_exp (norm_pos_iff.mpr hz0)).mpr hzR
  linarith

theorem central_visit_spacing_conditional :
    separated_returns_type → central_visit_spacing_type := by
  intro weighted
  obtain ⟨ε, K, hε, hK, hweighted⟩ := weighted (3 / 2) (by norm_num) (by norm_num)
  obtain ⟨j₀, hj₀, hretained⟩ := green_height_retained hε
  refine ⟨ε, j₀, hε, hj₀, ?_, ?_⟩
  · intro M₀
    refine ⟨K * max 1 (M₀ ^ (3 / 2 : ℝ)), mul_pos hK (zero_lt_one.trans_le (le_max_left _ _)), ?_⟩
    intro c Γ x q m lo hi rStar hI hcentral _ hheight b d hb hbd hd hlen
    exact block_energy_bound (fun hΓ hadm hbd hdq hne hsep =>
      (hweighted hΓ hadm hbd hdq hne hsep).2.1) hI hcentral hheight hb hbd hd hlen
  · intro c Γ x q m lo hi rStar hI hcentral hJ T hT
    obtain ⟨hΓ, hadm, _, hlohi, _, _, _⟩ := hI
    have hcentLo := central_defined_mono hΓ (show m + lo ≤ m + hi by omega) hcentral
    have hU := piece_riemann hΓ hcentLo (mem_connectedComponentIn hcentLo)
    have hV := piece_riemann hΓ hcentral (mem_connectedComponentIn hcentral)
    obtain ⟨hTp, hg⟩ := greenReturnTime_return hT
    obtain ⟨hmem, hh⟩ := hretained hU hV
      (central_nested hΓ (by omega) hcentral)
      (iterate_ne_zero hΓ.1 (by omega : 0 < T) 0) hJ hg
    exact ⟨hh, fun s hslo hshi hs =>
      shift_active_of_return hΓ hadm hmem hcentral hslo hshi hs⟩

end YeChenExp

theorem _root_.«YeChenExp».«central_visit_spacing» : _root_.«Specs».«YeChenExp».«CSpacing».«central_visit_spacing_type» :=
  @_root_.«YeChenExp».«central_visit_spacing_conditional» (@_root_.«YeChenExp».«separated_returns»)
noncomputable def _root_.«YeChenExp».«greenReturnTime» : _root_.«Specs».«YeChenExp».«CSpacing».«greenReturnTime_type» :=
  @_root_.«YeChenExp».«greenReturnTime_conditional»
