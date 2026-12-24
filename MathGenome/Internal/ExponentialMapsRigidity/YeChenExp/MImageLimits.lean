import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MImageLimits
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M141
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImages
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Normal
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch23.OmittedValueNormality
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M141
noncomputable section

open Filter Function Set Metric D12Complex
open scoped Topology ENNReal

namespace YeChenExp

open Specs.YeChenExp.MImageLimits
open private puzzlePiece_eq_of_mem from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
open private centered_chart_height terminal_chart exp_inj_dist from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
open private iterate_exponential_ne_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef
open private f_differentiable from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep
open private real_deriv_log_norm from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe

private theorem closedDisk_sub_unit {R : ℝ} (hR : R < 1) :
    closedBall (0 : ℂ) R ⊆ unitDisk :=
  closedBall_subset_ball hR

private theorem compact_sub_closedDisk {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ unitDisk) :
    ∃ R : ℝ, 0 ≤ R ∧ R < 1 ∧ K ⊆ closedBall (0 : ℂ) R := by
  by_cases hne : K.Nonempty
  · obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    refine ⟨‖z‖, norm_nonneg _, ?_, fun w hw => ?_⟩
    · simpa only [unitDisk, Specs.YeChenExp.Base.unitDisk, Specs.YeChenExp.Base.disk,
        mem_ball, dist_zero_right] using hKD hz
    · simpa only [mem_closedBall, dist_zero_right] using (show ‖w‖ ≤ ‖z‖ from hmax hw)
  · exact ⟨0, le_rfl, zero_lt_one, fun z hz => (hne ⟨z, hz⟩).elim⟩

private theorem source_center {c : ℂ} {r : ℕ → ℝ} {Γ : Set ℂ} {m : ℕ}
    {H : SourceDiskData} {n i : ℕ}
    (hh : IsLagRiemannPair c Γ (H.x n) (H.q n) m (H.q n)
      (H.chart n (H.q n)) (H.invChart n (H.q n))) :
    sourceImage c r H n i 0 = lagPoint c (H.x n) (H.q n) i / (r n : ℂ) := by
  change (f c)^[H.q n - i] (H.chart n (H.q n) 0) / _ = _
  rw [hh.2]
  change (Specs.YeChenExp.Exp.f c)^[H.q n - i] _ / _ = _
  simp only [lagPoint, Specs.YeChenExp.CPuzzleDef.lagPoint, Nat.sub_self, iterate_zero, id_eq]

private theorem source_holomorphic {c : ℂ} {r : ℕ → ℝ} {Γ : Set ℂ} {m : ℕ}
    {H : SourceDiskData} {n : ℕ} (i : ℕ)
    (hh : IsLagRiemannPair c Γ (H.x n) (H.q n) m (H.q n)
      (H.chart n (H.q n)) (H.invChart n (H.q n))) :
    HolomorphicOn unitDisk (sourceImage c r H n i) := by
  refine ⟨isOpen_ball, fun z hz => ?_⟩
  exact (((f_differentiable c).iterate _ _).comp z (hh.1.1.2 z hz)).div_const _

private theorem source_ne_zero {c : ℂ} {r : ℕ → ℝ} {H : SourceDiskData}
    {n i : ℕ} (hc : c ≠ 0) (hr : r n ≠ 0) (hi : i < H.q n) (z : ℂ) :
    sourceImage c r H n i z ≠ 0 :=
  div_ne_zero (iterate_exponential_ne_zero hc (Nat.sub_pos_of_lt hi) _) (Complex.ofReal_ne_zero.mpr hr)

private theorem eventually_terminal_height {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ}
    {U : Specs.YeChenExp.Limits.FreeUltrafilter} {r : ℕ → ℝ} {m : ℕ}
    {H : SourceDiskData} (h : IsSourceDiskHistory c μ Γ U r m H) :
    ∀ᶠ n in Specs.YeChenExp.Limits.freeFilter U,
      lagPiece c Γ (H.x n) (H.q n) m 0 = centralPiece c Γ m ∧
      1 ≤ (lagHeight c Γ (H.x n) (H.q n) m 0).toReal := by
  have : (Specs.YeChenExp.Limits.freeFilter U).NeBot := U.1.neBot
  obtain ⟨_, hb, hr, ha, hmarks, _, hw⟩ := h
  obtain ⟨A, hA, hmarks⟩ := hmarks.1
  obtain ⟨D, hD, hw⟩ := hw.2
  have he : ∀ᶠ n in Specs.YeChenExp.Limits.freeFilter U,
      lagPiece c Γ (H.x n) (H.q n) m 0 = centralPiece c Γ m := by
    filter_upwards [hw] with n hn
    have hmem : 0 ∈ lagPiece c Γ (H.x n) (H.q n) m 0 := by
      by_contra hnot
      have hh := lagHeight_of_zero_not_mem c Γ (H.x n) (H.q n) m 0 hnot
      change 1 ≤ D * relativeWidth c Γ (H.x n) (H.q n) m (H.q n) at hn
      simp [relativeWidth, hh] at hn
      linarith
    change puzzlePiece c Γ (m + 0) (lagPoint c (H.x n) (H.q n) 0) =
      puzzlePiece c Γ m 0
    simpa only [Nat.add_zero] using puzzlePiece_eq_of_mem hmem
  obtain ⟨k, hk, hadeq⟩ := (ha.and he).exists
  obtain ⟨φ, η, hφ, hφ0⟩ := terminal_chart hb hk.2.1 hadeq
  have hzero : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hη0 : η 0 = 0 := by
    simpa only [hφ0] using hφ.2.2.2.2.1 hzero
  have hηc := (hφ.2.1.2 0 (hφ0 ▸ hφ.2.2.1 hzero)).continuousAt
  have hy : Tendsto (fun n => lagPoint c (H.x n) (H.q n) 0)
      (Specs.YeChenExp.Limits.freeFilter U) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hmarks
    simpa using hr.2.const_mul A
  have ht : Tendsto (fun n => ‖η (lagPoint c (H.x n) (H.q n) 0)‖)
      (Specs.YeChenExp.Limits.freeFilter U) (𝓝 0) := by
    simpa [hη0] using (hηc.tendsto.comp hy).norm
  filter_upwards [ha, he, ht.eventually_lt_const (Real.exp_pos (-1))] with n hn heq hsmall
  obtain ⟨_, _, hf, _⟩ := centered_chart_height hb hn.2.1 (by omega : 0 < H.q n)
    (heq.symm ▸ hφ) hφ0
  refine ⟨heq, ?_⟩
  rw [hf] at hsmall
  linarith [Real.exp_lt_exp.mp hsmall]

open Specs.YeChenExp.Limits (FreeUltrafilter freeFilter)
open Specs.YeChenExp.M141 (singular_orbit_scale_type)
open private chordal_finite_le_dist from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Normal

private theorem disk_zero : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one

private theorem freeLimit_mem_closedBall {U : FreeUltrafilter} {v : ℕ → ℂ} {B : ℝ}
    (h : ∀ᶠ n in freeFilter U, ‖v n‖ ≤ B) :
    ∃ a, Tendsto v (freeFilter U) (𝓝 a) := by
  let F := U.1.map v
  have hF : closedBall (0 : ℂ) B ∈ F :=
    h.mono fun n hn => mem_closedBall_zero_iff.mpr hn
  obtain ⟨a, _, ha⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds' F hF
  exact ⟨a, ha⟩

private theorem disk_holomorphic_limit {U : FreeUltrafilter} {v : ℕ → ℂ → ℂ}
    (hv : ∀ᶠ n in freeFilter U, HolomorphicOn unitDisk (v n))
    (hb : ∀ R : ℝ, 0 ≤ R → R < 1 → ∃ B : ℝ, 0 < B ∧
      ∀ᶠ n in freeFilter U, ∀ z ∈ closedBall (0 : ℂ) R, ‖v n z‖ ≤ B ∧ ‖deriv (v n) z‖ ≤ B) :
    ∃ g, TendstoLocallyUniformlyOn v g (freeFilter U) unitDisk ∧ HolomorphicOn unitDisk g := by
  classical
  have : (freeFilter U).NeBot := U.1.neBot
  have hp (z : ℂ) (hz : z ∈ unitDisk) : ∃ a, Tendsto (fun n => v n z) (freeFilter U) (𝓝 a) := by
    obtain ⟨B, _, hB⟩ := hb ‖z‖ (norm_nonneg _) (mem_ball_zero_iff.mp hz)
    exact freeLimit_mem_closedBall <| hB.mono fun n hn =>
      (hn z (mem_closedBall_zero_iff.mpr le_rfl)).1
  choose g hg using hp
  let G := fun z : ℂ => if hz : z ∈ unitDisk then g z hz else 0
  have hG (z : ℂ) (hz : z ∈ unitDisk) :
      Tendsto (fun n => v n z) (freeFilter U) (𝓝 (G z)) := by simpa [G, hz] using hg z hz
  have hc : TendstoLocallyUniformlyOn v G (freeFilter U) unitDisk := by
    apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
    intro z hz
    obtain ⟨R, hzR, hR⟩ := exists_between (mem_ball_zero_iff.mp hz : ‖z‖ < 1)
    have hR0 := (norm_nonneg z).trans hzR.le
    obtain ⟨B, hBp, hB⟩ := hb R hR0 hR
    let K := closedBall (0 : ℂ) R
    have hsub : K ⊆ unitDisk := closedDisk_sub_unit hR
    refine ⟨K, mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hzR)) ball_subset_closedBall), ?_⟩
    have he : ∀ᶠ n in freeFilter U, ∀ x ∈ K, ∀ y ∈ K,
        dist (v n x) (v n y) ≤ B * dist x y := by
      filter_upwards [hv, hB] with n hn hnb x hx y hy
      rw [dist_eq_norm, dist_eq_norm]
      exact Convex.norm_image_sub_le_of_norm_deriv_le
        (fun w hw => hn.2 w (hsub hw)) (fun w hw => (hnb w hw).2)
        (convex_closedBall _ _) hy hx
    have hLip (x : ℂ) (hx : x ∈ K) (y : ℂ) (hy : y ∈ K) :
        dist (G x) (G y) ≤ B * dist x y :=
      le_of_tendsto ((hG x (hsub hx)).dist (hG y (hsub hy))) <|
        he.mono fun n hn => hn x hx y hy
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let d := ε / (3 * B)
    have hd : 0 < d := by dsimp [d]; positivity
    obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : ℂ) R).elim_nhds_subcover'
      (fun x _ => ball x d) (fun x _ => ball_mem_nhds x hd)
    have hcent : ∀ᶠ n in freeFilter U, ∀ x ∈ s, dist (G x) (v n x) < ε / 3 := by
      apply (eventually_all_finset s).mpr
      intro x _
      exact ((hG x (hsub x.property)).eventually
        (ball_mem_nhds (G x) (show 0 < ε / 3 by positivity))).mono fun _ hn =>
          (dist_comm _ _).trans_lt (mem_ball.mp hn)
    filter_upwards [he, hcent] with n hne hnc x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs hx)
    have hsmall : B * dist x y < ε / 3 := by
      calc
        B * dist x y < B * d := mul_lt_mul_of_pos_left hxy hBp
        _ = ε / 3 := by dsimp [d]; field_simp
    calc
      dist (G x) (v n x) ≤ dist (G x) (G y) + (dist (G y) (v n y) + dist (v n y) (v n x)) :=
        (dist_triangle _ _ _).trans (add_le_add_right (dist_triangle _ _ _) _)
      _ < ε := by
        have h1 := hLip x hx y y.property
        have h2 := hnc y hy
        have h3 := hne y y.property x hx
        rw [dist_comm (y : ℂ) x] at h3
        linarith
  have hd := hc.differentiableOn (hv.mono fun n hn z hz => (hn.2 z hz).differentiableWithinAt)
    (isOpen_ball : IsOpen unitDisk)
  exact ⟨G, hc, isOpen_ball, fun z hz => (hd z hz).differentiableAt (isOpen_ball.mem_nhds hz)⟩

private theorem eventually_source_heights (scale : singular_orbit_scale_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {m : ℕ}
    {H : SourceDiskData} (h : IsSourceDiskHistory c μ Γ U r m H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in freeFilter U, ∀ i ∈ Finset.Ico 1 (H.q n),
      lagHeight c Γ (H.x n) (H.q n) m i ≤ ENNReal.ofReal M := by
  obtain ⟨hreg, hΓ, hr, ha, ⟨⟨A, hAp, hA⟩, _⟩, ⟨δ, hδp, hδ⟩, _⟩ := h
  obtain ⟨_, _, _, _, _, _, _, hscale⟩ := scale c μ Γ hreg hΓ
  let K := max 1 (A / δ)
  obtain ⟨M, hMp, hM⟩ := hscale K (le_max_left _ _)
  refine ⟨M, hMp.le, ?_⟩
  filter_upwards [ha, hA, hδ] with n hn hnA hnδ i hi
  obtain ⟨hi1, hiq⟩ := Finset.mem_Ico.mp hi
  apply (hM (H.x n) (H.q n) m i hn.2.1 hi1 hiq.le (Or.inr hiq) ?_).2
  calc
    ‖lagPoint c (H.x n) (H.q n) 0‖ ≤ A * r n := hnA
    _ = (A / δ) * (δ * r n) := by field_simp
    _ ≤ K * ‖lagPoint c (H.x n) (H.q n) i‖ :=
      (mul_le_mul_of_nonneg_left (hnδ i hi1 hiq.le) (div_nonneg hAp.le hδp.le)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

private theorem source_center_bounds {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ}
    {U : FreeUltrafilter} {r : ℕ → ℝ} {m : ℕ} {H : SourceDiskData}
    (h : IsSourceDiskHistory c μ Γ U r m H) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ᶠ n in freeFilter U,
      ‖sourceImage c r H n 0 0‖ ≤ A ∧ ∀ i ≤ H.q n, a ≤ ‖sourceImage c r H n i 0‖ := by
  obtain ⟨_, _, hr, ha, ⟨⟨A, hAp, hA⟩, ⟨B, hBp, hB⟩⟩, ⟨δ, hδp, hδ⟩, _⟩ := h
  refine ⟨min (1 / B) δ, A, lt_min (one_div_pos.mpr hBp) hδp, hAp, ?_⟩
  filter_upwards [ha, hA, hB, hδ] with n hn hnA hnB hnδ
  have hrn := hr.1 n
  have he (i : ℕ) :
      ‖sourceImage c r H n i 0‖ = ‖lagPoint c (H.x n) (H.q n) i‖ / r n := by
    rw [source_center (i := i) (hn.2.2 _ le_rfl), norm_div, Complex.norm_real, Real.norm_of_nonneg hrn.le]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [he 0, div_le_iff₀ hrn]
    exact hnA
  · rw [he i, le_div_iff₀ hrn]
    by_cases hz : i = 0
    · subst i
      apply (mul_le_mul_of_nonneg_right (min_le_left (1 / B) δ) hrn.le).trans
      rwa [one_div, inv_mul_eq_div, div_le_iff₀ hBp, mul_comm]
    · exact (mul_le_mul_of_nonneg_right (min_le_right (1 / B) δ) hrn.le).trans
        (hnδ i (Nat.pos_of_ne_zero hz) hi)

/-- Convert the logarithmic lift estimates into bounds for the scaled terminal image. -/
private theorem terminal_estimates (scale : singular_orbit_scale_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {m : ℕ}
    {H : SourceDiskData} (h : IsSourceDiskHistory c μ Γ U r m H)
    {R : ℝ} (hR : R < 1) :
    ∃ d a B : ℝ, 0 < d ∧ 0 < a ∧ 0 < B ∧
      (∀ z ∈ closedBall (0 : ℂ) R, ball z d ⊆ unitDisk) ∧
      ∀ᶠ n in freeFilter U, ∀ z ∈ closedBall (0 : ℂ) R,
        InjOn (sourceImage c r H n 0) (ball z d) ∧
        a ≤ ‖sourceImage c r H n 0 z‖ ∧ a ≤ ‖deriv (sourceImage c r H n 0) z‖ ∧
        ‖sourceImage c r H n 0 z‖ ≤ B ∧ ‖deriv (sourceImage c r H n 0) z‖ ≤ B := by
  obtain ⟨S, hRS, hS⟩ := exists_between hR
  let K := closedBall (0 : ℂ) S
  obtain ⟨M, hM, hh⟩ := eventually_source_heights scale h
  obtain ⟨s, A, B, hs, hA, hB, _, hlocal⟩ :=
    lagMap_local_bounds K (isCompact_closedBall _ _) (closedDisk_sub_unit hS) M hM
  obtain ⟨a, b, ha, hb, hC⟩ := source_center_bounds h
  have hterminal := eventually_terminal_height h
  obtain ⟨_, hΓ, _, hadm, _, _, ⟨⟨D, hD, hU⟩, ⟨E, hE, hL⟩⟩⟩ := h
  -- On this smaller disk the lift moves by less than one exponential period.
  let d := min s (min (S - R) (Real.pi / (B * D)))
  let α := a * Real.exp (-(B * D))
  let β := b * Real.exp (B * D)
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hd : 0 < d := lt_min hs (lt_min (sub_pos.mpr hRS) (by positivity))
  have hds : d ≤ s := min_le_left _ _
  have hdR : d ≤ S - R := (min_le_right _ _).trans (min_le_left _ _)
  have hdπ : d ≤ Real.pi / (B * D) := (min_le_right _ _).trans (min_le_right _ _)
  have hball (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) : ball z d ⊆ K :=
    (ball_subset_ball' (show d + dist z 0 ≤ S from by
      have := mem_closedBall.mp hz
      linarith)).trans ball_subset_closedBall
  refine ⟨d, min α (α * (A / E)), max β (β * (B * D)), hd,
    lt_min hα (by positivity), hβ.trans_le (le_max_left _ _),
    fun z hz => (hball z hz).trans (closedDisk_sub_unit hS), ?_⟩
  filter_upwards [hadm, hh, hC, hU, hL, hterminal] with n hn hnh hc hu hl ht
  let W := Specs.YeChenExp.CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m (H.q n)
  let L := Specs.YeChenExp.CWidthDef.relativeLagMap c (H.x n) (H.q n) (H.q n)
    (H.chart n (H.q n))
  let g := sourceImage c r H n 0
  have hW : 1 / E ≤ W ∧ W ≤ D := by
    refine ⟨?_, ?_⟩
    · apply (div_le_iff₀ hE).mpr
      simpa only [W, mul_comm] using hl
    · simpa only [W, mul_one] using hu
  have chart := hn.2.2 (H.q n) le_rfl
  have hloc (z : ℂ) (hz : z ∈ K) :
      UnivalentOn (ball z s) L ∧ A * W ≤ ‖deriv L z‖ ∧
        ‖deriv L z‖ ≤ B * W ∧ ‖L z‖ ≤ B * W :=
    (hlocal hΓ hn.2.1 le_rfl chart hnh).2 hn.1 ht.1 ht.2 z hz
  have heq (z : ℂ) : g z = g 0 * Complex.exp (L z) := by
    change (Specs.YeChenExp.Exp.f c)^[H.q n - 0] (H.chart n (H.q n) z) / (r n : ℂ) = _
    rw [Nat.sub_zero, relativeLagMap_exp hn.1 le_rfl chart]
    have hcent : g 0 = _ := source_center (r := r) (i := 0) chart
    rw [hcent]
    change _ * Complex.exp (L z) / _ = _
    ring
  have hLd (z : ℂ) (hz : z ∈ K) : DifferentiableAt ℂ L z :=
    (hloc z hz).1.1.2 z (mem_ball_self hs)
  have hLupper (z : ℂ) (hz : z ∈ K) : ‖deriv L z‖ ≤ B * D :=
    (hloc z hz).2.2.1.trans (mul_le_mul_of_nonneg_left hW.2 hB.le)
  intro z hz
  have hzK := closedBall_subset_closedBall hRS.le hz
  have hnL : ‖L z‖ ≤ B * D :=
    (hloc z hzK).2.2.2.trans (mul_le_mul_of_nonneg_left hW.2 hB.le)
  have hgne : g 0 ≠ 0 := norm_pos_iff.mp (ha.trans_le (hc.2 0 (Nat.zero_le _)))
  have hnorm : α ≤ ‖g z‖ ∧ ‖g z‖ ≤ β := by
    rw [heq, norm_mul, Complex.norm_exp]
    have hRe := Complex.abs_re_le_norm (L z)
    exact ⟨mul_le_mul (hc.2 0 (Nat.zero_le _))
        (Real.exp_le_exp_of_le (by linarith [neg_abs_le (L z).re])) (Real.exp_pos _).le (norm_nonneg _),
      mul_le_mul hc.1 (Real.exp_le_exp_of_le (by linarith [le_abs_self (L z).re]))
        (Real.exp_pos _).le hb.le⟩
  have hder : ‖deriv g z‖ = ‖g z‖ * ‖deriv L z‖ := by
    have hdg : HasDerivAt (fun w => g 0 * Complex.exp (L w))
        (g 0 * (Complex.exp (L z) * deriv L z)) z := (((Complex.hasDerivAt_exp (L z)).comp z (hLd z hzK).hasDerivAt).const_mul (g 0))
    have hfun : g = fun w => g 0 * Complex.exp (L w) := funext heq
    rw [hfun, hdg.deriv, ← mul_assoc, norm_mul]
  have hderLow : α * (A / E) ≤ ‖deriv g z‖ := by
    rw [hder]
    apply mul_le_mul hnorm.1 _ (by positivity) (norm_nonneg _)
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left hW.1 hA.le).trans (hloc z hzK).2.1
  have hderUpper : ‖deriv g z‖ ≤ β * (B * D) := by
    rw [hder]
    exact mul_le_mul hnorm.2 (hLupper z hzK) (norm_nonneg _) hβ.le
  refine ⟨?_, (min_le_left _ _).trans hnorm.1, (min_le_right _ _).trans hderLow,
    hnorm.2.trans (le_max_left _ _), hderUpper.trans (le_max_right _ _)⟩
  intro x hx y hy hxy
  change g x = g y at hxy
  rw [heq x, heq y] at hxy
  apply (hloc z hzK).1.2 (ball_subset_ball hds hx) (ball_subset_ball hds hy)
  apply exp_inj_dist (mul_left_cancel₀ hgne hxy)
  have hdist : dist x y < 2 * d := (dist_triangle x z y).trans_lt (by
    have hx' := mem_ball.mp hx
    have hy' := mem_ball.mp hy
    rw [dist_comm z y]
    linarith)
  calc
    dist (L x) (L y) ≤ B * D * dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      exact Convex.norm_image_sub_le_of_norm_deriv_le hLd hLupper (convex_closedBall _ _)
        (hball z hz hy) (hball z hz hx)
    _ < B * D * (2 * d) := mul_lt_mul_of_pos_left hdist (mul_pos hB hD)
    _ ≤ 2 * Real.pi := by
      have := (le_div_iff₀ (mul_pos hB hD)).mp hdπ
      nlinarith

private theorem source_logDeriv_bound (scale : singular_orbit_scale_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {m : ℕ}
    {H : SourceDiskData} (h : IsSourceDiskHistory c μ Γ U r m H)
    {R : ℝ} (hR : R < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in freeFilter U, ∀ i < H.q n,
      ∀ z ∈ closedBall (0 : ℂ) R,
        ‖deriv (sourceImage c r H n i) z / sourceImage c r H n i z‖ ≤ C := by
  obtain ⟨d, _, _, hd, _, _, hsub, he⟩ := terminal_estimates scale h hR
  obtain ⟨_, hΓ, hr, hadm, _⟩ := h
  refine ⟨4 / d, by positivity, ?_⟩
  filter_upwards [he, hadm] with n hn ha i hi z hz
  let g := sourceImage c r H n i
  have hne (w : ℂ) : g w ≠ 0 := source_ne_zero hΓ.1 (hr.1 n).ne' hi w
  have hf := sourceImage_factor c r H n i (hr.1 n).ne' hi.le
  have hinj : InjOn g (ball z d) := by
    intro x hx y hy hxy
    apply (hn z hz).1 hx hy
    simpa only [hf, comp_apply] using congrArg (Specs.YeChenExp.Scales.rescaledIterate c r (fun _ => i) n) hxy
  have hq := quarter g z d hd ⟨⟨isOpen_ball, fun w hw =>
    (source_holomorphic i (ha.2.2 _ le_rfl)).2 w (hsub z hz hw)⟩, hinj⟩
  have hb : d * ‖deriv g z‖ / 4 ≤ ‖g z‖ := by
    by_contra! hlt
    obtain ⟨w, _, hw⟩ := hq (show (0 : ℂ) ∈ ball (g z) (d * ‖deriv g z‖ / 4) from
      by simpa only [mem_ball, dist_zero_left] using hlt)
    exact hne w hw
  change ‖deriv g z / g z‖ ≤ 4 / d
  rw [norm_div, div_le_div_iff₀ (norm_pos_iff.mpr (hne z)) hd]
  linarith

private theorem modulus_comparison {g : ℂ → ℂ} {R C : ℝ}
    (hR : 0 ≤ R) (_hC : 0 ≤ C) (hg : ∀ z ∈ closedBall (0 : ℂ) R, DifferentiableAt ℂ g z)
    (hne : ∀ z ∈ closedBall (0 : ℂ) R, g z ≠ 0)
    (hb : ∀ z ∈ closedBall (0 : ℂ) R, ‖deriv g z / g z‖ ≤ C)
    (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) :
    ‖g 0‖ * Real.exp (-(C * R)) ≤ ‖g z‖ := by
  let path : ℝ → ℂ := fun t => (t : ℂ) * z
  let P : ℝ → ℝ := fun t => Real.log ‖g (path t)‖
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : path t ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff] at hz ⊢
    dsimp [path]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt P ((z * deriv g (path t)) / g (path t)).re t := by
    have hp : HasDerivAt path z t := by
      simpa [path] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    have hcomp := ((hg _ (hpath t ht)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hp
    simpa [P, mul_comm] using real_deriv_log_norm hcomp (hne _ (hpath t ht))
  have hlog := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hder t ht).hasDerivWithinAt) (C := C * R) (by
      intro t ht
      have hm := hpath t (Ico_subset_Icc_self ht)
      rw [Real.norm_eq_abs, mul_div_assoc]
      exact (Complex.abs_re_le_norm _).trans <| by
        rw [norm_mul]
        exact (mul_le_mul (mem_closedBall_zero_iff.mp hz) (hb _ hm)
          (norm_nonneg _) hR).trans_eq (mul_comm R C))
  have hP0 : P 0 = Real.log ‖g 0‖ := by simp [P, path]
  have hP1 : P 1 = Real.log ‖g z‖ := by simp [P, path]
  rw [hP0, hP1, Real.norm_eq_abs] at hlog
  have hc0 := norm_pos_iff.mpr (hne 0 (mem_closedBall_self hR))
  calc
    ‖g 0‖ * Real.exp (-(C * R)) = Real.exp (Real.log ‖g 0‖ - C * R) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hc0]
    _ ≤ Real.exp (Real.log ‖g z‖) := by
      exact Real.exp_le_exp_of_le (by linarith [(abs_le.mp hlog).1])
    _ = ‖g z‖ := Real.exp_log (norm_pos_iff.mpr (hne z hz))

private theorem source_lower_bound (scale : singular_orbit_scale_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {m : ℕ}
    {H : SourceDiskData} (h : IsSourceDiskHistory c μ Γ U r m H)
    (K : Set ℂ) (hK : IsCompact K) (hKD : K ⊆ unitDisk) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in freeFilter U,
      ∀ i < H.q n, ∀ z ∈ K, a ≤ ‖sourceImage c r H n i z‖ := by
  obtain ⟨R, hR₀, hR, hsub⟩ := compact_sub_closedDisk hK hKD
  obtain ⟨a, _, ha, _, hc⟩ := source_center_bounds h
  obtain ⟨C, hC, hlog⟩ := source_logDeriv_bound scale h hR
  obtain ⟨_, hΓ, hr, hadm, _⟩ := h
  refine ⟨a * Real.exp (-(C * R)), by positivity, ?_⟩
  filter_upwards [hc, hlog, hadm] with n hn hl hh i hi z hz
  have hhol := source_holomorphic (r := r) i (hh.2.2 _ le_rfl)
  have hcomp := modulus_comparison hR₀ hC.le
    (fun w hw => hhol.2 w (closedDisk_sub_unit hR hw))
    (fun w _ => source_ne_zero hΓ.1 (hr.1 n).ne' hi w) (hl i hi) z (hsub hz)
  exact (mul_le_mul_of_nonneg_right (hn.2 i hi.le) (Real.exp_pos _).le).trans hcomp

private theorem source_terminal_limit (scale : singular_orbit_scale_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {m : ℕ}
    {H : SourceDiskData} (h : IsSourceDiskHistory c μ Γ U r m H) :
    ∃ G : ℂ → ℂ, TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0) G
        (freeFilter U) unitDisk ∧ HolomorphicOn unitDisk G ∧
      ∀ z ∈ unitDisk, G z ≠ 0 ∧ deriv G z ≠ 0 := by
  have : (freeFilter U).NeBot := U.1.neBot
  have hhol : ∀ᶠ n in freeFilter U, HolomorphicOn unitDisk (sourceImage c r H n 0) :=
    h.2.2.2.1.mono fun _ hn => source_holomorphic 0 (hn.2.2 _ le_rfl)
  obtain ⟨G, hG, hGh⟩ := disk_holomorphic_limit hhol (by
    intro R _ hR
    obtain ⟨_, _, B, _, _, hB, _, he⟩ := terminal_estimates scale h hR
    exact ⟨B, hB, he.mono fun n hn z hz => (hn z hz).2.2.2⟩)
  have hd := hG.deriv (hhol.mono fun n hn z hz => (hn.2 z hz).differentiableWithinAt)
    (isOpen_ball : IsOpen unitDisk)
  refine ⟨G, hG, hGh, fun z hz => ?_⟩
  obtain ⟨_, a, _, _, ha, _, _, he⟩ :=
    terminal_estimates scale h (mem_ball_zero_iff.mp hz)
  have hmem : z ∈ closedBall (0 : ℂ) ‖z‖ := mem_closedBall_zero_iff.mpr le_rfl
  exact ⟨norm_pos_iff.mp (ha.trans_le (ge_of_tendsto (hG.tendsto_at hz).norm
      (he.mono fun n hn => (hn z hmem).2.1))),
    norm_pos_iff.mp (ha.trans_le (ge_of_tendsto (hd.tendsto_at hz).norm
      (he.mono fun n hn => (hn z hmem).2.2.1)))⟩

private theorem disk_holomorphic_deriv {g : ℂ → ℂ} (hg : HolomorphicOn unitDisk g) :
    HolomorphicOn unitDisk (deriv g) := by
  have hd : DifferentiableOn ℂ g unitDisk := fun z hz => (hg.2 z hz).differentiableWithinAt
  exact ⟨hg.1, fun z hz => ((hd.analyticOnNhd hg.1 z hz).deriv).differentiableAt⟩

open LocalZeroFactorization in
/-- Hurwitz's zero-free alternative for an arbitrary nontrivial filter. -/
private theorem disk_hurwitz {l : Filter ℕ} [l.NeBot] {v : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hv : ∀ᶠ n in l, HolomorphicOn unitDisk (v n) ∧ ∀ z ∈ unitDisk, v n z ≠ 0)
    (hg : HolomorphicOn unitDisk g) (hconv : TendstoLocallyUniformlyOn v g l unitDisk) :
    (∀ z ∈ unitDisk, g z ≠ 0) ∨ EqOn g (fun _ => 0) unitDisk := by
  classical
  by_cases hz : EqOn g (fun _ => 0) unitDisk
  · exact Or.inr hz
  left
  intro a ha hga
  have hnear : HolomorphicNear g a := ⟨unitDisk, ha, hg⟩
  have han : AnalyticOnNhd ℂ g unitDisk := fun z hz =>
    (holomorphicNear_iff_analyticAt g z).mp ⟨unitDisk, hz, hg⟩
  have hnotgerm : ¬ ZeroGerm g a := fun h => hz
    (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_ball ha h)
  obtain ⟨m, hm, _⟩ := ((local_zero_factorization g a hnear).resolve_left
    (fun h => hnotgerm h.1)).2
  have hiso := eventually_nhdsWithin_iff.mp (finiteOrder_isolated g a m hm)
  have hnhds : {z | z ∈ unitDisk ∧ (z ≠ a → g z ≠ 0)} ∈ 𝓝 a :=
    Filter.inter_mem (hg.1.mem_nhds ha) hiso
  obtain ⟨ρ, hρ, hc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnhds
  have hsub : closedBall a ρ ⊆ unitDisk := fun z hz => (hc hz).1
  have hS := sphere_subset_closedBall.trans hsub
  have hboundary (z : ℂ) (hz : z ∈ sphere a ρ) : g z ≠ 0 := by
    apply (hc (sphere_subset_closedBall hz)).2
    intro he
    subst z
    exact hρ.ne' (by simpa only [mem_sphere, dist_self] using hz.symm)
  have hgc : ContinuousOn g unitDisk := fun z hz => (hg.2 z hz).continuousAt.continuousWithinAt
  obtain ⟨ε, hε, hmin⟩ := (isCompact_sphere a ρ).exists_forall_le' (hgc.mono hS).norm
    (fun z hz => norm_pos_iff.mpr (hboundary z hz))
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hg.1).mp hconv _ hS
    (isCompact_sphere a ρ)
  obtain ⟨n, hn, hdist⟩ := (hv.and (Metric.tendstoUniformlyOn_iff.mp hu ε hε)).exists
  have hstrict (z : ℂ) (hz : z ∈ sphere a ρ) : ‖v n z - g z‖ < ‖g z‖ := by
    have hd := hdist z hz
    rw [dist_comm, dist_eq_norm] at hd
    exact hd.trans_le (hmin z hz)
  obtain ⟨horders, s, t, hs, ht, heq⟩ := Rouche.circle unitDisk a ρ g (v n) hρ hg hn.1 hsub hstrict
  have htempty : t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz =>
    hn.2 z (hsub (ball_subset_closedBall ((ht z).mp hz).1)) ((ht z).mp hz).2
  rw [htempty, Finset.sum_empty] at heq
  have hma : a ∈ s := (hs a).mpr ⟨mem_ball_self hρ, hga⟩
  have horder := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp heq a hma
  exact (Nat.ne_of_gt ((finiteOrder_zero_iff g a _ (horders a (mem_ball_self hρ)).1).mp hga)) horder

private theorem source_deriv_ne_zero {c : ℂ} {r : ℕ → ℝ} {Γ : Set ℂ} {m : ℕ}
    {H : SourceDiskData} {n : ℕ} (i : ℕ) (hc : c ≠ 0) (hr : r n ≠ 0)
    (hh : IsLagRiemannPair c Γ (H.x n) (H.q n) m (H.q n)
      (H.chart n (H.q n)) (H.invChart n (H.q n))) {z : ℂ} (hz : z ∈ unitDisk) :
    deriv (sourceImage c r H n i) z ≠ 0 := by
  let φ := H.chart n (H.q n)
  have hφ : deriv φ z ≠ 0 :=
    UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero unitDisk φ
      ⟨⟨0, disk_zero⟩, isOpen_ball, isPreconnected_ball⟩ hh.1.1
      (fun x hx y hy he => by
        have hi := congrArg (H.invChart n (H.q n)) he
        exact (hh.1.2.2.2.2.1 hx).symm.trans (hi.trans (hh.1.2.2.2.2.1 hy))) z hz
  let F := (f c)^[H.q n - i]
  have hF := iterate_conformal hc (H.q n - i)
  have hd : HasDerivAt (sourceImage c r H n i)
      ((deriv F (φ z) * deriv φ z) / (r n : ℂ)) z :=
    (((hF.1.2 (φ z) (mem_univ _)).hasDerivAt).comp z (hh.1.1.2 z hz).hasDerivAt).div_const _
  rw [hd.deriv]
  exact div_ne_zero (mul_ne_zero (hF.2 _ (mem_univ _)) hφ) (Complex.ofReal_ne_zero.mpr hr)

open OmittedValueNormality (reciprocal_finite reciprocal_zero) in
private theorem source_variable_limit (scale : singular_orbit_scale_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {m : ℕ}
    {H : SourceDiskData} (h : IsSourceDiskHistory c μ Γ U r m H)
    (i : ℕ → ℕ) (hi : ∀ᶠ n in freeFilter U, i n < H.q n) :
    ∃ G : ℂ → Specs.YeChenExp.Base.Sphere, IsSourceImageLimit c U r H i G ∧
      (EqOn G (fun _ => sphereInfty) unitDisk ∨
        (∃ a : ℂ, a ≠ 0 ∧ EqOn G (fun _ => sphereFinite a) unitDisk) ∨
        ∃ g : ℂ → ℂ, EqOn G (sphereFinite ∘ g) unitDisk ∧
          HolomorphicOn unitDisk g ∧ ∀ z ∈ unitDisk, g z ≠ 0 ∧ deriv g z ≠ 0) := by
  have : (freeFilter U).NeBot := U.1.neBot
  let v := fun n => sourceImage c r H n (i n)
  let w := fun n z => (v n z)⁻¹
  have hne : ∀ᶠ n in freeFilter U, ∀ z : ℂ, v n z ≠ 0 :=
    hi.mono fun n hn z => source_ne_zero h.2.1.1 (h.2.2.1.1 n).ne' hn z
  have hv : ∀ᶠ n in freeFilter U, HolomorphicOn unitDisk (v n) ∧
      ∀ z ∈ unitDisk, deriv (v n) z ≠ 0 := by
    filter_upwards [h.2.2.2.1] with n hn
    exact ⟨source_holomorphic _ (hn.2.2 _ le_rfl), fun z hz =>
      source_deriv_ne_zero _ h.2.1.1 (h.2.2.1.1 n).ne' (hn.2.2 _ le_rfl) hz⟩
  have hw : ∀ᶠ n in freeFilter U, HolomorphicOn unitDisk (w n) ∧
      ∀ z ∈ unitDisk, deriv (w n) z ≠ 0 := by
    filter_upwards [hv, hne] with n hn hnn
    have hd (z : ℂ) (hz : z ∈ unitDisk) :
        HasDerivAt (w n) (-deriv (v n) z / (v n z)^2) z :=
      (hn.1.2 z hz).hasDerivAt.inv (hnn z)
    exact ⟨⟨isOpen_ball, fun z hz => (hd z hz).differentiableAt⟩, fun z hz => by
      rw [(hd z hz).deriv]
      exact div_ne_zero (neg_ne_zero.mpr (hn.2 z hz)) (pow_ne_zero _ (hnn z))⟩
  obtain ⟨P, hP, hPh⟩ := disk_holomorphic_limit (hw.mono fun _ hn => hn.1) (by
    intro R _ hR
    obtain ⟨a, ha, hlow⟩ := source_lower_bound scale h _ (isCompact_closedBall _ _)
      (closedDisk_sub_unit hR)
    obtain ⟨C, hC, hlog⟩ := source_logDeriv_bound scale h hR
    refine ⟨max (1 / a) (C / a), (one_div_pos.mpr ha).trans_le (le_max_left _ _), ?_⟩
    filter_upwards [hv, hi, hlow, hlog, hne] with n hn hni hna hnC hnn z hz
    have hval : ‖v n z‖⁻¹ ≤ 1 / a := by
      rw [one_div]
      exact (inv_le_inv₀ (norm_pos_iff.mpr (hnn z)) ha).2 (hna _ hni z hz)
    have hd : HasDerivAt (w n) (-deriv (v n) z / (v n z)^2) z :=
      (hn.1.2 z (closedDisk_sub_unit hR hz)).hasDerivAt.inv (hnn z)
    refine ⟨(show ‖w n z‖ ≤ 1/a by simpa only [w, norm_inv] using hval).trans (le_max_left _ _),
      le_trans ?_ (le_max_right _ _)⟩
    rw [hd.deriv, norm_div, norm_neg, norm_pow, pow_two, ← div_div, div_eq_mul_inv, ← norm_div]
    exact (mul_le_mul (hnC _ hni z hz) hval (by positivity) hC.le).trans_eq (div_eq_mul_one_div C a).symm)
  let G := Chordal.reciprocal ∘ sphereFinite ∘ P
  have hlim : IsSourceImageLimit c U r H i G := by
    refine ⟨hi.mono fun _ hn => hn.le, fun K hK hKD ε hε => ?_⟩
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hP K hKD hK
    filter_upwards [hne, Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn hd z hz
    have he := Chordal.reciprocal_chordal (sphereFinite (P z)) (sphereFinite (w n z))
    rw [reciprocal_finite _ (inv_ne_zero (hn z)), inv_inv] at he
    exact he.trans_lt ((chordal_finite_le_dist _ _).trans_lt (hd z hz))
  refine ⟨G, hlim, ?_⟩
  have hwfree : ∀ᶠ n in freeFilter U,
      HolomorphicOn unitDisk (w n) ∧ ∀ z ∈ unitDisk, w n z ≠ 0 := by
    filter_upwards [hw, hne] with n hn hnn
    exact ⟨hn.1, fun z _ => inv_ne_zero (hnn z)⟩
  rcases disk_hurwitz hwfree hPh hP with hPne | hPzero
  · right
    have hPdiff : DifferentiableOn ℂ P unitDisk := fun z hz => (hPh.2 z hz).differentiableWithinAt
    have hder := hP.deriv (hw.mono fun n hn z hz => (hn.1.2 z hz).differentiableWithinAt)
      (isOpen_ball : IsOpen unitDisk)
    have hG (z : ℂ) (hz : z ∈ unitDisk) : G z = sphereFinite ((P z)⁻¹) :=
      reciprocal_finite _ (hPne z hz)
    rcases disk_hurwitz (hw.mono fun n hn => ⟨disk_holomorphic_deriv hn.1, hn.2⟩)
        (disk_holomorphic_deriv hPh) hder with hderne | hderzero
    · right
      refine ⟨fun z => (P z)⁻¹, hG, ⟨isOpen_ball, fun z hz => (hPh.2 z hz).inv (hPne z hz)⟩, ?_⟩
      intro z hz
      refine ⟨inv_ne_zero (hPne z hz), ?_⟩
      change deriv P⁻¹ z ≠ 0
      rw [((hPh.2 z hz).hasDerivAt.inv (hPne z hz)).deriv]
      exact div_ne_zero (neg_ne_zero.mpr (hderne z hz)) (pow_ne_zero _ (hPne z hz))
    · left
      have hconst : EqOn P (fun _ => P 0) unitDisk := by
        apply IsOpen.eqOn_of_deriv_eq isOpen_ball isPreconnected_ball hPdiff (differentiableOn_const (P 0))
          _ disk_zero rfl
        intro z hz
        rw [deriv_const]
        exact hderzero hz
      exact ⟨(P 0)⁻¹, inv_ne_zero (hPne 0 disk_zero), fun z hz =>
        (hG z hz).trans (congrArg (fun w : ℂ => sphereFinite w⁻¹) (hconst hz))⟩
  · exact Or.inl fun z hz => (congrArg (Chordal.reciprocal ∘ sphereFinite) (hPzero hz)).trans reciprocal_zero

theorem source_image_limits_conditional (scale : singular_orbit_scale_type) :
    source_image_limits_type := by
  intro c μ Γ U r m H h
  exact ⟨source_terminal_limit scale h, source_variable_limit scale h, source_lower_bound scale h⟩

end YeChenExp

theorem _root_.«YeChenExp».«source_image_limits» : _root_.«Specs».«YeChenExp».«MImageLimits».«source_image_limits_type» :=
  @_root_.«YeChenExp».«source_image_limits_conditional» (@_root_.«YeChenExp».«singular_orbit_scale»)
