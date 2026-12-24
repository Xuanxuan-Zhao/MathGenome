import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MLateDerivatives
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImages
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRepresentatives
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MarkedLog
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.Montel

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRadialDecay
noncomputable section

open Filter Set Function
open scoped Topology ENNReal BigOperators

namespace YeChenExp

open Specs.YeChenExp.MCap (HasForbiddenCap)
open Specs.YeChenExp.MWidthTail (terminalWidth)
open Specs.YeChenExp.MRadialDecay (source_cap_radial_decay_type)

open private puzzlePiece_isOpen from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
open private ball_simplyConnected from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
open private lagPiece_mapsTo_iterate from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep
open private iterateChart_deriv_zero lagComponent lagPoint_mem from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth

private theorem cutoff_before_source {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {q : ℕ → ℕ} (hc : Recurs c) (hr : IsScale U r) (hq : q ∉ effectiveTimes c U r)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in freeFilter U, cutoffTime c r δ n < q n := by
  have hn : ¬ ∀ᶠ n in freeFilter U, cutoffTime c r δ n ≥ q n :=
    fun h => hq ((mem_effectiveTimes_iff_eventually_le_cutoffTime c U r q hc hr).2
      ⟨δ, hδ, h⟩)
  exact (U.1.eventually_not.2 hn).mono fun n h => lt_of_not_ge h

private theorem source_cap_cutoff_before_source_conditional (hradial : source_cap_radial_decay_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {G₀ : ℂ → ℂ} (hcap : HasForbiddenCap c μ Γ U r m H G₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in freeFilter U, cutoffTime c r δ n < H.q n := by
  obtain ⟨ξ, hξ, s, hs, hs', _, hu, hdis⟩ := hcap.2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hq⟩ :=
    hradial c μ Γ U r m H G₀ hcap ξ hξ s hs hs' hu hdis
  exact cutoff_before_source hcap.1.1.2 hcap.1.2.2.1 hq hδ

private theorem sourceHyperbolicDeriv_zero_eq_width_ratio
    {c : ℂ} {Γ : Set ℂ} {m n i : ℕ} {H : SourceDiskData}
    (hb : PuzzleBoundary c Γ) (ha : PuzzleAdmissible c Γ (H.x n) (H.q n) m)
    (hi : 1 ≤ i) (hiq : i ≤ H.q n)
    (hp : ∀ j ≤ H.q n, IsLagRiemannPair c Γ (H.x n) (H.q n) m j
        (H.chart n j) (H.invChart n j))
    (hqWidth : 0 < relativeWidth c Γ (H.x n) (H.q n) m (H.q n)) :
    sourceHyperbolicDeriv c H n i 0 =
      relativeWidth c Γ (H.x n) (H.q n) m (H.q n) /
        relativeWidth c Γ (H.x n) (H.q n) m i := by
  let q := H.q n
  let F := (f c)^[q - i] ∘ H.chart n q
  let ψ := sourceTransition c H n i
  have hzero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  obtain ⟨hhol, hm, hψ₀⟩ := sourceTransition_on_disk c Γ m H n i hiq ha
    (hp q le_rfl) (hp i hiq)
  have hcomp : F =ᶠ[𝓝 (0 : ℂ)] H.chart n i ∘ ψ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hzero] with z hz
    have htarget := (lagPiece_mapsTo_iterate ha hiq (le_refl q)) ((hp q le_rfl).1.2.2.1 hz)
    exact ((hp i hiq).1.2.2.2.2.2 htarget).symm
  change ψ 0 = 0 at hψ₀
  have hder := hcomp.deriv_eq.trans (deriv_comp 0 (hψ₀.symm ▸ (hp i hiq).1.1.2 0 hzero)
    (hhol.2 0 hzero))
  rw [hψ₀] at hder
  have hF := iterateChart_deriv_zero hb ha (le_refl q) (hp q le_rfl) hiq
  change ‖deriv F 0‖ = _ at hF
  obtain ⟨hR, hcomponent⟩ := lagComponent hb ha hiq (lagPoint_mem ha hiq)
  have hr := conformalRadius_eq_norm_deriv hR (hcomponent.symm ▸ (hp i hiq).1) (hp i hiq).2
  change lagRadius c Γ (H.x n) q m i = _ at hr
  have hrpos : 0 < lagRadius c Γ (H.x n) q m i := conformalRadius_pos hR
  rw [hder, norm_mul, ← hr] at hF
  have hnorm : ‖deriv ψ 0‖ = ∏ j ∈ Finset.Ico i q, B (lagHeight c Γ (H.x n) q m j).toReal :=
    mul_left_cancel₀ hrpos.ne' hF
  have hfactor : relativeWidth c Γ (H.x n) q m q =
      relativeWidth c Γ (H.x n) q m i *
        ∏ j ∈ Finset.Ico i q, B (lagHeight c Γ (H.x n) q m j).toReal := by
    change _ * (∏ j ∈ Finset.Ico 1 q, _) = (_ * (∏ j ∈ Finset.Ico 1 i, _)) * _
    rw [mul_assoc, Finset.prod_Ico_consecutive _ hi hiq]
  have hwi : relativeWidth c Γ (H.x n) q m i ≠ 0 := by
    intro heq
    rw [heq, zero_mul] at hfactor
    exact hqWidth.ne' hfactor
  change (1 - ‖(0 : ℂ)‖ ^ 2) * ‖deriv ψ 0‖ / (1 - ‖ψ 0‖ ^ 2) = _
  rw [hψ₀, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, one_mul, div_one,
    hnorm, hfactor, mul_div_cancel_left₀ _ hwi]


private theorem tendsto_hyperbolic_derivative_of_center {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {L : ι → ℂ → ℝ}
    (hψ : ∀ᶠ j in l, ∃ ψ : ℂ → ℂ, D12Complex.HolomorphicOn unitDisk ψ ∧
      MapsTo ψ unitDisk unitDisk ∧ ψ 0 = 0 ∧
      ∀ z ∈ unitDisk, L j z = (1 - ‖z‖ ^ 2) * ‖deriv ψ z‖ / (1 - ‖ψ z‖ ^ 2))
    (hcenter : Tendsto (fun j => L j 0) l (𝓝 1)) :
    TendstoLocallyUniformlyOn L (fun _ => (1 : ℝ)) l unitDisk := by
  classical
  have hopen : IsOpen (unitDisk : Set ℂ) := Metric.isOpen_ball
  have hzero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hopen]
  intro K hKD hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hfail
  have hbad : ∃ᶠ j in l, ∃ z ∈ K, ε ≤ dist 1 (L j z) := by
    simpa only [Filter.Frequently, not_exists, not_and, not_le] using hfail
  obtain ⟨a, ha, hdata⟩ := exists_seq_forall_of_frequently (hbad.and_eventually hψ)
  choose z hz hbad using fun j => (hdata j).1
  choose ψ hhol hmaps hψ₀ hformula using fun j => (hdata j).2
  have hnormal : D12Complex.Ch11.Montel.FiniteNormal unitDisk (Set.range ψ) := by
    apply (D12Complex.Ch11.Montel.locallyBounded_iff_finiteNormal _ _ hopen ?_).1
    · intro K' _ hK'D
      refine ⟨1, zero_le_one, ?_⟩
      rintro _ ⟨j, rfl⟩ w hw
      exact (mem_ball_zero_iff.mp (hmaps j (hK'D hw))).le
    · rintro _ ⟨j, rfl⟩
      exact hhol j
  obtain ⟨u, g, hu, hg, hconv⟩ := hnormal ψ (fun j => Set.mem_range_self j)
  have hder := hconv.deriv (Eventually.of_forall fun j w hw =>
    ((hhol (u j)).2 w hw).differentiableWithinAt) hopen
  have hg₀ : g 0 = 0 := tendsto_nhds_unique (hconv.tendsto_at hzero)
    (by simp only [hψ₀]; exact tendsto_const_nhds)
  have hgm : MapsTo g unitDisk unitDisk := by
    intro w hw
    have heach (j : ℕ) := D12Complex.Schwarz.norm_le_norm
      (ψ j) (hhol j) (hmaps j) (hψ₀ j) w hw
    have hnorm : g w ∈ {x : ℂ | ‖x‖ ≤ ‖w‖} := (isClosed_le continuous_norm continuous_const).mem_of_tendsto
      (hconv.tendsto_at hw) (Eventually.of_forall fun j => heach (u j))
    exact mem_ball_zero_iff.mpr ((show ‖g w‖ ≤ ‖w‖ from hnorm).trans_lt
      (mem_ball_zero_iff.mp hw))
  have hc : ‖deriv g 0‖ = 1 := by
    refine tendsto_nhds_unique ((hder.tendsto_at hzero).norm) ?_
    have ht := hcenter.comp (ha.comp hu.tendsto_atTop)
    have heq (j : ℕ) : L (a (u j)) 0 = ‖deriv (ψ (u j)) 0‖ := by
      simp [hformula (u j) 0 hzero, hψ₀]
    simpa only [Function.comp_def, heq] using ht
  obtain ⟨b, hb, hrot⟩ :=
    D12Complex.Schwarz.rotation_of_norm_deriv_eq_one g hg hgm hg₀ hc
  obtain ⟨w, hw, v, hv, hwlim⟩ := hK.tendsto_subseq (fun j => hz (u j))
  have hwlim' : Tendsto (fun j => z (u (v j))) atTop (𝓝[unitDisk] w) :=
    tendsto_nhdsWithin_iff.mpr ⟨hwlim, Eventually.of_forall fun j => hKD (hz (u (v j)))⟩
  have hdEq : Set.EqOn (deriv g) (fun _ => b) unitDisk := by
    intro x hx
    have hlocal : g =ᶠ[𝓝 x] (fun y => b * y) := by
      filter_upwards [hopen.mem_nhds hx] with y hy using hrot y hy
    exact hlocal.deriv_eq.trans (by simp)
  -- Evaluate the two locally uniform limits at the moving points in the compact set.
  have hconv' : TendstoLocallyUniformlyOn (fun j => ψ (u (v j))) g atTop unitDisk :=
    fun e he x hx => let ⟨S, hS, h⟩ := hconv e he x hx
      ⟨S, hS, hv.tendsto_atTop.eventually h⟩
  have hder' : TendstoLocallyUniformlyOn (fun j => deriv (ψ (u (v j)))) (deriv g) atTop unitDisk :=
    hconv'.deriv (Eventually.of_forall fun j w hw =>
      ((hhol (u (v j))).2 w hw).differentiableWithinAt) hopen
  have hval : Tendsto (fun j => ψ (u (v j)) (z (u (v j)))) atTop (𝓝 (g w)) :=
    hconv'.tendsto_comp (hg.2 w (hKD hw)).continuousAt.continuousWithinAt
      (hKD hw) hwlim'
  have hcont : ContinuousWithinAt (deriv g) unitDisk w :=
    continuousWithinAt_const.congr hdEq (hdEq (hKD hw))
  have hdl : Tendsto (fun j => deriv (ψ (u (v j))) (z (u (v j)))) atTop (𝓝 (deriv g w)) :=
    hder'.tendsto_comp hcont (hKD hw) hwlim'
  have hgap : 1 - ‖g w‖ ^ 2 ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp (hgm (hKD hw)))
      (by decide : (2 : ℕ) ≠ 0))).ne'
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hratio := (((hconst.sub (hwlim.norm.pow 2)).mul hdl.norm).div
    (hconst.sub (hval.norm.pow 2)) hgap)
  have hone : (1 - ‖w‖ ^ 2) * ‖deriv g w‖ / (1 - ‖g w‖ ^ 2) = 1 := by
    rw [hdEq (hKD hw), hb, hrot w (hKD hw), norm_mul, hb, one_mul, mul_one]
    exact div_self (by simpa [hrot w (hKD hw), norm_mul, hb] using hgap)
  rw [hone] at hratio
  have hL : Tendsto (fun j => L (a (u (v j))) (z (u (v j)))) atTop (𝓝 1) := by
    convert hratio using 1
    funext j
    exact hformula _ _ (hKD (hz _))
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hL ε hε).exists
  exact (not_lt_of_ge (hbad (u (v j)))) (by rwa [dist_comm])

private theorem cutoffTime_antitone_threshold {c : ℂ} {r : ℕ → ℝ} {n : ℕ}
    (hc : Recurs c) (hr : 0 < r n) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    cutoffTime c r b n ≤ cutoffTime c r a n := by
  have hb := ha.trans_le hab
  apply (le_cutoffTime_iff c r a n _ hc hr ha).2
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hab hr.le)).trans
    ((cutoffTime_isGreatest c r b n hc hr hb).1)

/-- Choose the latest lag whose center derivative has a fixed deficit.
The orbit minimum is antitone, so this single choice retains the small
rescaled minimum from any earlier witness. -/
private theorem tendsto_cutoff_center_of_small_minima
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {G₀ : ℂ → ℂ}
    (hH : IsSourceDiskHistory c μ Γ U r m H)
    (hcap : SourceCapHypotheses c Γ U r m H G₀)
    (hvalid : ∀ δ : ℚ, 0 < δ → ∀ᶠ n in freeFilter U,
      1 ≤ cutoffTime c r (δ : ℝ) n ∧ cutoffTime c r (δ : ℝ) n ≤ H.q n)
    (hsmallCutoff : ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℚ, 0 < δ ∧
      ∀ᶠ n in freeFilter U, b c (cutoffTime c r (δ : ℝ) n) / ENNReal.ofReal (r n) < η) :
    Tendsto (fun δ : ℚ => sourceHyperbolicDerivLimit c U H (cutoffTime c r (δ : ℝ)) 0)
      (𝓝[>] (0 : ℚ)) (𝓝 1) := by
  classical
  let l := freeFilter U
  let N (δ : ℚ) := cutoffTime c r (δ : ℝ)
  let L (δ : ℚ) := sourceHyperbolicDerivLimit c U H (N δ) 0
  let lambdaCenter n i := sourceHyperbolicDeriv c H n i 0
  let : NeBot l := U.1.neBot
  have hzero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hn
  have hbad : ∃ᶠ δ : ℚ in 𝓝[>] 0, ε ≤ dist (L δ) 1 := by
    simpa only [Filter.Frequently, not_le] using hn
  let delays (n : ℕ) := (Finset.Icc 1 (H.q n)).filter fun i => ε / 2 ≤ dist (lambdaCenter n i) 1
  let t (n : ℕ) := (delays n).sup id
  have hwitness (η : ℝ≥0∞) (hη : 0 < η) :
      ∀ᶠ n in l, ∃ i ∈ delays n, b c i / ENNReal.ofReal (r n) < η := by
    obtain ⟨δ₀, hδ₀, hsmall⟩ := hsmallCutoff η hη
    have hnear : ∀ᶠ δ : ℚ in 𝓝[>] 0, 0 < δ ∧ δ < δ₀ :=
      (show ∀ᶠ δ : ℚ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ₀))
    obtain ⟨δ, hδbad, hδ, hδle⟩ := (hbad.and_eventually hnear).exists
    have hδ' : 0 < (δ : ℝ) := by exact_mod_cast hδ
    have hδle' : (δ : ℝ) ≤ (δ₀ : ℝ) := by exact_mod_cast hδle.le
    have htend := tendsto_sourceHyperbolicDeriv c μ Γ U r m H hH (N δ) (hvalid δ hδ) 0 hzero
    have hdeficit := (htend.dist tendsto_const_nhds).eventually_const_lt
      (show ε / 2 < dist (L δ) 1 from (half_lt_self hε).trans_le hδbad)
    filter_upwards [hvalid δ hδ, hdeficit, hsmall] with n hv hd hb
    refine ⟨N δ n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hv, hd.le⟩, ?_⟩
    have hN := cutoffTime_antitone_threshold hH.1.2 (hH.2.2.1.1 n) hδ' hδle'
    exact lt_of_le_of_lt (by gcongr; exact b_antitone c hN) hb
  have htmem : ∀ᶠ n in l, t n ∈ delays n := by
    filter_upwards [hwitness 1 zero_lt_one] with n hn
    obtain ⟨i, hi, -⟩ := hn
    simpa using Finset.sup_mem_of_nonempty (f := id) ⟨i, hi⟩
  have htvalid : ∀ᶠ n in l, 1 ≤ t n ∧ t n ≤ H.q n :=
    htmem.mono fun n hn => Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
  have hsmall : Tendsto (fun n => b c (t n) / ENNReal.ofReal (r n)) l (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro η hη
    filter_upwards [hwitness η hη] with n hn
    obtain ⟨i, hi, hsmall⟩ := hn
    have hle : i ≤ t n := Finset.le_sup (f := id) hi
    rw [div_eq_mul_inv] at hsmall ⊢
    refine le_trans ?_ hsmall.le
    gcongr
    exact b_antitone c hle
  have hw := hcap.1 t htvalid hsmall
  have hwidth := hH.2.2.2.2.2.2
  obtain ⟨A, hA, hpositive⟩ := hwidth.2
  have heq : (fun n => terminalWidth true c Γ (H.x n) (H.q n) m (H.q n) /
      terminalWidth true c Γ (H.x n) (H.q n) m (t n)) =ᶠ[l]
        (fun n => lambdaCenter n (t n)) := by
    filter_upwards [hH.2.2.2.1, htvalid, hpositive] with n hn ht hp
    exact (sourceHyperbolicDeriv_zero_eq_width_ratio hH.2.1 hn.2.1 ht.1 ht.2 hn.2.2
      (pos_of_mul_pos_right (zero_lt_one.trans_le hp) hA.le)).symm
  have hlimit := hw.congr' heq
  obtain ⟨n, hnbad, hnclose⟩ := (htmem.and (Metric.tendsto_nhds.mp hlimit _ (half_pos hε))).exists
  exact (not_lt_of_ge (Finset.mem_filter.mp hnbad).2) hnclose


private theorem tendsto_cutoff_derivatives_of_small_minima
    (hradial : source_cap_radial_decay_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {G₀ : ℂ → ℂ}
    (hcap : HasForbiddenCap c μ Γ U r m H G₀)
    (hsmallCutoff : ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℚ, 0 < δ ∧
      ∀ᶠ n in freeFilter U, b c (cutoffTime c r (δ : ℝ) n) / ENNReal.ofReal (r n) < η) :
    TendstoLocallyUniformlyOn
      (fun δ : ℚ => sourceHyperbolicDerivLimit c U H (cutoffTime c r (δ : ℝ)))
      (fun _ => (1 : ℝ)) (𝓝[>] (0 : ℚ)) unitDisk := by
  have hrec := hcap.1.1.2
  have hscale := hcap.1.2.2.1
  have hvalid (δ : ℚ) (hδ : 0 < δ) : ∀ᶠ n in freeFilter U,
      1 ≤ cutoffTime c r (δ : ℝ) n ∧ cutoffTime c r (δ : ℝ) n ≤ H.q n := by
    have hδ' : 0 < (δ : ℝ) := by exact_mod_cast hδ
    have hfirst := (tendsto_cutoffTime_atTop c U r (δ : ℝ) hcap.1.2.1.1 hrec hscale
      hδ').eventually_ge_atTop 1
    filter_upwards [hfirst, source_cap_cutoff_before_source_conditional hradial hcap hδ']
      with n hn hlt using ⟨hn, hlt.le⟩
  apply tendsto_hyperbolic_derivative_of_center ?_
    (tendsto_cutoff_center_of_small_minima hcap.1 hcap.2.1 hvalid hsmallCutoff)
  obtain ⟨ξ, hξ, s, hs, hs', _, hu, hdis⟩ := hcap.2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hr, _⟩ :=
    hradial c μ Γ U r m H G₀ hcap ξ hξ s hs hs' hu hdis
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℚ)) (s := Ioi 0)] with δ hδ
  have hδ' : 0 < (δ : ℝ) := by exact_mod_cast (show 0 < δ from hδ)
  have heff : cutoffTime c r (δ : ℝ) ∈ effectiveTimes c U r :=
    (mem_effectiveTimes_iff_eventually_le_cutoffTime c U r _ hrec hscale).2
      ⟨δ, hδ', Eventually.of_forall fun _ => le_rfl⟩
  obtain ⟨ψ, hp, hm, hzero, _, _, hf, _, _⟩ := hr _ heff (hvalid δ hδ)
  exact ⟨ψ, hp, hm, hzero, hf⟩


private theorem tendsto_minimum_of_ineffective {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {t : ℕ → ℕ} (hr : IsScale U r) (ht : t ∉ effectiveTimes c U r) :
    Tendsto (fun n => b c (t n) / ENNReal.ofReal (r n)) (freeFilter U) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  obtain ⟨e, he, heη⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hη
  have he' : 0 < (e : ℝ) := by exact_mod_cast he
  have hn : ¬ ∀ᶠ n in freeFilter U, ENNReal.ofReal ((e : ℝ) * r n) ≤ b c (t n) :=
    fun h => ht ⟨e, he', h⟩
  filter_upwards [U.1.eventually_not.2 hn] with n hn
  have hrₙ := hr.1 n
  refine (lt_trans ?_ heη).le
  have heq : ENNReal.ofReal ((e : ℝ) * r n) = (e : ℝ≥0∞) * ENNReal.ofReal (r n) := by
    rw [ENNReal.ofReal_mul he'.le, ENNReal.ofReal_coe_nnreal]
  rw [heq] at hn
  exact (ENNReal.div_lt_iff (by simp [hrₙ]) (by simp)).2
    (by simpa [mul_comm] using lt_of_not_ge hn)

private theorem cutoff_small_or_ineffective_successor {c : ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} (hc : Recurs c) (hr : IsScale U r) :
    (∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℚ, 0 < δ ∧ ∀ᶠ n in freeFilter U,
      b c (cutoffTime c r (δ : ℝ) n) / ENNReal.ofReal (r n) < η) ∨
    (∃ δ : ℚ, 0 < δ ∧ (fun n => cutoffTime c r (δ : ℝ) n + 1) ∉ effectiveTimes c U r) := by
  by_contra! h
  obtain ⟨η, hη, hn⟩ := h.1
  obtain ⟨e, he, heη⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hη
  have he' : 0 < (e : ℝ) := by exact_mod_cast he
  obtain ⟨δ, hδ₀, hδe⟩ := exists_rat_btwn he'
  have hδ : 0 < δ := by exact_mod_cast hδ₀
  obtain ⟨a, ha, hstep⟩ := h.2 δ hδ
  obtain ⟨s, hs, hsmin⟩ := exists_rat_btwn (lt_min ha hδ₀)
  have hs' : 0 < s := by exact_mod_cast hs
  have hsδ := (lt_min_iff.mp hsmin).2
  have hsa := (lt_min_iff.mp hsmin).1
  have hle : ∀ᶠ n in freeFilter U,
      cutoffTime c r (δ : ℝ) n + 1 ≤ cutoffTime c r (s : ℝ) n := by
    filter_upwards [hstep] with n hn
    exact (le_cutoffTime_iff c r (s : ℝ) n _ hc (hr.1 n) hs).2
      ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsa.le (hr.1 n).le)).trans hn)
  apply hn s hs'
  filter_upwards [hle] with n hn
  have hlt : b c (cutoffTime c r (δ : ℝ) n + 1) < ENNReal.ofReal ((δ : ℝ) * r n) :=
    lt_of_not_ge fun h => (Nat.not_succ_le_self _) ((le_cutoffTime_iff c r (δ : ℝ) n _ hc (hr.1 n) hδ₀).2 h)
  apply not_le_of_gt (lt_trans ?_ heη)
  apply (ENNReal.div_lt_iff (by simp [hr.1 n]) (by simp)).2
  have heq : (e : ℝ≥0∞) * ENNReal.ofReal (r n) = ENNReal.ofReal ((e : ℝ) * r n) := by
    rw [ENNReal.ofReal_mul he'.le, ENNReal.ofReal_coe_nnreal]
  rw [heq]
  exact ((b_antitone c hn).trans_lt hlt).trans_le
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hδe.le (hr.1 n).le))

/-- An inverse through lag `i` only requires avoiding the singular orbit
strictly before that lag. Schwarz–Pick then bounds the transition at the
marked source point by the derivative of the terminal image. -/
private theorem sourceHyperbolicDeriv_le_of_inverse_disk
    {c : ℂ} {Γ : Set ℂ} {r : ℕ → ℝ} {m n i : ℕ} {H : SourceDiskData}
    {z : ℂ} {s : ℝ} (hz : z ∈ unitDisk) (hs : 0 < s) (hr : 0 < r n)
    (hc : c ≠ 0) (hi : i ≤ H.q n)
    (ha : PuzzleAdmissible c Γ (H.x n) (H.q n) m)
    (hp : ∀ j ≤ H.q n, IsLagRiemannPair c Γ (H.x n) (H.q n) m j
      (H.chart n j) (H.invChart n j))
    (hsub : Metric.ball ((r n : ℂ) * sourceImage c r H n 0 z) (r n * s) ⊆
      lagPiece c Γ (H.x n) (H.q n) m 0)
    (havoid : ∀ j < i, a c j ∉ Metric.ball ((r n : ℂ) * sourceImage c r H n 0 z) (r n * s)) :
    sourceHyperbolicDeriv c H n i z ≤
      (1 - ‖z‖ ^ 2) * ‖deriv (sourceImage c r H n 0) z‖ / s := by
  let q := H.q n
  let F := (f c)^[q - i] ∘ H.chart n q
  let g := sourceImage c r H n 0
  let p := (r n : ℂ) * g z
  let D := Metric.ball p (r n * s)
  let V := lagPiece c Γ (H.x n) q m i
  have hrs : 0 < r n * s := mul_pos hr hs
  have hpr : p ∈ D := Metric.mem_ball_self hrs
  have hr' : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hg : DifferentiableAt ℂ g z := by
    exact ((((Complex.differentiable_exp.const_mul c).iterate q) _).comp z
      ((hp q le_rfl).1.1.2 z hz)).div_const _
  have hfactor (v : ℂ) : (f c)^[i] (F v) = (r n : ℂ) * g v := by
    change (f c)^[i] ((f c)^[q - i] (H.chart n q v)) = (r n : ℂ) *
      ((f c)^[q - 0] (H.chart n q v) / (r n : ℂ))
    rw [← iterate_add_apply, Nat.add_sub_of_le hi, Nat.sub_zero, mul_div_cancel₀ _ hr']
  obtain ⟨J, ⟨_, hJp, hJ, hRight⟩, _, _⟩ :=
    MarkedLog.exists_markedInverseBranch hc
      (show D12Complex.IsDomain D from
        ⟨⟨p, hpr⟩, Metric.isOpen_ball, (convex_ball p _).isPreconnected⟩)
      (ball_simplyConnected p hrs) havoid hpr (hfactor z)
  have hmark : F z ∈ V :=
    (lagPiece_mapsTo_iterate ha hi (le_refl q)) ((hp q le_rfl).1.2.2.1 hz)
  have hJV : MapsTo J D V := by
    apply mapsTo_iff_image_subset.mpr
    have hbase : F z ∈ J '' D := ⟨p, hpr, hJp⟩
    have hconn := (convex_ball p (r n * s)).isPreconnected.image J (fun v hv => (hJ.1.2 v hv).continuousAt.continuousWithinAt)
    have hsubset : J '' D ⊆ (puzzleBoundaryAt c Γ (m + i))ᶜ := by
      rintro _ ⟨w, hw, rfl⟩
      have ht := connectedComponentIn_subset _ _ (hsub hw)
      change (f c)^[m + 0] w ∉ Γ at ht
      change (f c)^[m + i] (J w) ∉ Γ
      rw [iterate_add_apply, show (f c)^[i] (J w) = w from hRight hw]
      simpa using ht
    rw [show V = connectedComponentIn (puzzleBoundaryAt c Γ (m + i))ᶜ (F z) from
      connectedComponentIn_eq hmark]
    exact hconn.subset_connectedComponentIn hbase hsubset
  let A (v : ℂ) := p + (↑(r n * s) : ℂ) * v
  let P := H.invChart n i ∘ J ∘ A
  have hA : MapsTo A unitDisk D := by
    intro v hv
    change dist (p + (↑(r n * s) : ℂ) * v) p < r n * s
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrs.le]
    exact mul_lt_of_lt_one_right hrs (mem_ball_zero_iff.mp hv)
  have hAd (v : ℂ) : HasDerivAt A (↑(r n * s) : ℂ) v := by
    simpa [A] using ((hasDerivAt_id v).const_mul (↑(r n * s) : ℂ)).const_add p
  have hP : D12Complex.HolomorphicOn unitDisk P := by
    refine ⟨Metric.isOpen_ball, fun v hv => ?_⟩
    exact ((hp i hi).1.2.1.2 _ (hJV (hA hv))).comp v
      ((hJ.1.2 _ (hA hv)).comp v (hAd v).differentiableAt)
  have hPm : MapsTo P unitDisk unitDisk := (hp i hi).1.2.2.2.1.comp (hJV.comp hA)
  have hP₀ : P 0 = sourceTransition c H n i z := by
    change H.invChart n i (J (p + (↑(r n * s) : ℂ) * 0)) = H.invChart n i (F z)
    rw [mul_zero, add_zero, hJp]
  let B (v : ℂ) := (g v - g z) / (s : ℂ)
  have hB₀ : B z = 0 := by simp [B]
  have hB : DifferentiableAt ℂ B z := (hg.sub_const _).div_const _
  have hnear : ∀ᶠ v in 𝓝 z, (r n : ℂ) * g v ∈ D :=
    ((hg.const_mul (r n : ℂ)).continuousAt.tendsto) (Metric.isOpen_ball.mem_nhds hpr)
  obtain ⟨R, hR, hsubR⟩ := Metric.mem_nhds_iff.mp
    (hnear.and (Metric.isOpen_ball.mem_nhds hz))
  have hJR : EqOn (J ∘ fun v => (r n : ℂ) * g v) F (Metric.ball z R) := by
    apply MarkedLog.iterate_lifts_eqOn hc i (convex_ball z R).isPreconnected (Metric.mem_ball_self hR)
    · have hcont : ContinuousOn J D := fun w hw => (hJ.1.2 w hw).continuousAt.continuousWithinAt
      apply hcont.comp (f := fun v => (r n : ℂ) * g v)
      · intro v hv
        have hv' := (hsubR hv).2
        have hg' : DifferentiableAt ℂ g v := by
            exact ((((Complex.differentiable_exp.const_mul c).iterate q) _).comp v
              ((hp q le_rfl).1.1.2 v hv')).div_const _
        exact (hg'.const_mul (r n : ℂ)).continuousAt.continuousWithinAt
      · exact fun v hv => (hsubR hv).1
    · intro v hv
      exact ((((Complex.differentiable_exp.const_mul c).iterate (q - i)) _).comp v
        ((hp q le_rfl).1.1.2 v (hsubR hv).2)).continuousAt.continuousWithinAt
    · intro v hv
      exact (hRight (hsubR hv).1).trans (hfactor v).symm
    · exact hJp
  have hEq : sourceTransition c H n i =ᶠ[𝓝 z] P ∘ B := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)] with v hv
    have hAB : A (B v) = (r n : ℂ) * g v := by
      dsimp only [A, B, p]
      push_cast
      rw [mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]
      ring
    change H.invChart n i (F v) = H.invChart n i (J (A (B v)))
    rw [hAB, show J ((r n : ℂ) * g v) = F v from hJR hv]
  have hzero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hd := hEq.deriv_eq.trans (deriv_comp z (hB₀.symm ▸ hP.2 0 hzero) hB)
  rw [hB₀] at hd
  have hBd : ‖deriv B z‖ = ‖deriv g z‖ / s := by
    have heq := ((hg.hasDerivAt.sub_const (g z)).div_const (s : ℂ)).deriv
    rw [show deriv B z = _ from heq, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hsp := D12Complex.SchwarzPick.derivative_le P hP hPm 0 hzero
  simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, div_one, hP₀] at hsp
  have hpos : 0 < 1 - ‖sourceTransition c H n i z‖ ^ 2 := by
    rw [← hP₀]
    exact sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp (hPm hzero)) (by decide))
  have hsp' := (div_le_iff₀ hpos).mp hsp
  rw [one_mul] at hsp'
  have hznon : 0 ≤ 1 - ‖z‖ ^ 2 :=
    sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le)
  change (1 - ‖z‖ ^ 2) * ‖deriv (sourceTransition c H n i) z‖ /
    (1 - ‖sourceTransition c H n i z‖ ^ 2) ≤ _
  rw [hd, norm_mul, hBd, div_le_iff₀ hpos]
  calc
    _ ≤ (1 - ‖z‖ ^ 2) * ((1 - ‖sourceTransition c H n i z‖ ^ 2) * (‖deriv g z‖ / s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsp' (div_nonneg (norm_nonneg _) hs.le)) hznon
    _ = _ := by ring

private theorem tendsto_sourceHyperbolicDeriv_one_of_center
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {G₀ : ℂ → ℂ} {t : ℕ → ℕ}
    (hH : IsSourceDiskHistory c μ Γ U r m H) (hcap : SourceCapHypotheses c Γ U r m H G₀)
    (ht : ∀ᶠ n in freeFilter U, 1 ≤ t n ∧ t n ≤ H.q n)
    (hsmall : Tendsto (fun n => b c (t n) / ENNReal.ofReal (r n)) (freeFilter U) (𝓝 0))
    {z : ℂ} (hz : z ∈ unitDisk) :
    Tendsto (fun n => sourceHyperbolicDeriv c H n (t n) z) (freeFilter U) (𝓝 1) := by
  let L n := sourceHyperbolicDeriv c H n (t n)
  obtain ⟨A, hA, hpositive⟩ := hH.2.2.2.2.2.2.2
  have hwidth := (hcap.1 t ht hsmall).congr' (show
      (fun n => terminalWidth true c Γ (H.x n) (H.q n) m (H.q n) /
        terminalWidth true c Γ (H.x n) (H.q n) m (t n)) =ᶠ[freeFilter U]
      (fun n => L n 0) from by
    filter_upwards [hH.2.2.2.1, ht, hpositive] with n hn htn hp
    exact (sourceHyperbolicDeriv_zero_eq_width_ratio hH.2.1 hn.2.1 htn.1 htn.2 hn.2.2
      (pos_of_mul_pos_right (zero_lt_one.trans_le hp) hA.le)).symm)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hn
  have hbad : ∃ᶠ n in freeFilter U, ε ≤ dist (L n z) 1 := by
    simpa only [Filter.Frequently, not_le] using hn
  have htiny : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hwitness (k : ℕ) : ∃ n, (1 ≤ t n ∧ t n ≤ H.q n) ∧
      (1 ≤ H.q n ∧ PuzzleAdmissible c Γ (H.x n) (H.q n) m ∧
        ∀ j ≤ H.q n, IsLagRiemannPair c Γ (H.x n) (H.q n) m j
          (H.chart n j) (H.invChart n j)) ∧
      dist (L n 0) 1 < (1 : ℝ) / (k + 1) ∧ ε ≤ dist (L n z) 1 := by
    have he := Metric.tendsto_nhds.mp hwidth _ (by positivity : 0 < (1 : ℝ) / (k + 1))
    obtain ⟨n, hbad, ht, hH, he⟩ := (hbad.and_eventually (ht.and (hH.2.2.2.1.and he))).exists
    exact ⟨n, ht, hH, he, hbad⟩
  choose n hn using hwitness
  have hcenter : Tendsto (fun k => L (n k) 0) atTop (𝓝 1) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun k => (hn k).2.2.1.le) htiny)
  have hconv := tendsto_hyperbolic_derivative_of_center
    (L := fun k => L (n k)) (Eventually.of_forall fun k => by
      obtain ⟨hh, hm, h0⟩ := sourceTransition_on_disk c Γ m H (n k) (t (n k))
        (hn k).1.2 (hn k).2.1.2.1 ((hn k).2.1.2.2 _ le_rfl)
        ((hn k).2.1.2.2 _ (hn k).1.2)
      exact ⟨_, hh, hm, h0, fun _ _ => rfl⟩) hcenter
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp (hconv.tendsto_at hz) ε hε).exists
  exact (not_lt_of_ge (hn k).2.2.2) hk

private theorem sourceImage_converges {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {H : SourceDiskData} {G₀ : ℂ → ℂ}
    (h : IsSourceImageLimit c U r H (fun _ => 0) (D12Complex.sphereFinite ∘ G₀))
    (hcharts : ∀ᶠ n in freeFilter U, D12Complex.HolomorphicOn unitDisk (H.chart n (H.q n))) :
    TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0) G₀ (freeFilter U) unitDisk := by
  have hdom : D12Complex.IsDomain unitDisk := ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩,
    Metric.isOpen_ball, (convex_ball (0 : ℂ) 1).isPreconnected⟩
  have hhol : ∀ᶠ n in freeFilter U, D12Complex.HolomorphicOn unitDisk (sourceImage c r H n 0) :=
    hcharts.mono fun n hn => ⟨hn.1, fun z hz =>
      ((((Complex.differentiable_exp.const_mul c).iterate _) _).comp z (hn.2 z hz)).div_const _⟩
  have hconv : Specs.YeChenExp.NormalUltra.SphericalCompactConvergesOn (freeFilter U)
      (fun _ => unitDisk) unitDisk (fun n => D12Complex.sphereFinite ∘ sourceImage c r H n 0)
      (D12Complex.sphereFinite ∘ G₀) :=
    fun K hK hsub => ⟨Eventually.of_forall fun _ => hsub, h.2 K hK hsub⟩
  have hfin := finite_spherical_ultralimit U _ _ _ _ hdom hhol hconv
  have hnot : ¬ EqOn (D12Complex.sphereFinite ∘ G₀) (fun _ => D12Complex.sphereInfty) unitDisk := by
    intro he
    have hz := he (Metric.mem_ball_self zero_lt_one : (0 : ℂ) ∈ unitDisk)
    change OnePoint.some (G₀ 0) = OnePoint.infty at hz
    exact OnePoint.coe_ne_infty _ hz
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hdom.2.1]
  intro K hKD hK
  have hlocal := ((hfin.resolve_right hnot).2.2.2 hK hKD).2
  exact hlocal.congr_right fun z _ => rfl

/-- If the cutoff successor is ineffective, its transition tends to a rotation
by the width-tail hypothesis. The inverse on disks about the limiting radial
value forces its hyperbolic derivative to be small on that same radius. -/
private theorem false_of_ineffective_cutoff_successor
    (hradial : source_cap_radial_decay_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {G₀ : ℂ → ℂ}
    (hcap : HasForbiddenCap c μ Γ U r m H G₀)
    {δ : ℚ} (hδ : 0 < δ)
    (hineff : (fun n => cutoffTime c r (δ : ℝ) n + 1) ∉ effectiveTimes c U r) : False := by
  let N := cutoffTime c r (δ : ℝ)
  let t n := N n + 1
  let g n := sourceImage c r H n 0
  let l := freeFilter U
  let : NeBot l := U.1.neBot
  have hH := hcap.1
  have hr := hH.2.2.1
  have hb := hH.2.1
  have hc := hH.1.1.1
  have hδ' : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have ht : ∀ᶠ n in l, 1 ≤ t n ∧ t n ≤ H.q n :=
    (source_cap_cutoff_before_source_conditional hradial hcap hδ').mono
      fun n hn => ⟨Nat.succ_pos _, hn⟩
  have hsmall := tendsto_minimum_of_ineffective hr hineff
  obtain ⟨ξ₀, hξ₀, s₀, hs₀, hs₀', _, hu, hdis⟩ := hcap.2.2
  obtain ⟨I, ρ₀, hI, _, ξ, hξI, _, w, hw, hwlim, hdlim, _, _⟩ :=
    hradial c μ Γ U r m H G₀ hcap ξ₀ hξ₀ s₀ hs₀ hs₀' hu hdis
  have hξ : ‖ξ‖ = 1 := by
    have h := (hI hξI).1
    simpa only [dist_zero_right] using Metric.mem_sphere.mp h
  have hw₀ : w ≠ 0 := fun h => hw (h ▸ Set.mem_insert _ _)
  have hwN : w ∉ singularSet c U r N := by
    intro hm
    apply hw
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨⟨δ, hδ⟩, hm⟩)
  have hwOpen : IsOpen ((singularSet c U r N)ᶜ ∩ ({0} : Set ℂ)ᶜ) :=
    (isClosed_singularSet c U r N).isOpen_compl.inter isClosed_singleton.isOpen_compl
  obtain ⟨R, hR, hsubR⟩ := Metric.mem_nhds_iff.mp
    (hwOpen.mem_nhds (show w ∈ _ from ⟨hwN, hw₀⟩))
  let s := R / 4
  have hs : 0 < s := by dsimp [s]; positivity
  have hK : Metric.closedBall w (2 * s) ⊆ (singularSet c U r N)ᶜ ∩ ({0} : Set ℂ)ᶜ :=
    (Metric.closedBall_subset_ball (by dsimp [s]; linarith)).trans hsubR
  have havoid := eventually_orbit_avoids_compact c U r N (Metric.closedBall w (2 * s))
    (isCompact_closedBall _ _) (Set.disjoint_left.mpr fun u hu => (hK hu).1)
  have hcharts := hH.2.2.2.1.mono fun n hn => (hn.2.2 _ le_rfl).1.1
  have hconv := sourceImage_converges hcap.2.1.2.1 hcharts
  have hgder := hconv.deriv (hcharts.mono fun n hn v hv => by
    exact (((((Complex.differentiable_exp.const_mul c).iterate _) _).comp v
      (hn.2 v hv)).div_const (r n : ℂ)).differentiableWithinAt)
    (Metric.isOpen_ball : IsOpen unitDisk)
  have hcentralOpen : IsOpen (centralPiece c Γ m) := puzzlePiece_isOpen hb.2.2.1
  have hcentralZero : (0 : ℂ) ∈ centralPiece c Γ m := by
    change 0 ∈ connectedComponentIn (puzzleBoundaryAt c Γ m)ᶜ 0
    apply mem_connectedComponentIn
    cases m with
    | zero => simpa [Specs.YeChenExp.CPuzzleDef.puzzleBoundaryAt] using hb.2.2.2.2.1
    | succ m => exact centralOrbitAvoids_of_recurs c Γ hb hH.1.2 (m + 1)
  obtain ⟨d, hd, hdsub⟩ := Metric.mem_nhds_iff.mp (hcentralOpen.mem_nhds hcentralZero)
  have hrescale : ∀ᶠ n in l, ∀ v ∈ Metric.closedBall w (2 * s),
      ((r n : ℝ) : ℂ) * v ∈ centralPiece c Γ m := by
    have hdlim : Tendsto (fun n => r n * (‖w‖ + 2 * s)) l (𝓝 0) := by
      simpa using hr.2.mul_const (‖w‖ + 2 * s)
    filter_upwards [hdlim.eventually_lt_const hd] with n hn v hv
    apply hdsub
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hr.1 n).le]
    have hdist := Metric.mem_closedBall.mp hv
    have hnorm : ‖v‖ ≤ ‖w‖ + 2 * s := by
      calc
        ‖v‖ ≤ ‖v - w‖ + ‖w‖ := norm_le_norm_sub_add v w
        _ ≤ _ := by rw [← dist_eq_norm]; linarith
    exact (mul_le_mul_of_nonneg_left hnorm (hr.1 n).le).trans_lt hn
  have hmarkEventually : ∀ᶠ n in l, lagPoint c (H.x n) (H.q n) 0 ∈ centralPiece c Γ m := by
    have ht₀ : Tendsto (fun n => (r n : ℂ) * g n 0) l (𝓝 0) := by
      have hrComplex : Tendsto (fun n => (r n : ℂ)) l (𝓝 0) := by
        simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.comp hr.2
      simpa using hrComplex.mul (hconv.tendsto_at (Metric.mem_ball_self zero_lt_one))
    filter_upwards [ht₀.eventually_mem (hcentralOpen.mem_nhds hcentralZero), hH.2.2.2.1] with n hn hcharts
    change (f c)^[H.q n - 0] (H.x n) ∈ centralPiece c Γ m
    have hrn' : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr.1 n).ne'
    change (r n : ℂ) * ((f c)^[H.q n - 0] (H.chart n (H.q n) 0) / (r n : ℂ)) ∈ _ at hn
    rw [mul_div_cancel₀ _ hrn', (hcharts.2.2 _ le_rfl).2] at hn
    simpa [Specs.YeChenExp.CPuzzleDef.lagPoint] using hn
  have hbound {z : ℂ} (hz : z ∈ unitDisk) (hgz : G₀ z ∈ Metric.ball w s) :
      1 ≤ (1 - ‖z‖ ^ 2) * ‖deriv G₀ z‖ / s := by
    have hgz' := (hconv.tendsto_at hz).eventually_mem (Metric.isOpen_ball.mem_nhds hgz)
    have hest : ∀ᶠ n in l, sourceHyperbolicDeriv c H n (t n) z ≤
        (1 - ‖z‖ ^ 2) * ‖deriv (g n) z‖ / s := by
      filter_upwards [hH.2.2.2.1, ht, hgz', hrescale, havoid, hmarkEventually] with n hn htn hg hscale hav hmark
      have hrn := hr.1 n
      have hrn' : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrn.ne'
      let D := Metric.ball ((r n : ℂ) * g n z) (r n * s)
      have hscaled {v : ℂ} (hv : v ∈ D) : v / (r n : ℂ) ∈ Metric.closedBall w (2 * s) := by
        have hh : dist (v / (r n : ℂ)) (g n z) < s := by
          have he : v / (r n : ℂ) - g n z = (v - (r n : ℂ) * g n z) / (r n : ℂ) := by
            field_simp [hrn']
          rw [dist_eq_norm, he, norm_div, Complex.norm_real, Real.norm_of_nonneg hrn.le]
          exact (div_lt_iff₀ hrn).mpr (by simpa [D, Metric.mem_ball, dist_eq_norm, mul_comm] using hv)
        exact Metric.mem_closedBall.mpr ((dist_triangle _ (g n z) _).trans
          (by linarith [Metric.mem_ball.mp hg]))
      have hD : D ⊆ centralPiece c Γ m := fun v hv => by
        have h := hscale (v / (r n : ℂ)) (hscaled hv)
        rwa [mul_div_cancel₀ _ hrn'] at h
      have hpiece : centralPiece c Γ m = lagPiece c Γ (H.x n) (H.q n) m 0 :=
        connectedComponentIn_eq hmark
      apply sourceHyperbolicDeriv_le_of_inverse_disk hz hs hrn hc htn.2 hn.2.1 hn.2.2
        (hD.trans hpiece.subset)
      intro j hj hjD
      have hscaledMark := hscaled hjD
      by_cases hj₀ : j = 0
      · subst j
        exact (hK (by simpa [a] using hscaledMark)).2 (Set.mem_singleton _)
      · exact hav j (Nat.one_le_iff_ne_zero.mpr hj₀) (Nat.le_of_lt_succ hj) hscaledMark
    exact le_of_tendsto_of_tendsto
      (tendsto_sourceHyperbolicDeriv_one_of_center hH hcap.2.1 ht hsmall hz)
      (((hgder.tendsto_at hz).norm.const_mul (1 - ‖z‖ ^ 2)).div_const s) hest
  have hfinal : ∀ᶠ ρ : ℝ in 𝓝[<] 1, 1 ≤
      ((1 + ρ) * ((1 - ρ) * ‖deriv G₀ ((ρ : ℂ) * ξ)‖)) / s := by
    filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one),
      hwlim.eventually_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hs))] with ρ hρ hρ₀ hG
    have hnorm : ‖(ρ : ℂ) * ξ‖ = ρ := by
      rw [norm_mul, hξ, mul_one, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ₀)]
    have hb := hbound (mem_ball_zero_iff.mpr (hnorm.trans_lt hρ)) hG
    rw [hnorm] at hb
    convert hb using 1
    ring
  have hzero : Tendsto (fun ρ : ℝ => ((1 + ρ) *
      ((1 - ρ) * ‖deriv G₀ ((ρ : ℂ) * ξ)‖)) / s) (𝓝[<] 1) (𝓝 0) := by
    have hρ : Tendsto (fun ρ : ℝ => 1 + ρ) (𝓝[<] 1) (𝓝 (1 + 1)) :=
      (continuous_const.add continuous_id).continuousWithinAt
    simpa using (hρ.mul hdlim).div_const s
  obtain ⟨ρ, hρ, hc⟩ := (hfinal.and (hzero.eventually_lt_const (zero_lt_one : (0 : ℝ) < 1))).exists
  exact (not_lt_of_ge hρ) hc

theorem source_cap_late_derivatives_conditional
    (hradial : source_cap_radial_decay_type) :
    Specs.YeChenExp.MLateDerivatives.source_cap_late_derivatives_type := by
  intro c μ Γ U r m H G₀ hcap
  refine ⟨fun δ hδ => source_cap_cutoff_before_source_conditional hradial hcap
    (by exact_mod_cast hδ), ?_⟩
  rcases cutoff_small_or_ineffective_successor hcap.1.1.2 hcap.1.2.2.1 with h | ⟨δ, hδ, hineff⟩
  · exact tendsto_cutoff_derivatives_of_small_minima hradial hcap h
  · exact (false_of_ineffective_cutoff_successor hradial hcap hδ hineff).elim

end YeChenExp

theorem _root_.«YeChenExp».«source_cap_late_derivatives» : _root_.«Specs».«YeChenExp».«MLateDerivatives».«source_cap_late_derivatives_type» :=
  @_root_.«YeChenExp».«source_cap_late_derivatives_conditional» (@_root_.«YeChenExp».«source_cap_radial_decay»)
