import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LReturnComponent
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M161
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImages
import Mathlib.Topology.MetricSpace.Thickening

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LRecoverWidth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M163
noncomputable section

open Filter Function Set D12Complex Metric
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.LReturnComponent Specs.YeChenExp.LRecoverWidth
  Specs.YeChenExp.M163 Specs.YeChenExp.MImages Specs.YeChenExp.LReturns
  Specs.YeChenExp.MWidthTail Specs.YeChenExp.CWidthDef
open private puzzlePiece_riemannComponent from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeight

private theorem central_mark_mem {c : ℂ} {Γ : Set ℂ} {m : ℕ} {z : ℂ}
    (hz : z ∈ centralPiece c Γ m) : (0 : ℂ) ∈ centralPiece c Γ m := by
  change z ∈ connectedComponentIn (puzzleBoundaryAt c Γ m)ᶜ 0 at hz
  exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨z, hz⟩)

private theorem lag_zero_piece_eq_central {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m : ℕ}
    (hz : lagPoint c x q 0 ∈ centralPiece c Γ m) :
    lagPiece c Γ x q m 0 = centralPiece c Γ m := by
  exact (connectedComponentIn_eq hz).symm

private theorem terminal_height_tendsto {c : ℂ} {Γ : Set ℂ} {m : ℕ} {l : Filter ℕ}
    {x : ℕ → ℂ} {d : ℕ → ℕ} (hΓ : PuzzleBoundary c Γ)
    (hy : Tendsto (fun n => lagPoint c (x n) (d n) 0) l (𝓝 0))
    (hadm : ∀ᶠ n in l, 1 ≤ d n ∧ PuzzleAdmissible c Γ (x n) (d n) m ∧
      lagPoint c (x n) (d n) 0 ∈ centralPiece c Γ m) :
    Tendsto (fun n => (lagHeight c Γ (x n) (d n) m 0).toReal) l atTop := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  obtain ⟨n, hn⟩ := hadm.exists
  have hzero := central_mark_mem hn.2.2
  have hz : PuzzlePieceDefined c Γ m 0 :=
    connectedComponentIn_subset _ _ hzero
  obtain ⟨hV, hcV⟩ := puzzlePiece_riemannComponent hΓ hz hzero
  let V := centralPiece c Γ m
  change connectedComponentIn V 0 = V at hcV
  let φ := (normalizedRiemannPair V 0).2
  let χ := (normalizedRiemannPair V 0).1
  obtain ⟨_, hχφ, hχ0, _⟩ := normalized_riemann_pair hV
  change BiholomorphicPair unitDisk (connectedComponentIn V 0) χ φ at hχφ
  change χ 0 = 0 at hχ0
  have hφ0 : φ 0 = 0 := by
    simpa only [hχ0] using hχφ.2.2.2.2.1 (Metric.mem_ball_self zero_lt_one)
  have hφc := (hχφ.2.1.2 0 (mem_connectedComponentIn hzero)).continuousAt
  have ht : Tendsto (fun n => ‖φ (lagPoint c (x n) (d n) 0)‖) l (𝓝 0) := by
    simpa only [Function.comp_def, hφ0, norm_zero] using (hφc.tendsto.comp hy).norm
  have hlp : ∀ᶠ n in l, lagPoint c (x n) (d n) 0 ≠ 0 := hadm.mono fun n hn => by
    change (f c)^[d n] (x n) ≠ 0
    exact iterate_ne_zero hΓ.1 hn.1 (x n)
  have hnorm : ∀ᶠ n in l, 0 < ‖φ (lagPoint c (x n) (d n) 0)‖ := by
    filter_upwards [hadm, hlp] with n hn hp
    apply norm_pos_iff.mpr
    intro he
    have hm : lagPoint c (x n) (d n) 0 ∈ connectedComponentIn V 0 := by
      rw [hcV]
      exact hn.2.2
    exact hp ((hχφ.2.2.2.2.2 hm).symm.trans ((congrArg χ he).trans hχ0))
  have hlog := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht, hnorm⟩))
  apply hlog.congr'
  filter_upwards [hadm, hlp] with n hn hp
  have hm : lagPoint c (x n) (d n) 0 ∈ connectedComponentIn V 0 := by
    rw [hcV]
    exact hn.2.2
  have he := lag_zero_piece_eq_central hn.2.2
  change -Real.log ‖φ (lagPoint c (x n) (d n) 0)‖ =
    (green (lagPiece c Γ (x n) (d n) m 0) 0 (lagPoint c (x n) (d n) 0)).toReal
  rw [he]
  exact (planeGreen_eq_riemann hV hχφ hχ0 hm hp).symm

private theorem recoveredWidth_asymp {l : Filter ℕ} {Q W : ℕ → ℝ}
    (hQ : Asymp l Q (fun _ => 1)) (hW : ∀ᶠ n in l, 0 < W n)
    (hlim : Tendsto (fun n => Q n / W n) l (𝓝 2)) :
    Asymp l W (fun _ => 1) := by
  obtain ⟨C, hC, hupper⟩ := hQ.1
  obtain ⟨D, hD, hlower⟩ := hQ.2
  have h₁ := hlim.eventually (lt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  have h₃ := hlim.eventually (gt_mem_nhds (show (2 : ℝ) < 3 by norm_num))
  refine ⟨⟨C, hC, ?_⟩, ⟨D * 3, by positivity, ?_⟩⟩
  · filter_upwards [hW, hupper, h₁] with n hw hu h
    exact ((one_mul (W n)).symm.trans_lt ((lt_div_iff₀ hw).mp h)).le.trans hu
  · filter_upwards [hW, hlower, h₃] with n hw hl h
    have h' := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hw).mp h).le hD.le
    simpa only [mul_assoc] using hl.trans h'

private theorem ereal_width_limit (U : FreeUltrafilter) (W : ℕ → ℝ) :
    ∃ L : EReal, Tendsto (fun n => (W n : EReal)) (freeFilter U) (𝓝 L) :=
  ⟨_, (U.1.map fun n => (W n : EReal)).le_nhds_lim⟩

private theorem real_width_limit (U : FreeUltrafilter) (W : ℕ → ℝ)
    (hW : Asymp (freeFilter U) W (fun _ => 1)) :
    ∃ L : ℝ, 0 < L ∧ Tendsto W (freeFilter U) (𝓝 L) := by
  let : NeBot (freeFilter U) := U.1.neBot
  obtain ⟨C, hC, hu⟩ := hW.1
  obtain ⟨D, hD, hl⟩ := hW.2
  obtain ⟨L, hL⟩ := ereal_width_limit U W
  have hl' : ∀ᶠ n in freeFilter U, 1 / D ≤ W n :=
    hl.mono fun n h => (div_le_iff₀ hD).2 (by simpa [mul_comm] using h)
  have hLo : ((1 / D : ℝ) : EReal) ≤ L := ge_of_tendsto hL
    (hl'.mono fun n h => EReal.coe_le_coe_iff.mpr h)
  have hHi : L ≤ (C : EReal) := le_of_tendsto hL
    (hu.mono fun n h => EReal.coe_le_coe_iff.mpr (by simpa using h))
  have he : (L.toReal : EReal) = L := EReal.coe_toReal
    (hHi.trans_lt (EReal.coe_lt_top C)).ne ((EReal.bot_lt_coe _).trans_le hLo).ne'
  refine ⟨L.toReal, ?_, EReal.tendsto_coe.mp ?_⟩
  · have hh : 1 / D ≤ L.toReal := EReal.coe_le_coe_iff.mp (he ▸ hLo)
    exact (by positivity : 0 < 1 / D).trans_le hh
  · rwa [he]


private theorem return_width_tail
    (recover : recoverReturnWidths_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {d : ℕ → ℕ} {a : ℂ} (m : ℕ)
    (hreg : Specs.YeChenExp.MRegime.MRegime c μ) (hΓ : PuzzleBoundary c Γ) (hr : IsScale U r) (ha : a ≠ 0)
    (hreturn : RecoveryReturn c U r d a)
    (hy : Tendsto (fun n => returnLagPoint c r a d n 0 / (r n : ℂ)) (freeFilter U) (𝓝 a))
    (ε M : ℝ) (hε : 0 < ε) (hM : 0 < M)
    (hdata : ∀ᶠ n in freeFilter U,
      returnLagPoint c r a d n 0 ∈ centralPiece c Γ m ∧
      PuzzleAdmissible c Γ (returnStart r a n) (d n) m ∧
      (∀ i, i ≤ d n → ε * r n ≤ ‖returnLagPoint c r a d n i‖) ∧
      (∀ i, 1 ≤ i → i ≤ d n →
        lagHeight c Γ (returnStart r a n) (d n) m i ≤ ENNReal.ofReal M))
    (hW : Asymp (freeFilter U)
      (fun n => Specs.YeChenExp.CWidthDef.relativeWidth c Γ (returnStart r a n) (d n) m (d n)) (fun _ => 1)) :
    WidthTailStable U c Γ true (returnStart r a) d (fun _ => m) r := by
  let l := freeFilter U
  let : NeBot l := U.1.neBot
  let x := returnStart r a
  let W (n i : ℕ) := Specs.YeChenExp.CWidthDef.relativeWidth c Γ (x n) (d n) m i
  have hd : ∀ᶠ n in l, 1 ≤ d n := hreturn.1
  have hadm : ∀ᶠ n in l, 1 ≤ d n ∧ PuzzleAdmissible c Γ (x n) (d n) m ∧
      returnLagPoint c r a d n 0 ∈ centralPiece c Γ m :=
    (hd.and hdata).mono fun _ h => ⟨h.1, h.2.2.1, h.2.1⟩
  have hy₀ : Tendsto (fun n => returnLagPoint c r a d n 0) l (𝓝 0) := by
    have hr' := Complex.continuous_ofReal.continuousAt.tendsto.comp hr.2
    have h := hy.mul hr'
    simp only [Complex.ofReal_zero, mul_zero] at h
    refine h.congr fun n => div_mul_cancel₀ _ ?_
    exact_mod_cast (hr.1 n).ne'
  have ht := terminal_height_tendsto hΓ hy₀ hadm
  obtain ⟨C, hC, hCbound⟩ := hW.1
  obtain ⟨D, hD, hDbound⟩ := hW.2
  have hpos : ∀ᶠ n in l, 0 < W n (d n) := by
    filter_upwards [hDbound] with n hn
    exact pos_of_mul_pos_right (zero_lt_one.trans_le hn) hD.le
  have hbig : Asymptotics.IsBigO l (fun n => W n (d n)) (fun _ => (1 : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [hCbound, hpos] with n hn hp
    simpa [Real.norm_eq_abs, abs_of_pos hp] using hn
  have hlower : ∃ γ : ℝ, 0 < γ ∧ ∀ i ∈ Specs.YeChenExp.Scales.effectiveTimes c U r,
      (∀ᶠ n in l, 1 ≤ i n ∧ i n ≤ d n) →
      ∃ L : EReal, (γ : EReal) ≤ L ∧
        Tendsto (fun n => (W n (i n) : EReal)) l (𝓝 L) := by
    refine ⟨1 / D, by positivity, ?_⟩
    intro i _ hi
    obtain ⟨L, hL⟩ := ereal_width_limit U (fun n => W n (i n))
    refine ⟨L, ge_of_tendsto hL ?_, hL⟩
    filter_upwards [hadm, hi, hDbound] with n hn hni hDn
    have hc : (0 : ℂ) ∈ lagPiece c Γ (x n) (d n) m 0 :=
      (lag_zero_piece_eq_central hn.2.2).symm ▸ central_mark_mem hn.2.2
    have hne : lagPoint c (x n) (d n) 0 ≠ 0 := by
      change (f c)^[d n] (x n) ≠ 0
      exact iterate_ne_zero hΓ.1 hn.1 (x n)
    have hmono := (width_steps true c Γ (x n) (d n) m hΓ hn.2.1
      (fun _ => ⟨hc, hne⟩)).2.1 (i n) (d n) hni.1 hni.2 le_rfl
    exact EReal.coe_le_coe_iff.mpr
      (((div_le_iff₀ hD).mpr (by rw [mul_comm]; exact hDn)).trans hmono)
  by_contra htail
  obtain ⟨s, hdrop, hmark⟩ := width_drop_return c μ Γ U r (fun _ => 1) x d
    (fun _ => m) true hreg hΓ hr (hadm.mono fun _ h => ⟨h.1, h.2.1⟩)
    M ε 1 hM.le hε zero_lt_one
    (hdata.mono fun n hn => ⟨fun i hi => hn.2.2.2 i (Finset.mem_Ico.mp hi).1
      (Finset.mem_Ico.mp hi).2.le,
      fun i hi => hn.2.2.1 i (Finset.mem_Ico.mp hi).2.le, zero_lt_one, le_rfl⟩)
    ht (by simpa only [Specs.YeChenExp.MWidthTail.terminalWidth] using hbig)
    (by simpa only [Specs.YeChenExp.MWidthTail.terminalWidth, div_one] using hlower) (Or.inr htail)
  obtain ⟨hsy, δ, hδ, hsf⟩ := hmark rfl (Eventually.of_forall fun _ => rfl) a ha hy
  have hs : a ∈ identityConvergenceSet c U r s := by
    refine mem_sUnion.mpr ⟨disk a δ, ⟨a, δ, hδ, rfl, ?_⟩, mem_ball_self hδ⟩
    exact (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr
      (fun K hK hcompact => (hsf hcompact hK).2)
  obtain ⟨_, hslag, ⟨Lq, Ls, hlt, hq, hs'⟩, _, _⟩ := hdrop
  have hratio := (recover (d := d) (s := s) m hreg hΓ hr ha hreturn
    (hslag.mono fun _ h => h.1) (hslag.mono fun _ h => h.2.le) hsy hs).2.2.2.2.2.2.2
  obtain ⟨L, _, hL⟩ := real_width_limit U (fun n => W n (d n)) hW
  have he : (L : EReal) = Lq :=
    tendsto_nhds_unique (EReal.tendsto_coe.mpr hL) (by simpa [Specs.YeChenExp.MWidthTail.terminalWidth, W] using hq)
  have hprod : Tendsto (fun n => W n (s n)) l (𝓝 L) := by
    have h := hratio.mul hL
    rw [one_mul] at h
    exact h.congr' (hpos.mono fun n hn => div_mul_cancel₀ _ hn.ne')
  have he' : (L : EReal) = Ls :=
    tendsto_nhds_unique (EReal.tendsto_coe.mpr hprod) (by simpa [Specs.YeChenExp.MWidthTail.terminalWidth, W] using hs')
  exact hlt.ne (he.symm.trans he')


private theorem identity_convergence_on_component (c : ℂ) (U : FreeUltrafilter)
    (r : ℕ → ℝ) (d : ℕ → ℕ) (a : ℂ) :
    TendstoLocallyUniformlyOn (rescaledIterate c r d) id (freeFilter U)
      (returnComponent c U r d a) :=
  (tendsto_identityConvergenceSet c U r d).mono (connectedComponentIn_subset _ a)

private theorem spherical_terminal_limit
    {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {H : SourceDiskData} {X : ℂ → ℂ}
    {A : Set ℂ} (hr : IsScale U r) (hA : IsOpen A)
    (hX : ContinuousOn X unitDisk) (hmap : MapsTo X unitDisk A)
    (hχ : HolomorphicConvergesOn (freeFilter U) (fun _ => unitDisk) unitDisk
      (fun n z => H.chart n (H.q n) z / (r n : ℂ)) X)
    (hF : TendstoLocallyUniformlyOn (rescaledIterate c r H.q) id (freeFilter U) A) :
    IsSourceImageLimit c U r H (fun _ => 0) (sphereFinite ∘ X) := by
  refine ⟨Eventually.of_forall fun _ => Nat.zero_le _, ?_⟩
  intro K hK hKD ε hε
  let L := X '' K
  have hL : IsCompact L := hK.image_of_continuousOn (hX.mono hKD)
  obtain ⟨δ, hδ, hLA⟩ := hL.exists_cthickening_subset_open hA (image_subset_iff.mpr
    fun _ hz => hmap (hKD hz))
  have h₁ := Metric.tendstoUniformlyOn_iff.mp (hχ.2.2 hK hKD).2
    (min δ (ε / 2)) (lt_min hδ (half_pos hε))
  have h₂ := Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hA).mp hF _ hLA hL.cthickening)
    (ε / 2) (half_pos hε)
  filter_upwards [h₁, h₂] with n hn hFn
  intro z hz
  let w := H.chart n (H.q n) z / (r n : ℂ)
  have hw : w ∈ cthickening δ L := by
    apply closedBall_subset_cthickening (mem_image_of_mem X hz) δ
    exact ((dist_comm w (X z)).trans_lt (hn z hz)).le.trans (min_le_left _ _)
  have he : sourceImage c r H n 0 z = rescaledIterate c r H.q n w := by
    change (f c)^[H.q n - 0] (H.chart n (H.q n) z) / (r n : ℂ) =
      (f c)^[H.q n] ((r n : ℂ) * w) / (r n : ℂ)
    dsimp only [w]
    rw [Nat.sub_zero, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hr.1 n).ne')]
  have hdist : dist (X z) (sourceImage c r H n 0 z) < ε := by
    rw [he]
    exact (dist_triangle _ w _).trans_lt (by
      have hsmall := (hn z hz).trans_le (min_le_right _ _)
      have hf := hFn w hw
      change dist w (rescaledIterate c r H.q n w) < ε / 2 at hf
      linarith)
  change ‖X z - sourceImage c r H n 0 z‖ /
    (Chordal.weight (X z) * Chordal.weight (sourceImage c r H n 0 z)) < ε
  have hweight (v : ℂ) : 1 ≤ Chordal.weight v := by
    unfold Chordal.weight
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  exact (div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le
    (hweight _) (hweight _))).trans_lt (by simpa [dist_eq_norm] using hdist)

theorem maximalReturnComponent_conditional
    (recover : recoverReturnWidths_type) (bounds : returnOrbitBounds_type)
    (cover : source_terminal_universal_cover_type) : maximalReturnComponent_type := by
  classical
  intro c μ Γ U r d a m hreg hΓ hr ha hreturn A B hAB
  let l := freeFilter U
  let x := returnStart r a
  let y := returnLagPoint c r a d
  obtain ⟨hy, hb⟩ := bounds hreg hΓ hr ha hreturn
  obtain ⟨ε, M, hε, hM, hdata⟩ := hb m
  have hstart : Tendsto (fun n => y n (d n) / (r n : ℂ)) l (𝓝 a) := by
    refine tendsto_const_nhds.congr fun n => ?_
    change a = (f c)^[d n - d n] (x n) / (r n : ℂ)
    simp [x, mul_comm (r n : ℂ), Complex.ofReal_ne_zero.mpr (hr.1 n).ne']
  obtain ⟨_, _, hQ, hpos, hratio, ⟨χ, ψ, X, J, hpair, hXJ, hX0, hχ⟩, _, _⟩ :=
    recover (d := d) (s := d) m hreg hΓ hr ha hreturn hreturn.1
      (Eventually.of_forall fun _ => le_rfl) hstart hreturn.2.1
  have hW := recoveredWidth_asymp hQ hpos hratio
  have htail := return_width_tail recover m hreg hΓ hr ha hreturn hy ε M hε hM hdata hW
  let charts (n i : ℕ) := normalizedRiemannPair
    (lagPiece c Γ (x n) (d n) m i) (y n i)
  let H : SourceDiskData := {
    x := x
    q := d
    chart := fun n i => if i = d n then χ n else (charts n i).1
    invChart := fun n i => if i = d n then ψ n else (charts n i).2 }
  have hχH : HolomorphicConvergesOn l (fun _ => unitDisk) unitDisk
      (fun n z => H.chart n (H.q n) z / (r n : ℂ)) X := by
    simpa only [H, ite_eq_left rfl, ite_true] using hχ
  have habs : Asymp l (fun n => ‖y n 0‖) r := by
    have hn := hy.norm
    have hu := hn.eventually (gt_mem_nhds (lt_add_one ‖a‖))
    refine ⟨⟨‖a‖ + 1, by positivity, ?_⟩, ⟨1 / ε, by positivity, ?_⟩⟩
    · filter_upwards [hu] with n hn
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le] at hn
      exact ((div_lt_iff₀ (hr.1 n)).mp hn).le
    · filter_upwards [hdata] with n hn
      calc
        r n = (1 / ε) * (ε * r n) := by field_simp
        _ ≤ (1 / ε) * ‖y n 0‖ := mul_le_mul_of_nonneg_left
          (hn.2.2.1 0 (Nat.zero_le _)) (by positivity)
  have hhist : IsSourceDiskHistory c μ Γ U r m H := by
    refine ⟨hreg, hΓ, hr, ?_, habs, ⟨ε, hε, ?_⟩, hW⟩
    · filter_upwards [hreturn.1, hdata, hpair] with n hd hn hp
      refine ⟨hd, hn.2.1, ?_⟩
      intro i hi
      by_cases he : i = d n
      · subst i
        simpa only [H, ite_eq_left rfl, ite_true] using hp.1
      · have hd' : y n i ∈ (puzzleBoundaryAt c Γ (m + i))ᶜ := hn.2.1 i hi
        have hm := mem_connectedComponentIn hd'
        obtain ⟨hU, hcomp⟩ := puzzlePiece_riemannComponent hΓ (hn.2.1 i hi) hm
        obtain ⟨_, hp, h0, _⟩ := normalized_riemann_pair hU
        rw [hcomp] at hp
        simp only [H, ite_eq_right he]
        exact ⟨hp, h0⟩
    · exact hdata.mono fun n hn i _ hi => hn.2.2.1 i hi
  have hXA : X '' unitDisk = A := by
    refine Subset.antisymm hXJ.2.2.1.image_subset ?_
    exact fun z hz => ⟨J z, hXJ.2.2.2.1 hz, hXJ.2.2.2.2.2 hz⟩
  have hXc : ContinuousOn X unitDisk := fun z hz => (hXJ.1.2 z hz).continuousAt.continuousWithinAt
  have hlimit := spherical_terminal_limit hr hXJ.2.1.1 hXc hXJ.2.2.1
    hχH (identity_convergence_on_component c U r d a)
  have hcap : SourceCapHypotheses c Γ U r m H X := ⟨htail, hlimit, hXA.symm ▸ hAB⟩
  obtain ⟨hc, hsc⟩ := cover c μ Γ U r m H X hhist hcap
  rw [hX0] at hc
  refine ⟨htail, ⟨H, X, J, rfl, rfl, hhist, hXJ, hX0, hχH, hcap, hc, hsc⟩, ?_⟩
  obtain ⟨hmap, hsurj, _⟩ := hc.2.2.1
  rw [← hXA]
  refine Subset.antisymm hmap.image_subset ?_
  intro z hz
  obtain ⟨w, hw⟩ := hsurj ⟨z, hz⟩
  exact ⟨w, w.property, congrArg Subtype.val hw⟩

end YeChenExp

theorem _root_.«YeChenExp».«maximalReturnComponent» : _root_.«Specs».«YeChenExp».«LReturnComponent».«maximalReturnComponent_type» :=
  @_root_.«YeChenExp».«maximalReturnComponent_conditional» (@_root_.«YeChenExp».«recoverReturnWidths») (@_root_.«YeChenExp».«returnOrbitBounds») (@_root_.«YeChenExp».«source_terminal_universal_cover»)
