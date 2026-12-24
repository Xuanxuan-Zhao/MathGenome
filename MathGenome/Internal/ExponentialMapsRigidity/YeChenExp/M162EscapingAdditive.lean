import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M162EscapingAdditive
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MarkedLog
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.ClassicalDomains
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MHalfInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NoTrapping

noncomputable section

open Filter Set Function D12Complex Metric
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.Limits (FreeUltrafilter freeFilter)
open Specs.YeChenExp.Scales (IsScale effectiveTimes)
open Specs.YeChenExp.M162
open Specs.YeChenExp.MWidthTail (WidthTailStable terminalWidth)

open private exists_marked_chart markedPiece_component markedPiece_eq_component iterate_mark
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
open private plane_cover_of_pair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws
open private disk_distance_lt_real_iff from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic

private theorem inverse_restrict {c : ℂ} {i : ℕ} {V S : Set ℂ} {y₀ yᵢ : ℂ} {J : ℂ → ℂ}
    (hJ : IsMarkedInverse c i V y₀ yᵢ J) (hSV : S ⊆ V) (hS : IsOpen S) :
    IsMarkedInverse c i S y₀ yᵢ J :=
  ⟨hJ.1, ⟨⟨hS, fun z hz => hJ.2.1.1.2 z (hSV hz)⟩, hJ.2.1.2.mono hSV⟩,
    hJ.2.2.mono hSV⟩

private theorem inverse_mapsTo_lagPiece {c x : ℂ} {Γ V : Set ℂ} {i q m : ℕ}
    {J : ℂ → ℂ} (_hi : i ≤ q) (hV : IsSimplyConnected V)
    (hy : lagPoint c x q 0 ∈ V) (hsub : V ⊆ lagPiece c Γ x q m 0)
    (hJ : IsMarkedInverse c i V (lagPoint c x q 0) (lagPoint c x q i) J) :
    MapsTo J V (lagPiece c Γ x q m i) := by
  have hcont : ContinuousOn J V := fun z hz => (hJ.2.1.1.2 z hz).continuousAt.continuousWithinAt
  have hpre := hV.isPathConnected.isConnected.isPreconnected.image J hcont
  apply image_subset_iff.mp
  change J '' V ⊆ connectedComponentIn (puzzleBoundaryAt c Γ (m + i))ᶜ (lagPoint c x q i)
  apply hpre.subset_connectedComponentIn
  · exact ⟨_, hy, hJ.1⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h := connectedComponentIn_subset _ _ (hsub hz)
    change z ∉ (f c)^[m] ⁻¹' Γ at h
    change (f c)^[m + i] (J z) ∉ Γ
    rw [iterate_add_apply]
    rwa [show (f c)^[i] (J z) = z from hJ.2.2 hz]

private theorem hyperbolicBall_eq_riemann_image {V : Set ℂ} {y : ℂ} {K : ℝ}
    {χ ψ : ℂ → ℂ} (hs : IsSimplyConnected V) (hy : y ∈ V)
    (hχ : BiholomorphicPair unitDisk V χ ψ) (hχ0 : χ 0 = y) :
    hyperbolicBall V y (ENNReal.ofReal K) = χ '' disk 0 (Real.tanh (K / 2)) := by
  have hcom := hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hy
  have hcover : PointedDiskCover planeCharts (connectedComponentIn V y) y χ := by
    rw [hcom]
    exact ⟨plane_cover_of_pair hχ, hχ0⟩
  change Specs.YeChenExp.Geometry.hyperbolicBall V y _ = _
  rw [hyperbolicBall_image hχ.2.1.1 hcover]
  change χ '' hyperbolicBall unitDisk 0 _ = _
  congr 1
  ext z
  simpa only [Specs.YeChenExp.Geometry.hyperbolicBall, Set.mem_ofPred_eq,
    Specs.YeChenExp.Base.disk, mem_ball_zero_iff] using
    (disk_distance_lt_real_iff (z := z) (r := K))

private theorem chart_image_ball {V : Set ℂ} {χ ψ : ℂ → ℂ} {s : ℝ}
    (hχ : BiholomorphicPair unitDisk V χ ψ) (hs : s ≤ 1) :
    χ '' disk 0 s = V ∩ ψ ⁻¹' disk 0 s := by
  have hsub : disk 0 s ⊆ unitDisk := Metric.ball_subset_ball hs
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hχ.2.2.1 (hsub hw), by simpa only [mem_preimage, hχ.2.2.2.2.1 (hsub hw)] using hw⟩
  · intro hz
    exact ⟨ψ z, hz.2, hχ.2.2.2.2.2 hz.1⟩

private theorem hyperbolicBall_open_subset {V : Set ℂ} {y : ℂ} {K : ℝ}
    {χ ψ : ℂ → ℂ} (hs : IsSimplyConnected V) (hy : y ∈ V)
    (hχ : BiholomorphicPair unitDisk V χ ψ) (hχ0 : χ 0 = y) :
    IsOpen (hyperbolicBall V y (ENNReal.ofReal K)) ∧
      hyperbolicBall V y (ENNReal.ofReal K) ⊆ V := by
  rw [hyperbolicBall_eq_riemann_image hs hy hχ hχ0,
    chart_image_ball hχ (Real.tanh_lt_one _).le]
  have hc : ContinuousOn ψ V := fun z hz => (hχ.2.1.2 z hz).continuousAt.continuousWithinAt
  exact ⟨hc.isOpen_inter_preimage hχ.2.1.1 Metric.isOpen_ball, inter_subset_left⟩

private theorem additive_target_bound {s : ℝ} (hs : 0 ≤ s) (h₁ : s < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ {V : Set ℂ} {χ ψ : ℂ → ℂ},
      BiholomorphicPair unitDisk V χ ψ →
      ∀ z ∈ disk 0 s, ‖χ z - χ 0‖ ≤ B * ‖deriv χ 0‖ := by
  obtain ⟨a, B, ha, hB, h⟩ := koebe_twoPoint s hs h₁
  refine ⟨B, hB, ?_⟩
  intro V χ ψ hχ z hz
  have hχ' : UnivalentOn unitDisk χ := ⟨hχ.1, hχ.2.2.2.2.1.injOn⟩
  have h0 : (0 : ℂ) ∈ Metric.closedBall 0 (s * 1) := by simpa using hs
  have hz' : z ∈ Metric.closedBall 0 (s * 1) := by
    simpa only [mul_one] using Metric.ball_subset_closedBall hz
  by_cases he : z = 0
  · simpa [he] using mul_nonneg hB.le (norm_nonneg (deriv χ 0))
  have hb := (h χ 0 1 zero_lt_one hχ' 0 h0 z hz').2 (Ne.symm he)
  rw [norm_div, sub_zero] at hb
  have hzn : ‖z‖ < 1 := (mem_ball_zero_iff.mp hz).trans h₁
  exact ((div_le_iff₀ (norm_pos_iff.mpr he)).1 hb.2).trans
    (by simpa only [mul_one] using (mul_le_mul_of_nonneg_left hzn.le
      (mul_nonneg hB.le (norm_nonneg (deriv χ 0)))))

private theorem exists_riemann_chart {V : Set ℂ} {y : ℂ} (ho : IsOpen V)
    (hs : IsSimplyConnected V) (hp : V ≠ univ) (hy : y ∈ V) :
    ∃ χ ψ, BiholomorphicPair unitDisk V χ ψ ∧ χ 0 = y ∧
      ‖deriv χ 0‖ = conformalRadius V y := by
  have hR := isRiemannComponent_of_domain ho hs hp hy
  have ⟨_, hχ, hχ0, _⟩ := normalized_riemann_pair hR
  have hρ := conformalRadius_eq_norm_deriv hR hχ hχ0
  rw [hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hy] at hχ
  exact ⟨_, _, hχ, hχ0, hρ.symm⟩

private theorem continue_effective_inverse {c y₀ yᵢ : ℂ} {i : ℕ} {V : Set ℂ}
    {K : ℝ} {J : ℂ → ℂ} (hs : IsSimplyConnected V) (hy : y₀ ∈ V)
    (hp : V ≠ univ) (hJ : IsMarkedInverse c i V y₀ yᵢ J) :
    IsMarkedInverse c i (hyperbolicBall V y₀ (ENNReal.ofReal K)) y₀ yᵢ J := by
  obtain ⟨χ, ψ, hχ, hχ0, _⟩ := exists_riemann_chart hJ.2.1.1.1 hs hp hy
  have hS := hyperbolicBall_open_subset (K := K) hs hy hχ hχ0
  exact inverse_restrict hJ hS.2 hS.1

open private iterateChart_deriv_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
open private pair_norm_deriv_mul from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk

private theorem lagTransition_deriv_ratio {c x : ℂ} {Γ : Set ℂ} {q m i j : ℕ}
    {χj φj χi φi : ℂ → ℂ} {relative : Bool}
    (hΓ : PuzzleBoundary c Γ) (had : PuzzleAdmissible c Γ x q m)
    (hip : 1 ≤ i) (hij : i ≤ j) (hjq : j ≤ q)
    (hχj : IsLagRiemannPair c Γ x q m j χj φj)
    (hχi : IsLagRiemannPair c Γ x q m i χi φi)
    (hW : 0 < terminalWidth relative c Γ x q m i) :
    ‖deriv (lagTransition c j i χj φi) 0‖ =
      terminalWidth relative c Γ x q m j / terminalWidth relative c Γ x q m i := by
  let P (k : ℕ) := B (lagHeight c Γ x q m k).toReal
  have h0 : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hχi0 : χi 0 = lagPoint c x q i := hχi.2
  have heval : ((f c)^[j - i] ∘ χj) 0 = lagPoint c x q i := by
    rw [comp_apply, hχj.2]
    exact iterate_mark (c := c) (x := x) hij hjq
  have hρ := conformalRadius_eq_norm_deriv (markedPiece_component hΓ had (hij.trans hjq))
    (markedPiece_eq_component hΓ had (hij.trans hjq) |>.symm ▸ hχi.1) hχi.2
  have hmul := pair_norm_deriv_mul hχi.1 h0
  rw [hχi0, ← hρ] at hmul
  have hder := iterateChart_deriv_zero hΓ had hjq hχj hij
  change ‖deriv (φi ∘ ((f c)^[j - i] ∘ χj)) 0‖ = _
  rw [deriv_comp 0 (hχi.1.2.1.2 _ (heval.symm ▸ hχi0 ▸ hχi.1.2.2.1 h0))
    ((hasDerivAt_iterate c (j - i) (χj 0)).differentiableAt.comp 0 (hχj.1.1.2 0 h0)),
    norm_mul, heval, hder, ← mul_assoc]
  change ‖deriv φi (lagPoint c x q i)‖ * lagRadius c Γ x q m i = 1 at hmul
  rw [hmul, one_mul, eq_div_iff hW.ne']
  change (∏ k ∈ Finset.Ico i j, P k) * _ = _
  cases relative
  · change (∏ k ∈ Finset.Ico i j, P k) *
      (lagRadius c Γ x q m 0 * ∏ k ∈ Finset.range i, P k) =
      lagRadius c Γ x q m 0 * ∏ k ∈ Finset.range j, P k
    rw [Finset.prod_range_mul_prod_Ico _ hij |>.symm]
    ring
  · change (∏ k ∈ Finset.Ico i j, P k) *
      ((lagHeight c Γ x q m 0).toReal * ∏ k ∈ Finset.Ico 1 i, P k) =
      (lagHeight c Γ x q m 0).toReal * ∏ k ∈ Finset.Ico 1 j, P k
    rw [Finset.prod_Ico_consecutive _ hip hij |>.symm]
    ring

open private ud_simplyConnected from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Quarter

/-- Nearly extremal Schwarz maps admit a marked right inverse throughout
each fixed disk of radius below one. -/
private theorem near_rotation_inverse (U : FreeUltrafilter) (P : ℕ → ℂ → ℂ)
    (hP : ∀ᶠ n in freeFilter U,
      HolomorphicOn unitDisk (P n) ∧ MapsTo (P n) unitDisk unitDisk ∧ P n 0 = 0)
    (hd : Tendsto (fun n => ‖deriv (P n) 0‖) (freeFilter U) (𝓝 1))
    {s : ℝ} (_hs : 0 < s) (hs' : s < 1) :
    ∀ᶠ n in freeFilter U, ∃ G : ℂ → ℂ, G 0 = 0 ∧ HolomorphicOn (disk 0 s) G ∧
      MapsTo G (disk 0 s) unitDisk ∧ RightInvOn G (P n) (disk 0 s) := by
  let l := freeFilter U
  let : NeBot l := U.1.neBot
  have h0 : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hdom : IsDomain unitDisk := ⟨⟨0, h0⟩, isOpen_ball,
    ud_simplyConnected.isPathConnected.isConnected.isPreconnected⟩
  obtain ⟨F, hF⟩ := spherical_ultralimit_of_bounded U (fun _ => unitDisk) unitDisk P
    hdom (hP.mono fun _ h => h.1) (by
      intro K hk hK
      exact ⟨1, hP.mono fun n h => ⟨hK, fun z hz => (mem_ball_zero_iff.mp (h.2.1 (hK hz))).le⟩⟩)
  have hsingle (z : ℂ) (hz : z ∈ unitDisk) : ({z} : Set ℂ) ⊆ unitDisk :=
    singleton_subset_iff.mpr hz
  rcases finite_spherical_ultralimit U (fun _ => unitDisk) unitDisk P F hdom
    (hP.mono fun _ h => h.1) hF with ⟨_, hC⟩ | hinf
  · let Q := scalarFinitePart F
    have hpoint (z : ℂ) (hz : z ∈ unitDisk) : Tendsto (fun n => P n z) l (𝓝 (Q z)) :=
      (hC.2.2 isCompact_singleton (hsingle z hz)).2.tendsto_at (mem_singleton z)
    have hQ0 : Q 0 = 0 := tendsto_nhds_unique (hpoint 0 h0)
      (tendsto_const_nhds.congr' (hP.mono fun _ h => h.2.2.symm))
    have hQM : MapsTo Q unitDisk unitDisk := by
      intro z hz
      have hn : ∀ᶠ n in l, ‖P n z‖ ≤ ‖z‖ := hP.mono fun n h =>
        Schwarz.norm_le_norm (P n) h.1 h.2.1 h.2.2 z hz
      exact mem_ball_zero_iff.mpr
        ((le_of_tendsto (hpoint z hz).norm hn).trans_lt (mem_ball_zero_iff.mp hz))
    have hDp := iteratedDeriv_compactConvergesOn l (fun _ => unitDisk) unitDisk P Q hC 1
    have hD0 := (hDp isCompact_singleton (hsingle 0 h0)).2.tendsto_at (mem_singleton (0 : ℂ))
    have hQd : ‖deriv Q 0‖ = 1 := tendsto_nhds_unique
      (by simpa only [iteratedDeriv_one] using hD0.norm) hd
    obtain ⟨a, ha, hrot⟩ := Schwarz.rotation_of_norm_deriv_eq_one Q hC.1 hQM hQ0 hQd
    have hanz : a ≠ 0 := fun he => by simp [he] at ha
    have hinj : InjOn Q unitDisk := by
      intro z hz w hw he
      apply mul_left_cancel₀ hanz
      rwa [← hrot z hz, ← hrot w hw]
    have hclosed : closedBall (0 : ℂ) s ⊆ Q '' unitDisk := by
      intro w hw
      have hv : a⁻¹ * w ∈ unitDisk := by
        apply mem_ball_zero_iff.mpr
        rw [norm_mul, norm_inv, ha, inv_one, one_mul]
        exact (mem_closedBall_zero_iff.mp hw).trans_lt hs'
      exact ⟨_, hv, by rw [hrot _ hv, ← mul_assoc, mul_inv_cancel₀ hanz, one_mul]⟩
    obtain ⟨V, _, G, hV, hKex, _, hpair, hconv, _⟩ :=
      inverseOnCompacta l (fun _ => unitDisk) unitDisk P Q hC hinj
    have htarget := (hconv.2.2 (isCompact_closedBall 0 s) hclosed).1
    filter_upwards [hpair, hKex {0} isCompact_singleton (hsingle 0 h0), hP, htarget]
      with n hn hn0 hPn hsmall
    have hr : disk 0 s ⊆ P n '' V n := ball_subset_closedBall.trans hsmall
    refine ⟨G n, ?_, ⟨isOpen_ball, fun z hz => hn.2.1.2 z (hr hz)⟩,
      (hn.2.2.2.1.mono_left hr).mono_right ((hV n).trans inter_subset_left),
      hn.2.2.2.2.2.mono hr⟩
    have he := hn.2.2.2.2.1 (hn0 (mem_singleton (0 : ℂ)))
    simpa only [hPn.2.2] using he
  · exfalso
    have he := (hF {0} isCompact_singleton (hsingle 0 h0)).2 (1 / 2) (by norm_num)
    obtain ⟨n, hn, hp⟩ := (he.and hP).exists
    have hh := hn 0 (mem_singleton 0)
    change Specs.YeChenExp.Base.chordal (F 0) (sphereFinite (P n 0)) < 1 / 2 at hh
    rw [hinf h0, hp.2.2] at hh
    norm_num [Specs.YeChenExp.Base.chordal, D12Complex.Chordal.chordal,
      D12Complex.Chordal.weight, D12Complex.sphereInfty, D12Complex.sphereFinite] at hh

open private exists_markedLog from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MarkedLog

private theorem extend_marked_inverse {c y₀ yᵢ yNext : ℂ} {i : ℕ} {V : Set ℂ}
    {J : ℂ → ℂ} (hc : c ≠ 0) (hV : IsSimplyConnected V) (hy : y₀ ∈ V)
    (hJ : IsMarkedInverse c i V y₀ yᵢ J) (hmark : f c yNext = yᵢ)
    (hn : ∀ z ∈ V, J z ≠ 0) :
    ∃ G, IsMarkedInverse c (i + 1) V y₀ yNext G := by
  have hU : IsDomain V := ⟨⟨y₀, hy⟩, hJ.2.1.1.1, hV.isPathConnected.isConnected.isPreconnected⟩
  obtain ⟨G, hG, hG0, hGf⟩ := exists_markedLog hc hU hV hJ.2.1.1 hn hy
    (hmark.trans hJ.1.symm)
  have he : EqOn ((f c)^[i + 1] ∘ G) id V := by
    intro z hz
    have hstep : f c (G z) = J z := hGf hz
    change (f c)^[i + 1] (G z) = z
    rw [iterate_succ_apply, hstep]
    exact hJ.2.2 hz
  refine ⟨G, hG0, ⟨hG, ?_⟩, he⟩
  intro z hz w hw h
  exact (he hz).symm.trans ((congrArg ((f c)^[i + 1]) h).trans (he hw))

private theorem one_effective {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    (hc : c ≠ 0) (hr : IsScale U r) : (fun _ => 1) ∈ effectiveTimes c U r :=
  ⟨1, zero_lt_one, (show Tendsto (fun n => ENNReal.ofReal (r n)) (freeFilter U) (𝓝 0) by
    simpa using ENNReal.tendsto_ofReal hr.2).eventually_le_const (b_positive hc 1)
      |>.mono (fun n hn => by
        change ENNReal.ofReal (1 * r n) ≤ b c 1
        rwa [one_mul])⟩

private theorem b_ratio_tendsto_zero_of_not_effective {c : ℂ}
    {U : FreeUltrafilter} {r : ℕ → ℝ} {i : ℕ → ℕ}
    (hr : IsScale U r) (hi : i ∉ effectiveTimes c U r) :
    Tendsto (fun n => b c (i n) / ENNReal.ofReal (r n)) (freeFilter U) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => (not_lt_of_ge bot_le ha).elim, ?_⟩
  intro a ha
  have hd : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ a := by
    by_cases h : a = ⊤
    · exact ⟨1, zero_lt_one, h.symm ▸ le_top⟩
    · exact ⟨a.toReal, ENNReal.toReal_pos ha.ne' h, (ENNReal.ofReal_toReal h).le⟩
  obtain ⟨δ, hδ, hda⟩ := hd
  have he : ∀ᶠ n in U.1, ¬ ENNReal.ofReal (δ * r n) ≤ b c (i n) :=
    Ultrafilter.eventually_not.2 fun H => hi ⟨δ, hδ, H⟩
  filter_upwards [he] with n hn
  apply (lt_of_lt_of_le · hda)
  rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr (hr.1 n)))
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hδ.le]
  exact lt_of_not_ge hn

private theorem b_succ_min (c : ℂ) (i : ℕ) :
    b c (i + 1) = min (ENNReal.ofReal ‖a c (i + 1)‖) (b c i) := by
  have hI : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold b
  rw [hI, Finset.inf_insert]

/-- A drop from an effective lag to an ineffective successor is necessarily
a new singular orbit record, whose preceding point escapes to the left. -/
private theorem last_available_lag {c : ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {q : ℕ → ℕ} (P : ℕ → ℕ → Prop)
    (hc : c ≠ 0) (hr : IsScale U r)
    (hq : ∀ᶠ n in freeFilter U, 1 ≤ q n)
    (hP : ∀ i ∈ effectiveTimes c U r, (∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ q n) →
      ∀ᶠ n in freeFilter U, P n (i n))
    (hsucc : ∀ i ∈ effectiveTimes c U r,
      (∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n < q n ∧ P n (i n)) →
      ∀ᶠ n in freeFilter U, P n (i n + 1))
    (hn : ∀ᶠ n in freeFilter U, ¬ P n (q n)) :
    ∃ i : ℕ → ℕ, (∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n < q n ∧ P n (i n)) ∧
      Tendsto (fun n => b c (i n) / ENNReal.ofReal (r n)) (freeFilter U) (𝓝 0) := by
  classical
  let S (n : ℕ) := insert 0 ((Finset.range (q n + 1)).filter (fun i => 1 ≤ i ∧ P n i))
  have hS (n : ℕ) : (S n).Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let i (n : ℕ) := (S n).max' (hS n)
  have hmem (n : ℕ) : i n = 0 ∨ i n ≤ q n ∧ 1 ≤ i n ∧ P n (i n) := by
    have h := Finset.max'_mem (S n) (hS n)
    simpa only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] using h
  have hmax (n k : ℕ) (hk : 1 ≤ k) (hkq : k ≤ q n) (hp : P n k) : k ≤ i n :=
    Finset.le_max' (S n) k (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk, hp⟩))
  have h1 := hP (fun _ => 1) (one_effective hc hr) (hq.mono fun _ h => ⟨le_rfl, h⟩)
  have hav : ∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n < q n ∧ P n (i n) := by
    filter_upwards [hq, h1, hn] with n hqn hPn hnone
    have hi := hmax n 1 le_rfl hqn hPn
    rcases hmem n with he | ⟨hle, _, hp⟩
    · omega
    exact ⟨hi, lt_of_le_of_ne hle (fun h => hnone (h ▸ hp)), hp⟩
  refine ⟨i, hav, b_ratio_tendsto_zero_of_not_effective hr ?_⟩
  intro he
  have hnext := hsucc i he hav
  have hfalse : ∀ᶠ n in freeFilter U, False := by
    filter_upwards [hav, hnext] with n hn hp
    have := hmax n (i n + 1) (by omega) (by omega) hp
    omega
  let : NeBot (freeFilter U) := U.1.neBot
  exact hfalse.exists.choose_spec

/-- A uniform lower bound on the real parts in the continuation domains
keeps the preceding singular value outside them at an abrupt new record. -/
private theorem continue_through_transition {c x : ℂ} {Γ V : Set ℂ} {q m i : ℕ} {K : ℝ}
    {χq φq χi φi χV φV J G : ℂ → ℂ}
    (had : PuzzleAdmissible c Γ x q m) (hi : i ≤ q)
    (hsc : IsSimplyConnected V) (hy : lagPoint c x q 0 ∈ V)
    (hsub : V ⊆ lagPiece c Γ x q m 0)
    (hχq : IsLagRiemannPair c Γ x q m q χq φq)
    (hχi : IsLagRiemannPair c Γ x q m i χi φi)
    (hχV : BiholomorphicPair unitDisk V χV φV) (hχV0 : χV 0 = lagPoint c x q 0)
    (hJ : IsMarkedInverse c i V (lagPoint c x q 0) (lagPoint c x q i) J)
    (hG0 : G 0 = 0)
    (hG : HolomorphicOn (disk 0 (Real.tanh (K / 2))) G)
    (hmG : MapsTo G (disk 0 (Real.tanh (K / 2))) unitDisk)
    (hrG : RightInvOn G (lagTransition c q i χq φi) (disk 0 (Real.tanh (K / 2)))) :
    ∃ H, IsMarkedInverse c q (hyperbolicBall V (lagPoint c x q 0) (ENNReal.ofReal K))
      (lagPoint c x q 0) (lagPoint c x q q) H := by
  let L := φi ∘ J
  let s := Real.tanh (K / 2)
  let S := hyperbolicBall V (lagPoint c x q 0) (ENNReal.ofReal K)
  have hS := hyperbolicBall_open_subset (K := K) hsc hy hχV hχV0
  have h0 : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hmap := inverse_mapsTo_lagPiece hi hsc hy hsub hJ
  have hL0 : L (lagPoint c x q 0) = 0 := by
    change φi (J (lagPoint c x q 0)) = 0
    rw [hJ.1, ← hχi.2]
    exact hχi.1.2.2.2.2.1 h0
  have hL : HolomorphicOn V L := ⟨hχV.2.1.1,
    fun z hz => (hχi.1.2.1.2 _ (hmap hz)).comp z (hJ.2.1.1.2 z hz)⟩
  have hmL : MapsTo L V unitDisk := hχi.1.2.2.2.1.comp hmap
  have hLs : MapsTo L S (disk 0 s) := by
    intro z hz
    change z ∈ hyperbolicBall V (lagPoint c x q 0) (ENNReal.ofReal K) at hz
    rw [hyperbolicBall_eq_riemann_image hsc hy hχV hχV0] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    have hn : ‖(L ∘ χV) w‖ ≤ ‖w‖ :=
      Schwarz.norm_le_norm (L ∘ χV)
        ⟨isOpen_ball, fun z hz => (hL.2 _ (hχV.2.2.1 hz)).comp z (hχV.1.2 z hz)⟩
        (hmL.comp hχV.2.2.1) (by simpa only [comp_apply, hχV0] using hL0)
        w (ball_subset_ball (Real.tanh_lt_one _).le hw)
    exact mem_ball_zero_iff.mpr (hn.trans_lt (mem_ball_zero_iff.mp hw))
  let H := χq ∘ G ∘ L
  have hH : HolomorphicOn S H := ⟨hS.1, fun z hz =>
    (hχq.1.1.2 _ (hmG (hLs hz))).comp z
      ((hG.2 _ (hLs hz)).comp z (hL.2 z (hS.2 hz)))⟩
  have hH0 : H (lagPoint c x q 0) = lagPoint c x q q := by
    simp only [H, comp_apply, hL0, hG0, hχq.2]
  have hforward : MapsTo ((f c)^[q - i]) (lagPiece c Γ x q m q) (lagPiece c Γ x q m i) := by
    have hd := had q le_rfl
    rw [show m + q = m + i + (q - i) by omega] at hd
    simpa only [lagPiece, Specs.YeChenExp.CPuzzleDef.lagPiece, iterate_mark (c := c) (x := x) hi (le_rfl : q ≤ q),
      show m + i + (q - i) = m + q by omega] using puzzlePiece_mapsTo hd
  have hr : EqOn ((f c)^[q] ∘ H) id S := by
    intro z hz
    have hq_mem := hχq.1.2.2.1 (hmG (hLs hz))
    have he : (f c)^[q - i] (H z) = J z :=
      hχi.1.2.2.2.2.2.injOn (hforward hq_mem) (hmap (hS.2 hz)) (hrG (hLs hz))
    change (f c)^[q] (H z) = z
    rw [show q = i + (q - i) by omega, iterate_add_apply, he]
    exact hJ.2.2 (hS.2 hz)
  refine ⟨H, hH0, ⟨hH, ?_⟩, hr⟩
  intro a ha b hb he
  exact (hr ha).symm.trans ((congrArg ((f c)^[q]) he).trans (hr hb))

private theorem transition_holomorphic {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ}
    {χq φq χi φi : ℂ → ℂ} (had : PuzzleAdmissible c Γ x q m) (hi : i ≤ q)
    (hχq : IsLagRiemannPair c Γ x q m q χq φq)
    (hχi : IsLagRiemannPair c Γ x q m i χi φi) :
    HolomorphicOn unitDisk (lagTransition c q i χq φi) := by
  refine ⟨isOpen_ball, fun z hz => ?_⟩
  have hd := had q le_rfl
  rw [show m + q = m + i + (q - i) by omega] at hd
  have hforward : MapsTo ((f c)^[q - i]) (lagPiece c Γ x q m q) (lagPiece c Γ x q m i) := by
    simpa only [lagPiece, Specs.YeChenExp.CPuzzleDef.lagPiece, iterate_mark (c := c) (x := x) hi (le_rfl : q ≤ q),
      show m + i + (q - i) = m + q by omega] using puzzlePiece_mapsTo hd
  exact (hχi.1.2.1.2 _ (hforward (hχq.1.2.2.1 hz))).comp z
    ((hasDerivAt_iterate c (q - i) (χq z)).differentiableAt.comp z (hχq.1.1.2 z hz))

private theorem choose_eventually {α β : Type*} [Nonempty β] {l : Filter α}
    {P : α → β → Prop} (h : ∀ᶠ n in l, ∃ v, P n v) :
    ∃ v : α → β, ∀ᶠ n in l, P n (v n) := by
  classical
  let v (n : α) := if h : ∃ w, P n w then h.choose else Classical.choice inferInstance
  exact ⟨v, h.mono fun n hn => by simpa only [v, dite_eq_left hn] using hn.choose_spec⟩

private theorem continuation_from_width_ratio {c : ℂ} {Γ : Set ℂ} {U : FreeUltrafilter}
    {x : ℕ → ℂ} {q m i : ℕ → ℕ} {relative : Bool} {V : ℕ → Set ℂ} {K : ℝ}
    (hΓ : PuzzleBoundary c Γ) (hK : 0 < K)
    (had : ∀ᶠ n in freeFilter U, PuzzleAdmissible c Γ (x n) (q n) (m n))
    (hi : ∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ q n)
    (hV : ∀ᶠ n in freeFilter U, IsOpen (V n) ∧ IsSimplyConnected (V n) ∧
      lagPoint c (x n) (q n) 0 ∈ V n ∧ V n ⊆ lagPiece c Γ (x n) (q n) (m n) 0)
    (hW : ∀ᶠ n in freeFilter U, 0 < terminalWidth relative c Γ (x n) (q n) (m n) (i n))
    (hJ : ∀ᶠ n in freeFilter U, ∃ J, IsMarkedInverse c (i n) (V n)
      (lagPoint c (x n) (q n) 0) (lagPoint c (x n) (q n) (i n)) J)
    (hRatio : Tendsto (fun n => terminalWidth relative c Γ (x n) (q n) (m n) (q n) /
      terminalWidth relative c Γ (x n) (q n) (m n) (i n)) (freeFilter U) (𝓝 1)) :
    ∀ᶠ n in freeFilter U, ∃ J, IsMarkedInverse c (q n)
      (hyperbolicBall (V n) (lagPoint c (x n) (q n) 0) (ENNReal.ofReal K))
        (lagPoint c (x n) (q n) 0) (lagPoint c (x n) (q n) (q n)) J := by
  let l := freeFilter U
  let s := Real.tanh (K / 2)
  have hs : 0 < s := by
    dsimp [s]
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  have charts (j : ℕ → ℕ) (hj : ∀ᶠ n in l, j n ≤ q n) :
      ∃ χ φ : ℕ → ℂ → ℂ, ∀ᶠ n in l, IsLagRiemannPair c Γ (x n) (q n) (m n) (j n) (χ n) (φ n) := by
    have he : ∀ᶠ n in l, ∃ p : (ℂ → ℂ) × (ℂ → ℂ),
        IsLagRiemannPair c Γ (x n) (q n) (m n) (j n) p.1 p.2 := by
      filter_upwards [had, hj] with n hn h
      obtain ⟨χ, φ, hpair⟩ := exists_marked_chart hΓ hn h
      exact ⟨⟨χ, φ⟩, hpair⟩
    obtain ⟨p, hp⟩ := choose_eventually he
    exact ⟨fun n => (p n).1, fun n => (p n).2, hp⟩
  obtain ⟨χq, φq, hχq⟩ := charts q (Eventually.of_forall fun _ => le_rfl)
  obtain ⟨χi, φi, hχi⟩ := charts i (hi.mono fun _ h => h.2)
  let P n := lagTransition c (q n) (i n) (χq n) (φi n)
  have hP : ∀ᶠ n in l, HolomorphicOn unitDisk (P n) ∧
      MapsTo (P n) unitDisk unitDisk ∧ P n 0 = 0 := by
    filter_upwards [had, hi, hχq, hχi] with n hadn hin hq hi
    exact ⟨transition_holomorphic hadn hin.2 hq hi,
      lagTransition_mapsTo c Γ (x n) (q n) (m n) (q n) (i n) _ _ _ _ hadn hin.2 le_rfl hq hi,
      lagTransition_zero c Γ (x n) (q n) (m n) (q n) (i n) _ _ _ _ hin.2 le_rfl hq hi⟩
  have hD := hRatio.congr' (by
    filter_upwards [had, hi, hχq, hχi, hW] with n hadn hin hq hi hw
    exact (lagTransition_deriv_ratio hΓ hadn hin.1 hin.2 le_rfl hq hi hw).symm)
  have hG := near_rotation_inverse U P hP hD hs (Real.tanh_lt_one _)
  filter_upwards [had, hi, hχq, hχi, hV, hJ, hG] with n hadn hin hq hi hVn hJn hGn
  obtain ⟨hopen, hsc, hy, hsub⟩ := hVn
  have hproper : V n ≠ univ := fun h =>
    (puzzlePiece_domain hΓ (hadn 0 (Nat.zero_le _))).2.2 (univ_subset_iff.mp (h ▸ hsub))
  obtain ⟨χV, φV, hχV, hχV0, _⟩ := exists_riemann_chart hopen hsc hproper hy
  obtain ⟨J, hJ⟩ := hJn
  obtain ⟨G, hG0, hG, hmG, hrG⟩ := hGn
  exact continue_through_transition hadn hin.2 hsc hy hsub hq hi hχV hχV0 hJ hG0 hG hmG hrG

private theorem continue_of_tail_stable {c : ℂ} {Γ : Set ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {x : ℕ → ℂ} {q m : ℕ → ℕ} {relative : Bool} {V : ℕ → Set ℂ}
    {K : ℝ} (hΓ : PuzzleBoundary c Γ) (hr : IsScale U r) (hK : 0 < K)
    (had : ∀ᶠ n in freeFilter U, 1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) (m n))
    (hV : ∀ᶠ n in freeFilter U, IsOpen (V n) ∧ IsSimplyConnected (V n) ∧
      lagPoint c (x n) (q n) 0 ∈ V n ∧ V n ⊆ lagPiece c Γ (x n) (q n) (m n) 0)
    (hW : ∀ i : ℕ → ℕ, (∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ q n) →
      ∀ᶠ n in freeFilter U, 0 < terminalWidth relative c Γ (x n) (q n) (m n) (i n))
    (hstable : WidthTailStable U c Γ relative x q m r) :
    let y n := lagPoint c (x n) (q n)
    let P n i := ∃ J, IsMarkedInverse c i (V n) (y n 0) (y n i) J
    (∀ i ∈ effectiveTimes c U r, (∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ q n) →
      ∀ᶠ n in freeFilter U, P n (i n)) →
    (∀ i ∈ effectiveTimes c U r, (∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n < q n ∧ P n (i n)) →
      ∀ᶠ n in freeFilter U, P n (i n + 1)) →
    ∀ᶠ n in freeFilter U, ∃ J, IsMarkedInverse c (q n)
      (hyperbolicBall (V n) (y n 0) (ENNReal.ofReal K)) (y n 0) (y n (q n)) J := by
  intro y P hJ hsucc
  rcases U.1.em (fun n => P n (q n)) with hv | hv
  · filter_upwards [hv, hV, had] with n h hVn hadn
    obtain ⟨J, hJn⟩ := h
    have hp : V n ≠ univ := fun h =>
      (puzzlePiece_domain hΓ (hadn.2 0 (Nat.zero_le _))).2.2
        (univ_subset_iff.mp (h ▸ hVn.2.2.2))
    exact ⟨J, continue_effective_inverse hVn.2.1 hVn.2.2.1 hp hJn⟩
  · obtain ⟨i, hi, hbi⟩ :=
      last_available_lag P hΓ.1 hr (had.mono fun _ h => h.1) hJ hsucc hv
    have hi' : ∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ q n :=
      hi.mono fun _ h => ⟨h.1, h.2.1.le⟩
    exact continuation_from_width_ratio hΓ hK (had.mono fun _ h => h.2) hi' hV
      (hW i hi') (hi.mono fun _ h => h.2.2) (hstable i hi' hbi)

open private ball_simplyConnected from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green

/-- Recenter the metric on the image of a smaller concentric chart disk. -/
private theorem chart_subdisk {V : Set ℂ} {χ ψ : ℂ → ℂ} {y : ℂ} {s : ℝ}
    (hχ : BiholomorphicPair unitDisk V χ ψ) (hχ0 : χ 0 = y)
    (hs : 0 < s) (hs₁ : s < 1) :
    let V' := χ '' disk 0 s
    IsOpen V' ∧ IsSimplyConnected V' ∧ y ∈ V' ∧ V' ⊆ V ∧
      ∀ {t : ℝ}, 0 < t → t < s →
        hyperbolicBall V' y (ENNReal.ofReal (2 * Real.artanh (t / s))) = χ '' disk 0 t := by
  intro V'
  have hsub : disk 0 s ⊆ unitDisk := ball_subset_ball hs₁.le
  have hV' : V' ⊆ V := (image_subset_iff.mpr (hχ.2.2.1.mono_left hsub))
  have ho : IsOpen V' := by
    change IsOpen (χ '' disk 0 s)
    rw [chart_image_ball hχ hs₁.le]
    have hc : ContinuousOn ψ V := fun z hz => (hχ.2.1.2 z hz).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage hχ.2.1.1 isOpen_ball
  have hpair : BiholomorphicPair (disk 0 s) V' χ ψ := by
    refine ⟨⟨isOpen_ball, fun z hz => hχ.1.2 z (hsub hz)⟩,
      ⟨ho, fun z hz => hχ.2.1.2 z (hV' hz)⟩, fun z hz => mem_image_of_mem χ hz,
      ?_, fun z hz => hχ.2.2.2.2.1 (hsub hz), fun z hz => hχ.2.2.2.2.2 (hV' hz)⟩
    rintro _ ⟨w, hw, rfl⟩
    simpa only [hχ.2.2.2.2.1 (hsub hw)] using hw
  let hHome := PlanarEquivalences.biholomorphicPairHomeomorph hpair
  have hsc : IsSimplyConnected V' :=
    hHome.toHomotopyEquiv.simplyConnectedSpace_iff.mp (ball_simplyConnected 0 hs)
  have hy : y ∈ V' := hχ0 ▸ mem_image_of_mem χ (mem_ball_self hs)
  refine ⟨ho, hsc, hy, hV', ?_⟩
  intro t ht hts
  have hp := ClassicalDomains.biholomorphicPair_comp
    (ClassicalDomains.biholomorphicPair_symm (ClassicalDomains.disk_biholomorphicPair 0 s hs)) hpair
  have hDisk : D12Complex.unitDisk = unitDisk := by
    ext z
    change ‖z‖ < 1 ↔ z ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball, dist_zero_right]
  rw [hDisk] at hp
  have hscale : (fun w : ℂ => 0 + (s : ℂ) * w) = fun w => (s : ℂ) * w := by simp
  rw [hscale] at hp
  have hcenter : (χ ∘ (fun w : ℂ => (s : ℂ) * w)) 0 = y := by simpa using hχ0
  have hratio : t / s ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [div_pos ht hs], (div_lt_one hs).2 hts⟩
  rw [hyperbolicBall_eq_riemann_image hsc hy hp hcenter,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.tanh_artanh hratio]
  change (fun w : ℂ => χ ((s : ℂ) * w)) '' disk 0 (t / s) = χ '' disk 0 t
  rw [← image_image χ (fun w : ℂ => (s : ℂ) * w) (disk 0 (t / s))]
  apply congrArg (fun D : Set ℂ => χ '' D)
  ext w
  simp only [Specs.YeChenExp.Base.disk, mem_image, mem_ball, dist_zero_right]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    rw [lt_div_iff₀ hs] at hz
    simpa only [mul_comm] using hz
  · intro hw
    have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    refine ⟨w / (s : ℂ), ?_, by field_simp⟩
    simpa only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] using
      (div_lt_div_iff_of_pos_right hs).2 hw


private theorem norm_f_le_of_dist_le {c z w : ℂ} {R : ℝ} (h : dist z w ≤ R) :
    ‖f c z‖ ≤ Real.exp R * ‖f c w‖ := by
  have hre : z.re - w.re ≤ R := by
    have hh := (le_abs_self (z - w).re).trans (Complex.abs_re_le_norm (z - w))
    rw [Complex.sub_re, ← dist_eq_norm] at hh
    exact hh.trans h
  change ‖c * Complex.exp z‖ ≤ Real.exp R * ‖c * Complex.exp w‖
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, ← mul_left_comm,
    ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg c)

/-- If effectiveness is lost at a successor, the new orbit modulus is
smaller than any fixed multiple of the original scale. -/
private theorem abrupt_successor_bound {c : ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {i : ℕ → ℕ} (hr : IsScale U r)
    (hi : i ∈ effectiveTimes c U r)
    (hn : (fun n => i n + 1) ∉ effectiveTimes c U r) :
    ∀ A : ℝ, 0 < A → ∀ᶠ n in freeFilter U, ‖a c (i n + 1)‖ < A * r n := by
  obtain ⟨δ, hδ, hmin⟩ := hi
  intro A hA
  let d := min δ A
  have hd : 0 < d := lt_min hδ hA
  have hfail : ∀ᶠ n in U.1, ¬ ENNReal.ofReal (d * r n) ≤ b c (i n + 1) :=
    Ultrafilter.eventually_not.2 (fun h => hn ⟨d, hd, h⟩)
  filter_upwards [hmin, hfail] with n hm hf
  have hdm : ENNReal.ofReal (d * r n) ≤ b c (i n) :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left δ A) (hr.1 n).le)).trans hm
  rw [b_succ_min, le_min_iff] at hf
  have hl := lt_of_not_ge fun h => hf ⟨h, hdm⟩
  exact ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hd (hr.1 n))).mp hl).trans_le
    (mul_le_mul_of_nonneg_right (min_le_right δ A) (hr.1 n).le)

/-- A branch through zero agrees with the half-plane inverse. If its image
contains a disk larger than the next image of the terminal disk, that
source disk traps the next iterate. -/
private theorem inverse_zero_forces_trapping {c : ℂ} (hc : c ≠ 0)
    {i : ℕ} {R M η : ℝ} (hR : 0 < R) (hM : 0 < M) (hη : 0 < η)
    {V : Set ℂ} {y z : ℂ} {J : ℂ → ℂ}
    (hsc : IsSimplyConnected V) (hy : y ∈ V) (hJ : IsMarkedInverse c i V y z J)
    (hV : V ⊆ returnHalfPlane c M)
    (hb : ENNReal.ofReal M ≤ b c i)
    (haV : a c i ∈ V) (hJzero : J (a c i) = 0)
    (hDisc : disk (a c i) R ⊆ returnHalfPlane c M)
    (hrad : ∀ g : ℂ → ℂ, UnivalentOn (disk (a c i) R) g →
      g (a c i) = 0 → g y = z → η < R * ‖deriv g (a c i)‖ / 4)
    (hsmall : Real.exp R * ‖a c (i + 1)‖ < η) :
    ∃ w : ℂ, Specs.YeChenExp.Exp.Attracting c (i + 1) w := by
  have hb' : ENNReal.ofReal M ≤ Specs.YeChenExp.Exp.b c (i + 1 - 1) := by
    rw [Nat.add_sub_cancel]
    exact hb
  have hBase : (Specs.YeChenExp.Exp.f c)^[i + 1 - 1] 0 = a c i := by
    rw [Nat.add_sub_cancel]
    rfl
  obtain ⟨g, hg, _, _⟩ := exists_halfPlaneInverse hc hM (Nat.succ_pos i)
    hb' (hV haV) hBase
  have hg' : Specs.YeChenExp.MarkedLog.IsMarkedInverseBranch c (returnHalfPlane c M) i
      (a c i) 0 g := by simpa only [Nat.succ_sub_one] using hg
  have hright : EqOn ((f c)^[i] ∘ g) id V := hg'.2.2.2.mono hV
  have hcJ : ContinuousOn J V := fun p hp =>
    (hJ.2.1.1.2 p hp).continuousAt.continuousWithinAt
  have hcg : ContinuousOn g V := fun p hp =>
    (hg'.2.2.1.1.2 p (hV hp)).continuousAt.continuousWithinAt
  have heq := MarkedLog.iterate_lifts_eqOn hc i hsc.isPathConnected.isConnected.isPreconnected
    haV hcJ hcg (fun p hp => (hJ.2.2 hp).trans (hright hp).symm)
    (hJzero.trans hg'.2.1.symm)
  have hgy : g y = z := (heq hy).symm.trans hJ.1
  have hu : UnivalentOn (disk (a c i) R) g :=
    ⟨⟨isOpen_ball, fun w hw => hg'.2.2.1.1.2 w (hDisc hw)⟩, hg'.2.2.1.2.mono hDisc⟩
  have hd := hrad g hu hg'.2.1 hgy
  have hq := quarter g (a c i) R hR hu
  rw [hg'.2.1] at hq
  have htrap : MapsTo ((f c)^[i + 1]) (closedBall 0 η) (ball 0 η) := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := hq (mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hp).trans_lt hd))
    have he : (f c)^[i] (g w) = w := hg'.2.2.2 (hDisc hw)
    have horbit : f c (a c i) = a c (i + 1) := (iterate_succ_apply' (f c) i 0).symm
    rw [iterate_succ_apply', he, mem_ball_zero_iff]
    have hle := norm_f_le_of_dist_le (c := c) (mem_ball.mp hw).le
    rw [horbit] at hle
    exact hle.trans_lt hsmall
  obtain ⟨w, _, hw⟩ := attracting_of_mapsTo_closedBall
    (c := ⟨c, hc⟩) (Nat.succ_pos i) hη htrap
  exact ⟨w, hw⟩

/-- A uniform bound on the distance to the terminal mark allows extension
across an ineffective successor by excluding a zero of the current branch. -/
private theorem extend_effective_lag_on_bounded_disk
    {c : ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {q : ℕ → ℕ} {x : ℕ → ℂ} {V : ℕ → Set ℂ}
    (hreg : Specs.YeChenExp.MRegime.MRegime c μ) (hr : IsScale U r)
    {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) :
    let y n := lagPoint c (x n) (q n)
    let P n i := ∃ J, IsMarkedInverse c i (V n) (y n 0) (y n i) J
    (∀ᶠ n in freeFilter U, IsSimplyConnected (V n) ∧ y n 0 ∈ V n ∧
      ∀ z ∈ V n, dist z (y n 0) ≤ L) →
    (∀ᶠ n in freeFilter U, ∀ i ∈ Finset.Ico 1 (q n), κ * r n ≤ ‖y n i‖) →
    (∀ j ∈ effectiveTimes c U r, (∀ᶠ n in freeFilter U, 1 ≤ j n ∧ j n ≤ q n) →
      ∀ᶠ n in freeFilter U, P n (j n)) →
    ∀ i ∈ effectiveTimes c U r,
      (∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n < q n ∧ P n (i n)) →
      ∀ᶠ n in freeFilter U, P n (i n + 1) := by
  intro y P hV hmarks hP i he hi
  by_cases hnext : (fun n => i n + 1) ∈ effectiveTimes c U r
  · exact hP _ hnext (hi.mono fun _ hn => ⟨by omega, by omega⟩)
  have hc : c ≠ 0 := hreg.1.1
  obtain ⟨δ, hδ, hb⟩ := he
  let R := 4 * L + 2
  have hR : 0 < R := by dsimp [R]; linarith
  obtain ⟨_, B, _, hB, hKoebe⟩ := koebe_twoPoint (1 / 2) (by norm_num) (by norm_num)
  let radiusFactor := κ / (8 * B)
  have hradiusFactor : 0 < radiusFactor := div_pos hκ (mul_pos (by norm_num) hB)
  have hsmall := abrupt_successor_bound hr ⟨δ, hδ, hb⟩ hnext
    (min δ radiusFactor / Real.exp R) (div_pos (lt_min hδ hradiusFactor) (Real.exp_pos R))
  filter_upwards [hV, hmarks, hi, hb, hsmall] with n hv hmark hn hbn hsn
  obtain ⟨J, hJ⟩ := hn.2.2
  have hmarkNext : f c (y n (i n + 1)) = y n (i n) := by
    have hm := iterate_mark (c := c) (x := x n) (q := q n)
      (show i n ≤ i n + 1 by omega) (show i n + 1 ≤ q n by have := hn.2.1; omega)
    simpa only [Nat.add_sub_cancel_left, iterate_one] using hm
  apply extend_marked_inverse hc hv.1 hv.2.1 hJ hmarkNext
  intro w hw hw0
  have hwa : a c (i n) = w := by
    have hh := hJ.2.2 hw
    change (f c)^[i n] (J w) = w at hh
    rwa [hw0] at hh
  subst w
  let A := a c (i n)
  have hyDist : dist (y n 0) A ≤ R / 2 := by
    rw [dist_comm]
    have hh := hv.2.2 _ hw
    dsimp [A, R]
    linarith
  have hsn' : Real.exp R * ‖a c (i n + 1)‖ < min δ radiusFactor * r n := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (Real.exp_pos R)] at hsn
    simpa only [mul_comm (Real.exp R)] using hsn
  have hH : ∀ z : ℂ, dist z A ≤ R → z ∈ returnHalfPlane c (δ * r n) := by
    intro z hz
    apply (mem_returnHalfPlane_iff hc (mul_pos hδ (hr.1 n))).2
    have horbit : f c A = a c (i n + 1) := (iterate_succ_apply' (f c) (i n) 0).symm
    exact (norm_f_le_of_dist_le (c := c) hz).trans_lt (by
      rw [horbit]
      exact hsn'.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (hr.1 n).le))
  have hVH : V n ⊆ returnHalfPlane c (δ * r n) := by
    intro z hz
    apply hH
    have hz' := hv.2.2 z hz
    have hh := dist_triangle z (y n 0) A
    have hA := hv.2.2 A hw
    rw [dist_comm A] at hA
    dsimp [R]
    linarith
  have hrad (g : ℂ → ℂ) (hg : UnivalentOn (disk A R) g)
      (hg0 : g A = 0) (hgy : g (y n 0) = y n (i n)) :
      radiusFactor * r n < R * ‖deriv g A‖ / 4 := by
    have hmark' := hmark (i n) (Finset.mem_Ico.mpr ⟨hn.1, hn.2.1⟩)
    have hzne : y n (i n) ≠ 0 := norm_pos_iff.mp ((mul_pos hκ (hr.1 n)).trans_le hmark')
    have hne : A ≠ y n 0 := by
      intro h
      exact hzne (hgy.symm.trans (h ▸ hg0))
    have hq := (hKoebe g A R hR hg A
      (mem_closedBall_self (mul_nonneg (by norm_num) hR.le)) (y n 0)
      (mem_closedBall.mpr (by linarith : dist (y n 0) A ≤ 1 / 2 * R))).2 hne
    rw [hgy, hg0, sub_zero, norm_div] at hq
    have hh := (div_le_iff₀ (norm_sub_pos_iff.mpr hne.symm)).1 hq.2
    have hdist : ‖y n 0 - A‖ ≤ R := by
      rw [← dist_eq_norm]
      linarith
    have hκr := hmark'.trans (hh.trans
      (mul_le_mul_of_nonneg_left hdist (mul_nonneg hB.le (norm_nonneg _))))
    have hη : radiusFactor * r n ≤ R * ‖deriv g A‖ / 8 := by
      dsimp [radiusFactor]
      rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < 8 * B by positivity)]
      nlinarith
    have hpos : 0 < R * ‖deriv g A‖ := by
      linarith [mul_pos hradiusFactor (hr.1 n)]
    linarith
  obtain ⟨p, hp⟩ := inverse_zero_forces_trapping hc hR (mul_pos hδ (hr.1 n))
    (mul_pos hradiusFactor (hr.1 n)) hv.1 hv.2.1 hJ hVH hbn hw hw0
    (fun z hz => hH z (mem_ball.mp hz).le) hrad
    (hsn'.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (hr.1 n).le))
  exact (not_lt_of_ge (hreg.1.2.2.1 _ _ hp.1).2.le) hp.2

open Specs.YeChenExp.M162EscapingAdditive (continuation_escaping_additive_tail_type)

/-- The escaping additive case, proved from the standing dynamics and the
fixed-history width and branch hypotheses. -/
theorem continuation_escaping_additive_tail_conditional :
    continuation_escaping_additive_tail_type := by
  intro c μ Γ U r e x q m V hreg hΓ hr l y u W had M κ C hM hκ hC
    hheight hV hAdd hJ _hNoReturn _hEscape _hBound hstable hW K hK
  let t := Real.tanh (K / 2)
  have ht : 0 < t := by
    dsimp [t]
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  have ht₁ : t < 1 := Real.tanh_lt_one _
  let s := (t + 1) / 2
  have hts : t < s := by dsimp [s]; linarith
  have hs := ht.trans hts
  have hs₁ : s < 1 := by dsimp [s]; linarith
  let K' := 2 * Real.artanh (t / s)
  have hK' : 0 < K' := mul_pos (by norm_num)
    (Real.artanh_pos ⟨div_pos ht hs, (div_lt_one hs).2 hts⟩)
  obtain ⟨B, hB, hb⟩ := additive_target_bound hs.le hs₁
  have hcharts : ∀ᶠ n in freeFilter U, ∃ p : (ℂ → ℂ) × (ℂ → ℂ),
      BiholomorphicPair unitDisk (V n) p.1 p.2 ∧ p.1 0 = y n 0 ∧
        ‖deriv p.1 0‖ = conformalRadius (V n) (y n 0) := by
    filter_upwards [hV, had] with n hVn hn
    have hp : V n ≠ univ := fun h =>
      (puzzlePiece_domain hΓ (hn.2 0 (Nat.zero_le _))).2.2
        (univ_subset_iff.mp (h ▸ hVn.2.2.2))
    obtain ⟨χ, ψ, hp, hχ, hρ⟩ := exists_riemann_chart hVn.1 hVn.2.1 hp hVn.2.2.1
    exact ⟨⟨χ, ψ⟩, hp, hχ, hρ⟩
  obtain ⟨p, hp⟩ := choose_eventually hcharts
  let V' n := (p n).1 '' disk 0 s
  have hV' : ∀ᶠ n in freeFilter U, IsOpen (V' n) ∧ IsSimplyConnected (V' n) ∧
      y n 0 ∈ V' n ∧ V' n ⊆ lagPiece c Γ (x n) (q n) (m n) 0 := by
    filter_upwards [hp, hV] with n hpn hVn
    obtain ⟨ho, hsc, hy, hsub, _⟩ := chart_subdisk hpn.1 hpn.2.1 hs hs₁
    exact ⟨ho, hsc, hy, hsub.trans hVn.2.2.2⟩
  have hdist : ∀ᶠ n in freeFilter U, IsSimplyConnected (V' n) ∧
      y n 0 ∈ V' n ∧ ∀ z ∈ V' n, dist z (y n 0) ≤ B * C := by
    filter_upwards [hp, hV', hAdd] with n hpn hVn hbn
    refine ⟨hVn.2.1, hVn.2.2.1, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hd := hb hpn.1 w hw
    rw [hpn.2.1, hpn.2.2] at hd
    change ‖(p n).1 w - y n 0‖ ≤ B * Specs.YeChenExp.Geometry.conformalRadius (V n) (y n 0) at hd
    rw [← hbn.2.1] at hd
    rw [dist_eq_norm]
    exact hd.trans (mul_le_mul_of_nonneg_left hbn.2.2 hB.le)
  have hJ' (i : ℕ → ℕ) (he : i ∈ effectiveTimes c U r)
      (hi : ∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ q n) :
      ∀ᶠ n in freeFilter U, ∃ J, IsMarkedInverse c (i n) (V' n) (y n 0) (y n (i n)) J := by
    filter_upwards [hp, hV', hJ i he hi] with n hpn hVn hJn
    obtain ⟨J, hJn⟩ := hJn
    exact ⟨J, inverse_restrict hJn (chart_subdisk hpn.1 hpn.2.1 hs hs₁).2.2.2.1 hVn.1⟩
  have hsucc := extend_effective_lag_on_bounded_disk hreg hr hκ (mul_pos hB hC)
    hdist (hheight.mono fun _ h => h.2) hJ'
  have hh := continue_of_tail_stable hΓ hr hK' had hV' hW hstable hJ' hsucc
  filter_upwards [hp, hV, hh] with n hpn hVn hJn
  have heq := (chart_subdisk hpn.1 hpn.2.1 hs hs₁).2.2.2.2 ht hts
  change ∃ J, IsMarkedInverse c (q n) (hyperbolicBall (V n) (y n 0) (ENNReal.ofReal K))
    (y n 0) (y n (q n)) J
  change ∃ J, IsMarkedInverse c (q n) (hyperbolicBall (V' n) (y n 0) (ENNReal.ofReal K'))
    (y n 0) (y n (q n)) J at hJn
  rw [hyperbolicBall_eq_riemann_image hVn.2.1 hVn.2.2.1 hpn.1 hpn.2.1]
  rwa [heq] at hJn

end YeChenExp

theorem _root_.«YeChenExp».«continuation_escaping_additive_tail» : _root_.«Specs».«YeChenExp».«M162EscapingAdditive».«continuation_escaping_additive_tail_type» :=
  @_root_.«YeChenExp».«continuation_escaping_additive_tail_conditional»
