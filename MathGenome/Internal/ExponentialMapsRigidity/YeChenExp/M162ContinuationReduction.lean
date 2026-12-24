import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M162ContinuationReduction
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M161
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeight
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MLogDeriv
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MarkedLog
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.ClassicalDomains
import Mathlib.Topology.Instances.EReal.Lemmas
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M161
noncomputable section

open Filter Set Function D12Complex Metric
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.Limits (FreeUltrafilter freeFilter)
open Specs.YeChenExp.Scales (IsScale effectiveTimes)
open Specs.YeChenExp.M162
open Specs.YeChenExp.CInverse (IsLagInverse)
open Specs.YeChenExp.MWidthTail (WidthTailStable IsWidthDropReturn terminalWidth)
open Specs.YeChenExp.M161 (width_drop_return_type)
open Specs.YeChenExp.M162ContinuationReduction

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

private theorem marked_inverse_deriv_mul {c : ℂ} {i : ℕ} {V : Set ℂ} {y₀ yᵢ : ℂ}
    {J : ℂ → ℂ} (hy : y₀ ∈ V) (hJ : IsMarkedInverse c i V y₀ yᵢ J) :
    deriv ((f c)^[i]) yᵢ * deriv J y₀ = 1 := by
  have hEq : ((f c)^[i] ∘ J) =ᶠ[𝓝 y₀] id :=
    mem_of_superset (hJ.2.1.1.1.mem_nhds hy) fun _ hz => hJ.2.2 hz
  rw [← hJ.1, ← deriv_comp y₀ ((hasDerivAt_iterate c i (J y₀)).differentiableAt) (hJ.2.1.1.2 y₀ hy),
    hEq.deriv_eq, deriv_id]

private theorem radius_le_iterate_deriv {c x : ℂ} {Γ V : Set ℂ} {i q m : ℕ}
    {J : ℂ → ℂ} (hΓ : PuzzleBoundary c Γ) (had : PuzzleAdmissible c Γ x q m)
    (hi : i ≤ q) (hV : IsSimplyConnected V) (hy : lagPoint c x q 0 ∈ V)
    (hsub : V ⊆ lagPiece c Γ x q m 0)
    (hJ : IsMarkedInverse c i V (lagPoint c x q 0) (lagPoint c x q i) J) :
    conformalRadius V (lagPoint c x q 0) ≤
      ‖deriv ((f c)^[i]) (lagPoint c x q i)‖ * lagRadius c Γ x q m i := by
  have hproper : V ≠ univ := fun h =>
    (puzzlePiece_domain hΓ (had 0 (Nat.zero_le q))).2.2 (univ_subset_iff.mp (h ▸ hsub))
  have hcom := hV.isPathConnected.isConnected.isPreconnected.connectedComponentIn hy
  have hc := conformalRadius_comp_le
    (isRiemannComponent_of_domain hJ.2.1.1.1 hV hproper hy)
    (show IsRiemannComponent (lagPiece c Γ x q m i) (J (lagPoint c x q 0)) by
      rw [hJ.1]; exact markedPiece_component hΓ had hi)
    (by rw [hcom]; exact hJ.2.1.1)
    (by rw [hcom, hJ.1, markedPiece_eq_component hΓ had hi]
        exact inverse_mapsTo_lagPiece hi hV hy hsub hJ)
  rw [hJ.1] at hc
  have hd := congrArg norm (marked_inverse_deriv_mul hy hJ)
  rw [norm_mul, norm_one] at hd
  have hmul := mul_le_mul_of_nonneg_left hc
    (norm_nonneg (deriv ((f c)^[i]) (lagPoint c x q i)))
  rwa [← mul_assoc, hd, one_mul] at hmul

private theorem compose_lagInverse {c y₀ yᵢ : ℂ} {i : ℕ} {V U : Set ℂ}
    {τ L h : ℂ → ℂ} {d : ℝ} (hh : IsLagInverse c U i yᵢ τ d h)
    (hL : HolomorphicOn V L) (hmap : MapsTo L V (disk 0 d))
    (hL0 : L y₀ = 0) (hEq : EqOn (τ ∘ L) id V) :
    IsMarkedInverse c i V y₀ yᵢ (h ∘ L) := by
  have hright : EqOn ((f c)^[i] ∘ (h ∘ L)) id V := by
    intro z hz
    exact (hh.2.2.2.2 (hmap hz)).trans (hEq hz)
  refine ⟨by simpa only [comp_apply, hL0] using hh.2.1, ⟨⟨hL.1, ?_⟩, ?_⟩, hright⟩
  · exact fun z hz => (hh.2.2.1.1.2 _ (hmap hz)).comp z (hL.2 z hz)
  · intro a ha b hb he
    exact (hright ha).symm.trans ((congrArg ((f c)^[i]) he).trans (hright hb))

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

private theorem inverse_deriv_mul_chart {c y : ℂ} {i : ℕ} {U : Set ℂ}
    {τ h : ℂ → ℂ} {d : ℝ} (hh : IsLagInverse c U i y τ d h) :
    ‖deriv ((f c)^[i]) y‖ * ‖deriv h 0‖ = ‖deriv τ 0‖ := by
  have h0 : (0 : ℂ) ∈ disk 0 d := Metric.mem_ball_self hh.1
  have hEq : ((f c)^[i] ∘ h) =ᶠ[𝓝 (0 : ℂ)] τ :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds h0) fun _ hz => hh.2.2.2.2 hz
  rw [← norm_mul, ← hh.2.1, ← deriv_comp 0
    (hasDerivAt_iterate c i (h 0)).differentiableAt (hh.2.2.1.1.2 0 h0), hEq.deriv_eq]

private theorem width_lower_of_marked_inverse {c x : ℂ} {Γ V : Set ℂ} {i q m : ℕ}
    {J τ h : ℂ → ℂ} {W A d : ℝ}
    (hΓ : PuzzleBoundary c Γ) (had : PuzzleAdmissible c Γ x q m)
    (hi : i ≤ q) (hV : IsSimplyConnected V) (hy : lagPoint c x q 0 ∈ V)
    (hsub : V ⊆ lagPiece c Γ x q m 0)
    (hJ : IsMarkedInverse c i V (lagPoint c x q 0) (lagPoint c x q i) J)
    (hh : IsLagInverse c (lagPiece c Γ x q m i) i (lagPoint c x q i) τ d h)
    (hW : 0 < W) (hA : 0 < A) (hder : A * (lagRadius c Γ x q m i / W) ≤ ‖deriv h 0‖) :
    A * conformalRadius V (lagPoint c x q 0) ≤ ‖deriv τ 0‖ * W := by
  have hR := radius_le_iterate_deriv hΓ had hi hV hy hsub hJ
  have hD := inverse_deriv_mul_chart hh
  have hd' : A * lagRadius c Γ x q m i ≤ ‖deriv h 0‖ * W := by
    apply (div_le_iff₀ hW).mp
    rwa [mul_div_assoc]
  calc
    _ ≤ A * (‖deriv ((f c)^[i]) (lagPoint c x q i)‖ * lagRadius c Γ x q m i) :=
      mul_le_mul_of_nonneg_left hR hA.le
    _ = ‖deriv ((f c)^[i]) (lagPoint c x q i)‖ * (A * lagRadius c Γ x q m i) := by ring
    _ ≤ ‖deriv ((f c)^[i]) (lagPoint c x q i)‖ * (‖deriv h 0‖ * W) :=
      mul_le_mul_of_nonneg_left hd' (norm_nonneg _)
    _ = _ := by rw [← mul_assoc, hD]

private theorem width_ratio_limit {U : FreeUltrafilter} {W e : ℕ → ℝ} {γ : ℝ}
    (hb : ∀ᶠ n in freeFilter U, γ ≤ W n / e n) :
    ∃ L : EReal, (γ : EReal) ≤ L ∧
      Tendsto (fun n => ((W n / e n : ℝ) : EReal)) (freeFilter U) (𝓝 L) := by
  let F : ℕ → EReal := fun n => (W n / e n : ℝ)
  have hmem : Ici (γ : EReal) ∈ U.1.map F :=
    show (∀ᶠ n in freeFilter U, F n ∈ Ici (γ : EReal)) from
      hb.mono fun n hn => EReal.coe_le_coe_iff.mpr hn
  obtain ⟨L, hL, ht⟩ := (isClosed_Ici.isCompact : IsCompact (Ici (γ : EReal)))
    |>.ultrafilter_le_nhds' (U.1.map F) hmem
  exact ⟨L, hL, ht⟩

private theorem tailStable_of_no_width_drop (hreturn : width_drop_return_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter}
    {r e : ℕ → ℝ} {x : ℕ → ℂ} {q m : ℕ → ℕ} {relative : Bool}
    (hreg : Specs.YeChenExp.MRegime.MRegime c μ)
    (hΓ : PuzzleBoundary c Γ) (hr : Specs.YeChenExp.Scales.IsScale U r)
    (had : ∀ᶠ n in freeFilter U, 1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) (m n))
    {M κ C : ℝ} (hM : 0 ≤ M) (hκ : 0 < κ) (hC : 0 < C)
    (hheight : ∀ᶠ n in freeFilter U,
      (∀ i ∈ Finset.Ico 1 (q n), lagHeight c Γ (x n) (q n) (m n) i ≤ ENNReal.ofReal M) ∧
      (∀ i ∈ Finset.Ico 1 (q n), κ * r n ≤ ‖lagPoint c (x n) (q n) i‖) ∧
      0 < e n ∧ e n ≤ C)
    (hterminal : if relative then
      Tendsto (fun n => (lagHeight c Γ (x n) (q n) (m n) 0).toReal) (freeFilter U) atTop
      else ∀ᶠ n in freeFilter U, lagHeight c Γ (x n) (q n) (m n) 0 ≤ ENNReal.ofReal M)
    (hbig : Asymptotics.IsBigO (freeFilter U)
      (fun n => terminalWidth relative c Γ (x n) (q n) (m n) (q n)) e)
    {γ : ℝ} (hγ : 0 < γ)
    (hlower : ∀ i ∈ Specs.YeChenExp.Scales.effectiveTimes c U r,
      (∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ q n) →
      ∀ᶠ n in freeFilter U, γ ≤ terminalWidth relative c Γ (x n) (q n) (m n) (i n) / e n)
    (hnoret : ¬ ∃ D, IsWidthDropReturn U c Γ relative x q m e D) :
    WidthTailStable U c Γ relative x q m r := by
  by_contra h
  obtain ⟨D, hD, _⟩ := hreturn c μ Γ U r e x q m relative hreg hΓ hr had M κ C hM hκ hC
    hheight hterminal hbig ⟨γ, hγ, fun i hi hb => width_ratio_limit (hlower i hi hb)⟩ (Or.inr h)
  exact hnoret ⟨D, hD⟩

private theorem width_bigO_or_ratio_tends_top {U : FreeUltrafilter} {W e : ℕ → ℝ}
    (hW : ∀ᶠ n in freeFilter U, 0 ≤ W n) (he : ∀ᶠ n in freeFilter U, 0 < e n) :
    Asymptotics.IsBigO (freeFilter U) W e ∨
      Tendsto (fun n => W n / e n) (freeFilter U) atTop := by
  classical
  by_cases hb : Asymptotics.IsBigO (freeFilter U) W e
  · exact Or.inl hb
  right
  refine tendsto_atTop.2 fun C => ?_
  have hf : ∀ᶠ n in U.1, ¬ ‖W n‖ ≤ C * ‖e n‖ :=
    Ultrafilter.eventually_not.2 fun hc => hb (Asymptotics.isBigO_iff.2 ⟨C, hc⟩)
  filter_upwards [hW, he, hf] with n hw h hn
  rw [Real.norm_of_nonneg hw, Real.norm_of_nonneg h.le, not_le] at hn
  exact (le_div_iff₀ h).2 hn.le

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

open private ud_simplyConnected from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Quarter

private theorem logarithmic_target_bound {s : ℝ} (hs : 0 ≤ s) (h₁ : s < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ {V : Set ℂ} {χ ψ : ℂ → ℂ},
      BiholomorphicPair unitDisk V χ ψ → 0 ∉ V →
      ∃ L : ℂ → ℂ, HolomorphicOn V L ∧ L (χ 0) = 0 ∧
        (∀ z ∈ V, χ 0 * Complex.exp (L z) = z) ∧
        ∀ z ∈ disk 0 s, ‖L (χ z)‖ ≤ B := by
  have hz₀ : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hsub : Metric.closedBall (0 : ℂ) s ⊆ unitDisk := fun z hz =>
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt h₁)
  have hden : 0 < 1 - s ^ 2 := by nlinarith
  let B : ℝ := 4 / (1 - s ^ 2)
  have hB : 0 < B := div_pos (by norm_num) hden
  refine ⟨B, hB, ?_⟩
  intro V χ ψ hχ hzero
  have χu : UnivalentOn unitDisk χ := ⟨hχ.1, hχ.2.2.2.2.1.injOn⟩
  have hχn : ∀ z ∈ unitDisk, χ z ≠ 0 := fun z hz h => hzero (h ▸ hχ.2.2.1 hz)
  have ho : 0 ∉ χ '' unitDisk := by rintro ⟨z, hz, he⟩; exact hχn z hz he
  have hdom : IsDomain unitDisk := ⟨⟨0, hz₀⟩, Metric.isOpen_ball,
    ud_simplyConnected.isPathConnected.isConnected.isPreconnected⟩
  obtain ⟨P, hP, hExp⟩ := exists_holomorphicLog unitDisk hdom ud_simplyConnected χ hχ.1 hχn
  let L : ℂ → ℂ := fun w => P (ψ w) - P 0
  refine ⟨L, ⟨hχ.2.1.1, fun w hw => ?_⟩, ?_, ?_, ?_⟩
  · exact ((hP.2 _ (hχ.2.2.2.1 hw)).comp w (hχ.2.1.2 w hw)).sub_const _
  · simp [L, hχ.2.2.2.2.1 hz₀]
  · intro w hw
    dsimp [L]
    rw [Complex.exp_sub, hExp _ (hχ.2.2.2.1 hw), hExp 0 hz₀, hχ.2.2.2.2.2 hw,
      mul_div_left_comm, div_self (hχn 0 hz₀), mul_one]
  · intro z hz
    have hz' := Metric.ball_subset_closedBall hz
    have hzD := hsub hz'
    have hd (w : ℂ) (hw : w ∈ Metric.closedBall 0 s) : ‖deriv P w‖ ≤ B := by
      have hwD := hsub hw
      have he : Complex.exp ∘ P =ᶠ[𝓝 w] χ :=
        mem_of_superset (hP.1.mem_nhds hwD) fun u hu => hExp u hu
      have hder : deriv χ w = χ w * deriv P w := by
        rw [← he.deriv_eq, (Complex.hasDerivAt_exp (P w) |>.comp w (hP.2 w hwD).hasDerivAt).deriv,
          hExp w hwD]
      have hbound := (logDeriv_bound ud_simplyConnected
        (show unitDisk ≠ Set.univ from fun he =>
          (show (1 : ℂ) ∉ unitDisk by
            change (1 : ℂ) ∉ Metric.ball 0 1
            simp)
            (he.symm ▸ Set.mem_univ (1 : ℂ))) χu ho hwD).1
      rw [hder, mul_comm, mul_div_cancel_right₀ _ (hχn w hwD),
        conformalRadius_unitDisk hwD] at hbound
      have hnorm := mem_closedBall_zero_iff.mp hw
      exact hbound.trans (div_le_div_of_nonneg_left (by norm_num) hden (by nlinarith [norm_nonneg w]))
    have hdist := (convex_closedBall (0 : ℂ) s).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => hP.2 w (hsub hw)) hd (Metric.mem_closedBall_self hs) hz'
    dsimp [L]
    rw [hχ.2.2.2.2.1 hzD]
    exact hdist.trans (by
      rw [sub_zero]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        ((mem_ball_zero_iff.mp hz).trans h₁).le hB.le)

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

private theorem wide_additive_inverse (K : ℝ) (hK : 0 < K) :
    ∃ B : ℝ, 0 < B ∧ ∀ {V U₀ : Set ℂ} {c y₀ yᵢ : ℂ} {i : ℕ} {d : ℝ} {h : ℂ → ℂ},
      IsOpen V → IsSimplyConnected V → V ≠ univ → y₀ ∈ V →
      IsLagInverse c U₀ i yᵢ (additiveTerminal y₀) d h →
      B * conformalRadius V y₀ < d →
      ∃ J, IsMarkedInverse c i (hyperbolicBall V y₀ (ENNReal.ofReal K)) y₀ yᵢ J := by
  let s := Real.tanh (K / 2)
  have h₁ : s < 1 := Real.tanh_lt_one _
  have hs : 0 ≤ s := by
    dsimp [s]
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) (Real.cosh_pos _).le
  obtain ⟨B, hB, hbound⟩ := additive_target_bound hs h₁
  refine ⟨B, hB, ?_⟩
  intro V U₀ c y₀ yᵢ i d h ho hsc hp hy hh hd
  obtain ⟨χ, ψ, hχ, hχ0, hρ⟩ := exists_riemann_chart ho hsc hp hy
  let S := hyperbolicBall V y₀ (ENNReal.ofReal K)
  have hS := hyperbolicBall_eq_riemann_image (K := K) hsc hy hχ hχ0
  have hSo := (hyperbolicBall_open_subset (K := K) hsc hy hχ hχ0).1
  let L : ℂ → ℂ := additiveTerminalInv y₀
  refine ⟨h ∘ L, compose_lagInverse hh ⟨hSo, fun z _ => (hasDerivAt_id z).sub_const _ |>.differentiableAt⟩
    ?_ (sub_self _) ?_⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := (show z ∈ χ '' disk 0 s by rwa [← hS])
    apply mem_ball_zero_iff.mpr
    change ‖χ w - y₀‖ < d
    have hb := hbound hχ w hw
    rw [hχ0, hρ] at hb
    exact hb.trans_lt hd
  · intro z hz
    change y₀ + (z - y₀) = z
    ring

private theorem wide_logarithmic_inverse (K : ℝ) (hK : 0 < K) :
    ∃ B : ℝ, 0 < B ∧ ∀ {V U₀ : Set ℂ} {c y₀ yᵢ : ℂ} {i : ℕ} {d : ℝ} {h : ℂ → ℂ},
      IsOpen V → IsSimplyConnected V → y₀ ∈ V → 0 ∉ V →
      IsLagInverse c U₀ i yᵢ (logarithmicTerminal y₀) d h → B < d →
      ∃ J, IsMarkedInverse c i (hyperbolicBall V y₀ (ENNReal.ofReal K)) y₀ yᵢ J := by
  let s := Real.tanh (K / 2)
  have h₁ : s < 1 := Real.tanh_lt_one _
  have hs : 0 ≤ s := by
    dsimp [s]
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) (Real.cosh_pos _).le
  obtain ⟨B, hB, hbound⟩ := logarithmic_target_bound hs h₁
  refine ⟨B, hB, ?_⟩
  intro V U₀ c y₀ yᵢ i d h ho hsc hy hz hh hd
  have hp : V ≠ univ := fun h => hz (h.symm ▸ mem_univ 0)
  obtain ⟨χ, ψ, hχ, hχ0, _⟩ := exists_riemann_chart ho hsc hp hy
  let S := hyperbolicBall V y₀ (ENNReal.ofReal K)
  have hS := hyperbolicBall_eq_riemann_image (K := K) hsc hy hχ hχ0
  have hSo := hyperbolicBall_open_subset (K := K) hsc hy hχ hχ0
  obtain ⟨L, hL, hL0, hEq, hb⟩ := hbound hχ hz
  refine ⟨h ∘ L, compose_lagInverse hh ⟨hSo.1, fun z hz => hL.2 z (hSo.2 hz)⟩ ?_
    (hχ0 ▸ hL0) ?_⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := (show z ∈ χ '' disk 0 s by rwa [← hS])
    exact mem_ball_zero_iff.mpr ((hb w hw).trans_lt hd)
  · intro z hz
    exact hχ0 ▸ hEq z (hSo.2 hz)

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

/-- Extend the marked inverse by a logarithm when the domain omits the
singular orbit point at the current lag. -/
theorem extend_marked_inverse {c y₀ yᵢ yNext : ℂ} {i : ℕ} {V : Set ℂ}
    {J : ℂ → ℂ} (hc : c ≠ 0) (hV : IsSimplyConnected V) (hy : y₀ ∈ V)
    (hJ : IsMarkedInverse c i V y₀ yᵢ J) (hmark : f c yNext = yᵢ)
    (havoid : a c i ∉ V) :
    ∃ G, IsMarkedInverse c (i + 1) V y₀ yNext G := by
  have hU : IsDomain V := ⟨⟨y₀, hy⟩, hJ.2.1.1.1, hV.isPathConnected.isConnected.isPreconnected⟩
  have hn (z : ℂ) (hz : z ∈ V) : J z ≠ 0 := by
    intro h
    apply havoid
    have he := hJ.2.2 hz
    change (f c)^[i] (J z) = z at he
    rw [h] at he
    change (f c)^[i] 0 ∈ V
    rwa [he]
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
theorem predecessor_escapes_of_ineffective_succ {c : ℂ}
    {U : FreeUltrafilter} {r : ℕ → ℝ} {i : ℕ → ℕ} (hc : c ≠ 0)
    (hr : IsScale U r) (hi : i ∈ effectiveTimes c U r)
    (hsucc : (fun n => i n + 1) ∉ effectiveTimes c U r) :
    Tendsto (fun n => (a c (i n)).re) (freeFilter U) atBot := by
  obtain ⟨δ, hδ, he⟩ := hi
  have hn : ∀ᶠ n in U.1, ¬ ENNReal.ofReal (δ * r n) ≤ b c (i n + 1) :=
    Ultrafilter.eventually_not.2 fun h => hsucc ⟨δ, hδ, h⟩
  have hrecord : ∀ᶠ n in freeFilter U,
      ‖a c (i n + 1)‖ < δ * r n := by
    filter_upwards [he, hn] with n hle hlt
    rw [b_succ_min, le_min_iff] at hlt
    apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos hδ (hr.1 n))).mp
    exact lt_of_not_ge fun hge => hlt ⟨hge, hle⟩
  have hnorm : Tendsto (fun n => ‖a c (i n + 1)‖) (freeFilter U) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hrecord.mono fun _ h => h.le)
    simpa only [mul_zero] using hr.2.const_mul δ
  have hsmall : Tendsto (fun n => ‖a c (i n + 1) / c‖) (freeFilter U) (𝓝 0) := by
    simpa only [norm_div, zero_div] using hnorm.div_const ‖c‖
  have hpos : ∀ᶠ n in freeFilter U, ‖a c (i n + 1) / c‖ ∈ Ioi (0 : ℝ) :=
    Eventually.of_forall fun n => norm_pos_iff.mpr
      (div_ne_zero (iterate_ne_zero hc (Nat.succ_pos _) 0) hc)
  simpa only [comp_def, ← orbit_re_log hc] using
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hsmall, hpos⟩)

/-- If an effective branch always extends one more step on the domain,
the last available lag before a failure is ineffective. -/
theorem last_available_lag {c : ℂ} {U : FreeUltrafilter}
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
private theorem extend_effective_lag_of_left_bound {c : ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {q : ℕ → ℕ} {x : ℕ → ℂ} {V : ℕ → Set ℂ}
    (hc : c ≠ 0) (hr : IsScale U r) (L : ℝ)
    (hV : ∀ᶠ n in freeFilter U, IsSimplyConnected (V n) ∧
      lagPoint c (x n) (q n) 0 ∈ V n ∧ ∀ z ∈ V n, L ≤ z.re) :
    let y n := lagPoint c (x n) (q n)
    let P n i := ∃ J, IsMarkedInverse c i (V n) (y n 0) (y n i) J
    (∀ j ∈ effectiveTimes c U r, (∀ᶠ n in freeFilter U, 1 ≤ j n ∧ j n ≤ q n) →
      ∀ᶠ n in freeFilter U, P n (j n)) →
    ∀ i ∈ effectiveTimes c U r,
      (∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n < q n ∧ P n (i n)) →
      ∀ᶠ n in freeFilter U, P n (i n + 1) := by
  intro y P hP i he hi
  by_cases hnext : (fun n => i n + 1) ∈ effectiveTimes c U r
  · exact hP _ hnext (hi.mono fun _ hn => ⟨by omega, by omega⟩)
  have hescape : ∀ᶠ n in freeFilter U, (a c (i n)).re < L :=
    (tendsto_atBot.1 (predecessor_escapes_of_ineffective_succ hc hr he hnext) (L - 1)).mono
      fun _ h => lt_of_le_of_lt h (sub_lt_self _ zero_lt_one)
  filter_upwards [hV, hi, hescape] with n hv hin hlt
  obtain ⟨J, hJ⟩ := hin.2.2
  have hmark : f c (y n (i n + 1)) = y n (i n) := by
    have hm := iterate_mark (c := c) (x := x n) (q := q n)
      (show i n ≤ i n + 1 by omega) (show i n + 1 ≤ q n by omega)
    simpa only [Nat.add_sub_cancel_left, iterate_one] using hm
  exact extend_marked_inverse hc hv.1 hv.2.1 hJ hmark
    (fun ha => (not_le_of_gt hlt) (hv.2.2 _ ha))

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

/-- A width ratio tending to one lets a marked inverse at the earlier lag
continue to the final lag on each fixed hyperbolic ball. -/
theorem continuation_from_width_ratio {c : ℂ} {Γ : Set ℂ} {U : FreeUltrafilter}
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

/-- Tail stability gives continuation when effective inverses are available
and each available effective inverse can be extended by one step. -/
theorem continue_of_tail_stable {c : ℂ} {Γ : Set ℂ} {U : FreeUltrafilter}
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

private theorem continue_of_tail_stable_of_left_bound {c : ℂ} {Γ : Set ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {x : ℕ → ℂ} {q m : ℕ → ℕ} {relative : Bool} {V : ℕ → Set ℂ}
    {K : ℝ} (hΓ : PuzzleBoundary c Γ) (hr : IsScale U r) (hK : 0 < K)
    (had : ∀ᶠ n in freeFilter U, 1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) (m n))
    (hV : ∀ᶠ n in freeFilter U, IsOpen (V n) ∧ IsSimplyConnected (V n) ∧
      lagPoint c (x n) (q n) 0 ∈ V n ∧ V n ⊆ lagPiece c Γ (x n) (q n) (m n) 0)
    (hW : ∀ i : ℕ → ℕ, (∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ q n) →
      ∀ᶠ n in freeFilter U, 0 < terminalWidth relative c Γ (x n) (q n) (m n) (i n))
    (hstable : WidthTailStable U c Γ relative x q m r)
    (L : ℝ) (hleft : ∀ᶠ n in freeFilter U, ∀ z ∈ V n, L ≤ z.re) :
    let y n := lagPoint c (x n) (q n)
    (∀ i ∈ effectiveTimes c U r, (∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ q n) →
      ∀ᶠ n in freeFilter U, ∃ J, IsMarkedInverse c (i n) (V n) (y n 0) (y n (i n)) J) →
    ∀ᶠ n in freeFilter U, ∃ J, IsMarkedInverse c (q n)
      (hyperbolicBall (V n) (y n 0) (ENNReal.ofReal K)) (y n 0) (y n (q n)) J := by
  intro y hJ
  have hdom : ∀ᶠ n in freeFilter U, IsSimplyConnected (V n) ∧
      y n 0 ∈ V n ∧ ∀ z ∈ V n, L ≤ z.re := by
    filter_upwards [hV, hleft] with n hv hl
    exact ⟨hv.2.1, hv.2.2.1, hl⟩
  exact continue_of_tail_stable hΓ hr hK had hV hW hstable hJ
    (extend_effective_lag_of_left_bound hΓ.1 hr L hdom hJ)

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

private theorem continue_of_tail_stable_on_compact_balls
    {c : ℂ} {Γ : Set ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {x : ℕ → ℂ} {q m : ℕ → ℕ} {relative : Bool} {V : ℕ → Set ℂ}
    {K : ℝ} (hΓ : PuzzleBoundary c Γ) (hr : IsScale U r) (hK : 0 < K)
    (had : ∀ᶠ n in freeFilter U, 1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) (m n))
    (hV : ∀ᶠ n in freeFilter U, IsOpen (V n) ∧ IsSimplyConnected (V n) ∧
      lagPoint c (x n) (q n) 0 ∈ V n ∧ V n ⊆ lagPiece c Γ (x n) (q n) (m n) 0)
    (hW : ∀ i : ℕ → ℕ, (∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ q n) →
      ∀ᶠ n in freeFilter U, 0 < terminalWidth relative c Γ (x n) (q n) (m n) (i n))
    (hstable : WidthTailStable U c Γ relative x q m r)
    (L C : ℝ) :
    let y n := lagPoint c (x n) (q n)
    (∀ᶠ n in freeFilter U, L ≤ (y n 0).re ∧ conformalRadius (V n) (y n 0) ≤ C) →
    (∀ i ∈ effectiveTimes c U r, (∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ q n) →
      ∀ᶠ n in freeFilter U, ∃ J, IsMarkedInverse c (i n) (V n) (y n 0) (y n (i n)) J) →
    ∀ᶠ n in freeFilter U, ∃ J, IsMarkedInverse c (q n)
      (hyperbolicBall (V n) (y n 0) (ENNReal.ofReal K)) (y n 0) (y n (q n)) J := by
  intro y hbound hJ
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
  have hleft : ∀ᶠ n in freeFilter U, ∀ z ∈ V' n, L - B * C ≤ z.re := by
    filter_upwards [hp, hbound] with n hpn hbn z hz
    obtain ⟨w, hw, rfl⟩ := hz
    have hd := hb hpn.1 w hw
    rw [hpn.2.1, hpn.2.2] at hd
    have hz := (neg_le_abs (((p n).1 w - y n 0).re)).trans
      (Complex.abs_re_le_norm ((p n).1 w - y n 0))
    rw [Complex.sub_re] at hz
    linarith [mul_le_mul_of_nonneg_left hbn.2 hB.le]
  have hJ' (i : ℕ → ℕ) (he : i ∈ effectiveTimes c U r)
      (hi : ∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ q n) :
      ∀ᶠ n in freeFilter U, ∃ J, IsMarkedInverse c (i n) (V' n) (y n 0) (y n (i n)) J := by
    filter_upwards [hp, hV', hJ i he hi] with n hpn hVn hJn
    obtain ⟨J, hJn⟩ := hJn
    exact ⟨J, inverse_restrict hJn (chart_subdisk hpn.1 hpn.2.1 hs hs₁).2.2.2.1 hVn.1⟩
  have hh := continue_of_tail_stable_of_left_bound hΓ hr hK' had hV' hW hstable _ hleft hJ'
  filter_upwards [hp, hV, hh] with n hpn hVn hJn
  have heq := (chart_subdisk hpn.1 hpn.2.1 hs hs₁).2.2.2.2 ht hts
  rw [hyperbolicBall_eq_riemann_image hVn.2.1 hVn.2.2.1 hpn.1 hpn.2.1]
  rwa [heq] at hJn

private theorem relative_centers_norm_bound {c : ℂ} {Γ : Set ℂ} {U : FreeUltrafilter}
    {x : ℕ → ℂ} {q m : ℕ → ℕ}
    (hΓ : PuzzleBoundary c Γ) (hrec : Recurs c)
    (had : ∀ᶠ n in freeFilter U, PuzzleAdmissible c Γ (x n) (q n) (m n))
    (hu : Tendsto (fun n => (lagHeight c Γ (x n) (q n) (m n) 0).toReal)
      (freeFilter U) atTop)
    (hy : ∀ᶠ n in freeFilter U, lagPoint c (x n) (q n) 0 ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in freeFilter U, ‖lagPoint c (x n) (q n) 0‖ ≤ A := by
  obtain ⟨w, hw⟩ := hΓ.2.1
  have hwne : w ≠ 0 := fun he => hΓ.2.2.2.2.1 (he ▸ hw)
  refine ⟨4 * ‖w‖, by positivity, ?_⟩
  have hR (k : ℕ) : centralRadius c Γ k ≤ 4 * ‖w‖ := by
    have hd : PuzzlePieceDefined c Γ k 0 := recurs_centralOrbitAvoids hΓ hrec k
    obtain ⟨hdom, hsc, hpr⟩ := puzzlePiece_domain hΓ hd
    obtain ⟨χ, ψ, hχ, hχ0, hrad⟩ :=
      exists_riemann_chart hdom.2.1 hsc hpr (mem_connectedComponentIn hd)
    have hquarter := quarter χ 0 1 zero_lt_one
      ⟨hχ.1, hχ.2.2.2.2.1.injOn⟩
    rw [hχ0, one_mul, hrad] at hquarter
    refine le_of_not_gt fun hgt => ?_
    have hwin : w ∈ disk 0 (centralRadius c Γ k / 4) := by
      apply mem_ball_zero_iff.mpr
      linarith
    have hwV := hχ.2.2.1.image_subset (hquarter hwin)
    have hwB := puzzleBoundaryAt_mono hΓ (Nat.zero_le k)
      (show w ∈ puzzleBoundaryAt c Γ 0 from hw)
    exact connectedComponentIn_subset _ _ hwV hwB
  filter_upwards [had, tendsto_atTop.1 hu 1, hy] with n hdn hun hyn
  have hpos : 0 < ‖lagPoint c (x n) (q n) 0‖ := norm_pos_iff.mpr hyn
  have hdom : PuzzlePieceDefined c Γ (m n + 0) 0 :=
    recurs_centralOrbitAvoids hΓ hrec _
  have hh := lagHeight_le_sqrt hΓ hdn (Nat.zero_le _) hyn hdom
  have hlow := hun.trans hh
  have hratio : 1 ≤ centralRadius c Γ (m n + 0) / ‖lagPoint c (x n) (q n) 0‖ := by
    have hsq := (Real.le_sqrt' zero_lt_one).mp hlow
    simpa only [one_pow] using hsq
  have hsize := (le_div_iff₀ hpos).mp hratio
  exact (by simpa only [one_mul] using hsize : ‖lagPoint c (x n) (q n) 0‖ ≤ _).trans (hR _)

private theorem derivative_additive_terminal (y : ℂ) :
    ‖deriv (additiveTerminal y) 0‖ = 1 := by
  exact congrArg norm ((hasDerivAt_id (0 : ℂ)).const_add y).deriv |>.trans norm_one

private theorem derivative_logarithmic_terminal (y : ℂ) :
    ‖deriv (logarithmicTerminal y) 0‖ = ‖y‖ := by
  exact congrArg norm ((Complex.hasDerivAt_exp (0 : ℂ)).const_mul y).deriv |>.trans
    (by simp)

/-- Derive continuation in both charts from the frozen width-drop statement
and continuation in the escaping additive case. -/
theorem continuation_from_escaping_additive_tail_conditional (hreturn : width_drop_return_type) :
    continuation_from_escaping_additive_tail_type := by
  classical
  intro hEscaping c μ Γ U r e x q m relative V hreg hΓ hr l y u R had M κ C hM hκ hC
    hheight hV hterminal hJ hnoret K hK
  let Q n i := lagPiece c Γ (x n) (q n) (m n) i
  let W n i := terminalWidth relative c Γ (x n) (q n) (m n) i
  let τ n := if relative then logarithmicTerminal (y n 0) else additiveTerminal (y n 0)
  have hproper : ∀ᶠ n in l, V n ≠ univ := by
    filter_upwards [had, hV] with n hn hVn
    exact fun h =>
      (puzzlePiece_domain hΓ (hn.2 0 (Nat.zero_le _))).2.2 (univ_subset_iff.mp (h ▸ hVn.2.2.2))
  have haux : ∃ δ A a C' : ℝ, 0 < δ ∧ 0 < A ∧ 0 < a ∧ 0 < C' ∧
      (∀ᶠ n in l, 0 < e n ∧ e n ≤ C' ∧
        0 < ‖deriv (τ n) 0‖ ∧ a * ‖deriv (τ n) 0‖ * e n ≤ R n ∧
          ∀ i, 1 ≤ i → i ≤ q n → ∃ h, IsLagInverse c (Q n i) i (y n i) (τ n) (δ * W n i) h ∧
            A * (lagRadius c Γ (x n) (q n) (m n) i / W n i) ≤ ‖deriv h 0‖) := by
    cases relative
    · obtain ⟨δ, A, B, hδ, hA, _, hdisks⟩ := additiveInverseDisks M hM
      refine ⟨δ, A, 1, C, hδ, hA, zero_lt_one, hC, ?_⟩
      filter_upwards [had, hheight, hV, hproper, hterminal] with n ha hh hVn hp ht
      have hRn : 0 < R n := conformalRadius_pos
        (isRiemannComponent_of_domain hVn.1 hVn.2.1 hp hVn.2.2.1)
      have hτ : ‖deriv (τ n) 0‖ = 1 := derivative_additive_terminal _
      refine ⟨ht.2.1.symm ▸ hRn, ht.2.2, hτ ▸ zero_lt_one, ?_, ?_⟩
      · rw [hτ, ht.2.1, one_mul, one_mul]
      · obtain ⟨h, _, _, hh'⟩ := hdisks hΓ ha.2 (q n) le_rfl ht.1 hh.1
        exact fun i _ hi => ⟨h i, (hh' i hi).1, (hh' i hi).2.1⟩
    · obtain ⟨δ, A, B, hδ, hA, _, hdisks⟩ := relativeInverseDisks M hM
      obtain ⟨hu, a, b, ha, hb, hterminal⟩ := hterminal
      refine ⟨δ, A, a, 1, hδ, hA, ha, zero_lt_one, ?_⟩
      filter_upwards [had, hheight, hV, tendsto_atTop.1 hu 1, hterminal]
        with n had hn hv hu ht
      have hzero : 0 ∈ Q n 0 := by
        by_contra hz
        have he := lagHeight_of_zero_not_mem c Γ (x n) (q n) (m n) 0 hz
        change 1 ≤ (lagHeight c Γ (x n) (q n) (m n) 0).toReal at hu
        rw [he, ENNReal.toReal_zero] at hu
        linarith
      have hcentral := (puzzleActive_iff (c := c) (Γ := Γ) (x := x n) (q := q n) (m := m n) (i := 0)
        (Nat.zero_le _) (had.2 0 (Nat.zero_le _))).1 ⟨Nat.zero_le _, hzero⟩
      have hy₀ : y n 0 ≠ 0 := fun h => ht.2.1 (h ▸ hv.2.2.1)
      have hτ : ‖deriv (τ n) 0‖ = ‖y n 0‖ := derivative_logarithmic_terminal _
      refine ⟨ht.1.symm ▸ zero_lt_one, ht.1.symm ▸ le_rfl, hτ ▸ norm_pos_iff.mpr hy₀, ?_, ?_⟩
      · simpa only [ht.1, hτ, mul_one] using ht.2.2.1
      · obtain ⟨h, g, _, _, _, hg⟩ := hdisks hΓ had.2 (q n) le_rfl had.1 hcentral hu hn.1
        exact fun i hip hi => ⟨g i, (hg i hip hi).2.1, (hg i hip hi).2.2.2.2.1⟩
  obtain ⟨δ, A, a, C', hδ, hA, ha, hC', hdata⟩ := haux
  have hWpos (i : ℕ → ℕ) (hi : ∀ᶠ n in l, 1 ≤ i n ∧ i n ≤ q n) :
      ∀ᶠ n in l, 0 < W n (i n) := by
    filter_upwards [hdata, hi] with n hd hi
    obtain ⟨h, hh, _⟩ := hd.2.2.2.2 (i n) hi.1 hi.2
    exact pos_of_mul_pos_right hh.1 hδ.le
  have hlow : ∀ i ∈ effectiveTimes c U r, (∀ᶠ n in l, 1 ≤ i n ∧ i n ≤ q n) →
      ∀ᶠ n in l, A * a ≤ W n (i n) / e n := by
    intro i heff hi
    filter_upwards [hdata, hi, had, hV, hJ i heff hi, hWpos i hi]
      with n hd hi hadn hv hJn hw
    obtain ⟨J, hJ⟩ := hJn
    obtain ⟨h, hh, hder⟩ := hd.2.2.2.2 _ hi.1 hi.2
    have hb := width_lower_of_marked_inverse hΓ hadn.2 hi.2 hv.2.1 hv.2.2.1 hv.2.2.2
      hJ hh hw hA hder
    apply (le_div_iff₀ hd.1).2
    apply le_of_mul_le_mul_left _ hd.2.2.1
    calc
      _ = A * (a * ‖deriv (τ n) 0‖ * e n) := by ring
      _ ≤ A * R n := mul_le_mul_of_nonneg_left hd.2.2.2.1 hA.le
      _ ≤ _ := hb
  have hqpos := hWpos q (had.mono fun _ h => ⟨h.1, le_rfl⟩)
  rcases width_bigO_or_ratio_tends_top (U := U) (hqpos.mono fun _ h => h.le)
    (hdata.mono fun _ h => h.1) with hbig | htop
  · have hterminal' : if relative then Tendsto (fun n => (u n 0).toReal) l atTop
        else ∀ᶠ n in l, u n 0 ≤ ENNReal.ofReal M := by
      cases relative
      · exact hterminal.mono fun _ h => h.1
      · exact hterminal.1
    have hstable := tailStable_of_no_width_drop hreturn hreg hΓ hr had hM hκ hC'
      (by filter_upwards [hheight, hdata] with n hh hdata
          exact ⟨hh.1, hh.2, hdata.1, hdata.2.1⟩)
      hterminal' hbig (mul_pos hA ha) hlow hnoret
    cases relative
    · by_cases hbounded : ∃ L : ℝ, ∀ᶠ n in l, L ≤ (y n 0).re
      · obtain ⟨L, hL⟩ := hbounded
        refine continue_of_tail_stable_on_compact_balls hΓ hr hK had hV hWpos hstable L C ?_ hJ
        filter_upwards [hL, hterminal] with n hl ht
        refine ⟨hl, ?_⟩
        change R n ≤ C
        rw [← ht.2.1]
        exact ht.2.2
      · have hescape : Tendsto (fun n => (y n 0).re) l atBot := by
          refine tendsto_atBot.2 fun L => ?_
          have hn : ∀ᶠ n in U.1, ¬ L ≤ (y n 0).re :=
            Ultrafilter.eventually_not.2 fun h => hbounded ⟨L, h⟩
          exact hn.mono fun _ h => (lt_of_not_ge h).le
        exact hEscaping c μ Γ U r e x q m V hreg hΓ hr had M κ C hM hκ hC
          hheight hV hterminal hJ hnoret hescape hbig hstable hWpos K hK
    · obtain ⟨hu, a, b, ha, hb, ht⟩ := hterminal
      have hny : ∀ᶠ n in l, y n 0 ≠ 0 := by
        filter_upwards [ht, hV] with n htn hv
        exact fun he => htn.2.1 (he ▸ hv.2.2.1)
      obtain ⟨B, hB, hBnd⟩ := relative_centers_norm_bound hΓ hreg.2
        (had.mono fun _ h => h.2) hu hny
      refine continue_of_tail_stable_on_compact_balls hΓ hr hK had hV hWpos hstable (-B) (b * B)
        ?_ hJ
      filter_upwards [hBnd, ht] with n hn htn
      exact ⟨by linarith [(abs_le.mp (Complex.abs_re_le_norm (y n 0))).1],
        htn.2.2.2.trans (mul_le_mul_of_nonneg_left hn hb.le)⟩
  · cases relative
    · obtain ⟨B, hB, hwide⟩ := wide_additive_inverse K hK
      have hlarge := tendsto_atTop.1 htop (B / δ + 1)
      filter_upwards [hlarge, had, hV, hproper, hterminal, hdata] with n hl hd hv hp ht hdat
      obtain ⟨h, hI, _⟩ := hdat.2.2.2.2 (q n) hd.1 le_rfl
      refine hwide hv.1 hv.2.1 hp hv.2.2.1 hI ?_
      have hl' := (le_div_iff₀ hdat.1).1 hl
      change B * R n < δ * W n (q n)
      rw [← ht.2.1]
      have hh := mul_le_mul_of_nonneg_left hl' hδ.le
      rw [← mul_assoc, mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at hh
      nlinarith
    · obtain ⟨B, hB, hwide⟩ := wide_logarithmic_inverse K hK
      obtain ⟨_, a, b, ha, hb, hterminal⟩ := hterminal
      have hlarge := tendsto_atTop.1 htop (B / δ + 1)
      filter_upwards [hlarge, had, hV, hterminal, hdata] with n hl hd hv ht hdat
      obtain ⟨h, hI, _⟩ := hdat.2.2.2.2 (q n) hd.1 le_rfl
      refine hwide hv.1 hv.2.1 hv.2.2.1 ht.2.1 hI ?_
      change B / δ + 1 ≤ W n (q n) / e n at hl
      rw [ht.1, div_one] at hl
      have hh := mul_le_mul_of_nonneg_left hl hδ.le
      rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at hh
      linarith

end YeChenExp

theorem _root_.«YeChenExp».«continuation_from_escaping_additive_tail» : _root_.«Specs».«YeChenExp».«M162ContinuationReduction».«continuation_from_escaping_additive_tail_type» :=
  @_root_.«YeChenExp».«continuation_from_escaping_additive_tail_conditional» (@_root_.«YeChenExp».«width_drop_return»)
