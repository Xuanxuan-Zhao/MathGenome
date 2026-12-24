import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRayWidth
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRayHistories
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRatios
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnKernel
import Batteries.Tactic.OpenPrivate

open Filter Set
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate finiteCoordinate)
open D12Complex.Mobius

noncomputable section

namespace YeChenII
namespace RayWidth

open GermSpec
open Germs (holomorphic_iff holomorphic_comp derivative_norm_comp derivative_norm_distance_limit)
open HiRescaledSpec HiRadialDataSpec HiRayWidthSpec
open KerneldefsSpec (scaledComplement scaledDomain pointedKernel)
open DiskSpec (S)
open LimitSpec (FreeUltrafilter freeFilter)
open RatdefsSpec (Rat)

local notation "R" => CoverdefsSpec.coveringRadius
local notation "ρ" => RescaledHistory.sourceScale
local notation "D#" => DiskSpec.sphereSphericalDeriv
local notation "U" => freeFilter

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}

open private physicalHolomorphic physicalDerivative scaledChart_mobius movingRadiusConvergence
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnKernel
open private derivativeNorm_nonneg from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
open private iterate_holomorphic thick_hyperbolic critical_dist_eq radius_positive
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRatios
open private moving_prefix radial_mem level_bounds boundary_lipschitz
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRayHistories
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
attribute [local instance] sphericalSpace

set_option maxHeartbeats 850000

private theorem source_scale_small : Tendsto (ρ h) (U u) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := h.levels.uniform_decay ε hε
  filter_upwards [h.levels.base_tendsto.eventually (eventually_ge_atTop k)] with n hn
  let H := h.levels.history n
  have hh := hk n (H.base + H.length) (hn.trans (Nat.le_add_right ..)) H.source H.source_mem_julia
  simpa [RescaledHistory.sourceScale, HiLevelSequenceSpec.LevelHistory.radius,
    HiLevelSequenceSpec.LevelHistory.mark, HiLevelSequenceSpec.LevelHistory.level,
    HistorySpec.historyLevel, LeveldefsSpec.levelRadius, RatdefsSpec.ratIterate,
    Real.dist_eq] using hh

private theorem target_scale_small (hh : HasRescaledHistory h) :
    Tendsto h.r (U u) (𝓝 0) := by
  obtain ⟨l, b, ht⟩ := hh.2.2.2.2.2.1
  let : NeBot (U u) := inferInstanceAs (NeBot u.val.toFilter)
  have hl : 0 < l := (ht.mono fun _ hn => hn.2.2.2.2.2.1).exists.choose_spec
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := h.levels.uniform_decay (l * ε) (mul_pos hl hε)
  filter_upwards [ht, h.levels.base_tendsto.eventually (eventually_ge_atTop k)] with n hn hk'
  have hd := hk n (h.levels.history n).base hk' h.q hn.2.1
  have hlow := hn.2.2.2.2.2.2.2.1
  change l * h.r n ≤ LeveldefsSpec.levelRadius f (h.levels.history n).seed
    ((h.levels.history n).base + 0) h.q at hlow
  rw [Nat.add_zero] at hlow
  rw [Real.dist_eq, sub_zero, abs_of_pos hn.2.2.2.1]
  exact (mul_lt_mul_iff_right₀ hl).mp (hlow.trans_lt ((le_abs_self _).trans_lt hd))

private theorem terminal_data (hc : IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) :
    HasRescaledHistory h ∧ Tendsto (terminalScale h) (U u) (𝓝 0) ∧
      ∀ᶠ n in U u, ∃ c p y, 0 < terminalScale h n ∧
        h.terminalChart n = DiskSpec.A c p y (terminalScale h n) := by
  rcases hc with hp | hs
  · have ht := hp.2.1
    refine ⟨hp.1, ?_, ?_⟩
    · simpa [terminalScale, ht] using target_scale_small hp.1
    · obtain ⟨l, b, hb⟩ := hp.1.2.2.2.2.2.1
      filter_upwards [hb] with n hn
      exact ⟨h.targetCoord, h.targetPhase, h.q, by simpa [terminalScale, ht] using hn.2.2.2.1,
        by simp [RescaledHistory.terminalChart, RescaledHistory.referenceChart, terminalScale, ht]⟩
  · cases ht : h.terminal with
    | positiveScale =>
      have hf := hs.2
      rw [ht] at hf
      exact hf.elim
    | smallerScale c p y s k =>
      have hh := hs.2
      rw [ht] at hh
      refine ⟨hs.1, ?_, ?_⟩
      · simpa [terminalScale, ht] using hh.2.2.1.2.tendsto_zero_of_tendsto (target_scale_small hs.1)
      · filter_upwards [hh.2.1] with n hn
        exact ⟨c, p, y n, by simpa [terminalScale, ht] using hn.2.2,
          by simp [RescaledHistory.terminalChart, terminalScale, ht]⟩

private theorem radius_at_moving_point (hh : HasRescaledHistory h)
    {z : ℂ} (hz : z ∈ h.kernel) {Z : ℕ → ℂ} (hZ : Tendsto Z (U u) (𝓝 z)) :
    Tendsto (fun n => R ((h.levels.history n).level (h.levels.history n).length)
      (h.sourceChart n (Z n)) / ρ h n) (U u) (𝓝 (CoverdefsSpec.planeCoveringRadius h.kernel z)) := by
  let : NeBot (U u) := inferInstanceAs (NeBot u.val.toFilter)
  let V := fun n => (h.levels.history n).level (h.levels.history n).length
  let x := fun n => (h.levels.history n).source
  let E := h.complementLimit
  let G := fun n => scaledComplement h.sourceCoord h.sourcePhase (x n) (ρ h n) (V n)
  let radius := fun n => R (V n) (h.sourceChart n (Z n)) / ρ h n
  let L := CoverdefsSpec.planeCoveringRadius h.kernel z
  have hscale : ∀ᶠ n in U u, x n ∈ (sphereCoordinate h.sourceCoord).source ∧ 0 < ρ h n :=
    hh.2.2.1.choose_spec.2.2
  have hH : KerneldefsSpec.TendstoSphericalHausdorff (U u) G E := hh.2.2.2.1.2.2
  have hE : IsClosed E := hh.2.2.2.1.1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hgood
  have hbad : ∀ᶠ n in U u, ε ≤ dist (radius n) L := by
    change ¬ (∀ᶠ n in u.val.toFilter, dist (radius n) L < ε) at hgood
    change ∀ᶠ n in u.val.toFilter, ε ≤ dist (radius n) L
    simpa only [not_lt] using (Ultrafilter.eventually_not.mpr hgood)
  let a (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have ha : ∀ k, 0 < a k := by intro k; dsimp [a]; positivity
  have ha0 : Tendsto a atTop (𝓝 0) := by
    simpa [a, one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
  let Haus := fun k n =>
    (∀ p ∈ G n, ∃ q ∈ E, DiskSpec.sphericalDist p q < a k) ∧
    (∀ q ∈ E, ∃ p ∈ G n, DiskSpec.sphericalDist q p < a k)
  obtain ⟨σ, _, hσ⟩ := subsequenceTests u
    (fun k n => (x n ∈ (sphereCoordinate h.sourceCoord).source ∧ 0 < ρ h n) ∧
      ε ≤ dist (radius n) L ∧ dist (Z n) z < a k ∧ dist (ρ h n) 0 < a k ∧ Haus k n)
    (fun k => hscale.and (hbad.and (((Metric.tendsto_nhds.mp hZ) _ (ha k)).and
      (((Metric.tendsto_nhds.mp (source_scale_small (h := h))) _ (ha k)).and (hH _ (ha k))))))
  have hsmall : Tendsto (ρ h ∘ σ) atTop (𝓝 0) := Metric.tendsto_nhds.mpr fun b hb => by
    filter_upwards [ha0.eventually (gt_mem_nhds hb)] with k hk
    exact (hσ k k le_rfl).2.2.2.1.trans hk
  have hZm : Tendsto (Z ∘ σ) atTop (𝓝 z) := Metric.tendsto_nhds.mpr fun b hb => by
    filter_upwards [ha0.eventually (gt_mem_nhds hb)] with k hk
    exact (hσ k k le_rfl).2.2.1.trans hk
  have hHaus : KerneldefsSpec.TendstoSphericalHausdorff atTop (G ∘ σ) E := by
    intro b hb
    filter_upwards [ha0.eventually (gt_mem_nhds hb)] with k hk
    obtain ⟨hl, hr⟩ := (hσ k k le_rfl).2.2.2.2
    exact ⟨fun p hp => by obtain ⟨q, hq, hd⟩ := hl p hp; exact ⟨q, hq, hd.trans hk⟩,
      fun q hq => by obtain ⟨p, hp, hd⟩ := hr q hq; exact ⟨p, hp, hd.trans hk⟩⟩
  have hPointed : KernelDistanceSpec.PointedScales (V ∘ σ) (x ∘ σ) (ρ h ∘ σ)
      (fun _ => h.sourceCoord) := by
    refine ⟨?_, fun k => ⟨(h.levels.history (σ k)).source_mem_level, (hσ k k le_rfl).1⟩,
      hsmall, 1, 1, zero_lt_one, zero_lt_one, Eventually.of_forall fun k => ?_⟩
    · have hsub : range (V ∘ σ) ⊆ range (fun p : ℕ × ℕ =>
          LeveldefsSpec.levelDomain f (h.levels.history p.1).seed p.2) := by
        rintro _ ⟨k, rfl⟩
        exact ⟨(σ k, (h.levels.history (σ k)).base + (h.levels.history (σ k)).length), rfl⟩
      obtain ⟨⟨δ, hδ, ht⟩, l, b, hl, hb, hc⟩ := h.levels.uniform_thickness
      exact ⟨⟨δ, hδ, fun W hW => ht W (hsub hW)⟩, l, b, hl, hb, fun W hW => hc W (hsub hW)⟩
    · have he : ρ h (σ k) = R (V (σ k)) (x (σ k)) := by
        simp [V, x, RescaledHistory.sourceScale, HiLevelSequenceSpec.LevelHistory.radius,
          HiLevelSequenceSpec.LevelHistory.mark, RatdefsSpec.ratIterate]
      simpa only [Function.comp_apply, one_mul, he] using
        And.intro (le_rfl : R (V (σ k)) (x (σ k)) ≤ _) (le_rfl : R (V (σ k)) (x (σ k)) ≤ _)
  have hL : Tendsto (radius ∘ σ) atTop (𝓝 L) :=
    movingRadiusConvergence (u := fun _ => h.sourcePhase) hPointed hE hHaus hz hZm
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp hL) ε hε).exists
  exact (hσ k k le_rfl).2.1.not_gt hk

private theorem prefix_holomorphic (n : ℕ) (hρ : 0 < ρ h n)
    (c : SphereCoordinate) (p : DiskSpec.UnitPhase) (y : S) (s : ℝ) (hs : 0 < s)
    (ht : h.terminalChart n = DiskSpec.A c p y s) :
    Holomorphic (M := .plane) (N := .plane) (h.prefixDomain 0 n) (h.prefix 0 n) := by
  obtain ⟨M, hM, hT⟩ := scaledChart_mobius c p y hs
  let I := mobiusMap (inverseCoefficients M)
  let G := h.physicalPrefix 0 n
  have hG : Holomorphic (M := .plane) (N := .sphere) univ G :=
    holomorphic_comp (physicalHolomorphic h.sourceCoord h.sourcePhase _ hρ)
      (iterate_holomorphic f ((h.levels.history n).length - 0)) (mapsTo_univ _ _)
  have hI : Holomorphic (M := .sphere) (N := .sphere) univ I :=
    mobiusMap_holomorphic _ (regular_inverseCoefficients M hM)
  have hIG := holomorphic_comp hG hI (mapsTo_univ _ _)
  have hTA (z : ℂ) : mobiusMap M (DiskSpec.sphereFinite z) = h.terminalChart n z := by
    rw [← hT, ht]
    rfl
  have hInv : Function.LeftInverse I (mobiusMap M) ∧ Function.RightInverse I (mobiusMap M) :=
    mobiusMap_inverse M hM
  have hdom : h.prefixDomain 0 n = (I ∘ G) ⁻¹' {DiskSpec.sphereInfty}ᶜ := by
    ext w
    change G w ∈ range (h.terminalChart n) ↔ I (G w) ≠ DiskSpec.sphereInfty
    constructor
    · rintro ⟨z, hz⟩
      rw [← hz, ← hTA, hInv.1]
      exact OnePoint.coe_ne_infty z
    · intro hw
      rcases D12Complex.sphere_eq_infty_or_finite (I (G w)) with he | ⟨z, hz⟩
      · exact (hw he).elim
      · exact ⟨z, by rw [← hTA]; exact (congrArg (mobiusMap M) hz).symm.trans (hInv.2 _)⟩
  have hopen : IsOpen (h.prefixDomain 0 n) := by
    rw [hdom]
    exact isClosed_singleton.isOpen_compl.preimage
      (continuous_iff_continuousAt.mpr fun w => ((holomorphic_iff _ _).mp hIG).2 w (mem_univ w) |>.1)
  refine ⟨hopen, fun w hw => ?_⟩
  have hf : ∀ v ∈ h.prefixDomain 0 n, h.prefix 0 n v = finiteCoordinate (I (G v)) := by
    intro v hv
    obtain ⟨z, hz⟩ := (show G v ∈ range (h.terminalChart n) from hv)
    have he : h.terminalChart n (h.prefix 0 n v) = G v :=
      Function.invFunOn_eq ⟨z, mem_univ z, hz⟩
    rw [← he, ← hTA, hInv.1]
    rfl
  have hfinite : I (G w) ≠ DiskSpec.sphereInfty := by rwa [hdom] at hw
  have hd := ((holomorphic_iff _ _).mp hIG).2 w (mem_univ w)
  exact ((hd.2 () .finite trivial hfinite).differentiableAt).congr_of_eventuallyEq
    ((show ∀ᶠ v in 𝓝 w, v ∈ h.prefixDomain 0 n from hopen.mem_nhds hw).mono
      fun v hv => hf v hv)

private theorem prefix_derivative (n : ℕ) {w : ℂ} (hw : w ∈ h.prefixDomain 0 n)
    (hρ : 0 < ρ h n) (c : SphereCoordinate) (p : DiskSpec.UnitPhase) (y : S) (s : ℝ) (hs : 0 < s)
    (ht : h.terminalChart n = DiskSpec.A c p y s) :
    D# (RatdefsSpec.ratIterate f (h.levels.history n).length) (h.sourceChart n w) *
        (ρ h n / (1 + ρ h n ^ 2 * ‖w‖ ^ 2)) =
      (s / (1 + s ^ 2 * ‖h.prefix 0 n w‖ ^ 2)) * ‖deriv (h.prefix 0 n) w‖ := by
  have hP := prefix_holomorphic n hρ c p y s hs ht
  have hS := physicalHolomorphic h.sourceCoord h.sourcePhase (h.levels.history n).source hρ
  have hT := physicalHolomorphic c p y hs
  let G := RatdefsSpec.ratIterate f (h.levels.history n).length ∘ h.sourceChart n
  let Q := DiskSpec.A c p y s ∘ h.prefix 0 n
  have hG := holomorphic_comp hS (iterate_holomorphic f (h.levels.history n).length)
    (mapsTo_univ _ _)
  have hQ := holomorphic_comp hP hT (mapsTo_univ _ _)
  have he : EqOn G Q (h.prefixDomain 0 n) := by
    intro v hv
    change h.physicalPrefix 0 n v = DiskSpec.A c p y s (h.prefix 0 n v)
    rw [← ht]
    obtain ⟨z, hz⟩ := (show h.physicalPrefix 0 n v ∈ range (h.terminalChart n) from hv)
    exact (Function.invFunOn_eq ⟨z, mem_univ z, hz⟩).symm
  have hGlim := derivative_norm_distance_limit hG (mem_univ w)
  have hQlim := derivative_norm_distance_limit hQ hw
  have hEq : derivativeNorm (M := .plane) (N := .sphere) G w =
      derivativeNorm (M := .plane) (N := .sphere) Q w := by
    refine tendsto_nhds_unique hGlim (hQlim.congr' ?_)
    filter_upwards [nhdsWithin_le_nhds (hP.1.mem_nhds hw)] with v hv
    change distance .sphere (Q v) (Q w) / distance .plane v w =
      distance .sphere (G v) (G w) / distance .plane v w
    rw [he hv, he hw]
  dsimp only [G, Q] at hEq
  change derivativeNorm (M := .plane) (N := .sphere) (RatdefsSpec.ratIterate f (h.levels.history n).length ∘
    DiskSpec.A h.sourceCoord h.sourcePhase (h.levels.history n).source (ρ h n)) w = _ at hEq
  rw [derivative_norm_comp hS (iterate_holomorphic f _) (mapsTo_univ _ _) (mem_univ w),
    derivative_norm_comp hP hT (mapsTo_univ _ _) hw,
    physicalDerivative _ _ _ hρ, physicalDerivative _ _ _ hs] at hEq
  exact hEq

private theorem moving_prefix_derivative (hh : HasRescaledHistory h)
    (ht : ∀ᶠ n in U u, ∃ c p y, 0 < terminalScale h n ∧
      h.terminalChart n = DiskSpec.A c p y (terminalScale h n))
    {z : ℂ} (hz : z ∈ h.kernel) {Z : ℕ → ℂ} (hZ : Tendsto Z (U u) (𝓝 z)) :
    Tendsto (fun n => deriv (h.prefix 0 n) (Z n)) (U u) (𝓝 (deriv h.F z)) ∧
      ∀ᶠ n in U u, Z n ∈ h.prefixDomain 0 n := by
  obtain ⟨hol, k, hk, hdom, hlim⟩ := hh.2.2.2.2.2.2.1
  have hk0 : k.val =ᶠ[U u] (fun _ => 0) := Quotient.exact hk
  obtain ⟨e, he, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hol.1.mem_nhds hz)
  let K := Metric.closedBall z e
  let V := Metric.ball z e
  have hV : IsOpen V := Metric.isOpen_ball
  have hzV : z ∈ V := Metric.mem_ball_self he
  have hZV : ∀ᶠ n in U u, Z n ∈ V := hZ.eventually (hV.mem_nhds hzV)
  have hKn : ∀ᶠ n in U u, K ⊆ h.prefixDomain 0 n := by
    filter_upwards [hk0, hdom K (isCompact_closedBall ..) hball] with n hn hd
    simpa only [show k.val n = 0 from hn] using hd
  have hconv : TendstoUniformlyOn (fun n => h.prefix 0 n) h.F (U u) V := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hk0, hlim K (isCompact_closedBall ..) hball ε hε] with n hn hd v hv
    simpa only [dist_comm (h.F v), show k.val n = 0 from hn] using hd v (Metric.ball_subset_closedBall hv)
  have hHol : ∀ᶠ n in U u, DifferentiableOn ℂ (h.prefix 0 n) V := by
    filter_upwards [hh.2.2.1.choose_spec.2.2, ht, hKn] with n hn htn hK
    obtain ⟨c, p, y, hs, heq⟩ := htn
    exact fun v hv => ((prefix_holomorphic n hn.2 c p y _ hs heq).2 v
      (hK (Metric.ball_subset_closedBall hv))).differentiableWithinAt
  have hderiv := hconv.tendstoLocallyUniformlyOn.deriv hHol hV
  obtain ⟨b, hb, hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hzV)
  have hZB := hZ.eventually (Metric.closedBall_mem_nhds z hb)
  have hD : ContinuousAt (deriv h.F) z := by
    have hdiff : DifferentiableOn ℂ h.F h.kernel := fun v hv => (hol.2 v hv).differentiableWithinAt
    have hA := hdiff.analyticOnNhd hol.1 z hz
    exact hA.deriv.continuousAt
  refine ⟨?_, (hKn.and hZV).mono fun _ hn => hn.1 (Metric.ball_subset_closedBall hn.2)⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε / 2 := by positivity
  have hclose := (Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hV).mp hderiv _ hB
      (isCompact_closedBall ..))) _ hε'
  filter_upwards [hZB, hclose, (Metric.tendsto_nhds.mp (hD.tendsto.comp hZ)) _ hε']
    with n hn hc hf
  have hh' := hc (Z n) hn
  rw [dist_comm] at hh'
  change dist (deriv (h.prefix 0 n) (Z n)) (deriv h.F (Z n)) < ε / 2 at hh'
  change dist (deriv h.F (Z n)) (deriv h.F z) < ε / 2 at hf
  linarith [dist_triangle (deriv (h.prefix 0 n) (Z n)) (deriv h.F (Z n)) (deriv h.F z)]

theorem fullWidthLimit : rayFullWidthLimit_type := by
  intro d f u h hc z hz Z hZ
  obtain ⟨hh, hs0, ht⟩ := terminal_data hc
  obtain ⟨hD, hdom⟩ := moving_prefix_derivative hh ht hz hZ
  have hF := (moving_prefix hh hz hZ).1
  have hR := radius_at_moving_point hh hz hZ
  have hid : ∀ᶠ n in U u,
      fullWidth h n (Z n) / terminalScale h n =
        R ((h.levels.history n).level (h.levels.history n).length) (h.sourceChart n (Z n)) /
          ρ h n *
        ((1 + ρ h n ^ 2 * ‖Z n‖ ^ 2) /
          (1 + terminalScale h n ^ 2 * ‖h.prefix 0 n (Z n)‖ ^ 2)) *
        ‖deriv (h.prefix 0 n) (Z n)‖ := by
    filter_upwards [ht, hh.2.2.1.choose_spec.2.2, hdom] with n htn hn hd
    obtain ⟨c, p, y, hs, he⟩ := htn
    have hder := prefix_derivative n hd hn.2 c p y _ hs he
    have hden : (1 + ρ h n ^ 2 * ‖Z n‖ ^ 2) ≠ 0 := by positivity
    have hden' : (1 + terminalScale h n ^ 2 * ‖h.prefix 0 n (Z n)‖ ^ 2) ≠ 0 := by positivity
    change R ((h.levels.history n).level (h.levels.history n).length) (h.sourceChart n (Z n)) *
      D# (RatdefsSpec.ratIterate f (h.levels.history n).length) (h.sourceChart n (Z n)) / terminalScale h n = _
    field_simp [hs.ne', hn.2.ne', hden, hden'] at hder ⊢
    linear_combination R ((h.levels.history n).level (h.levels.history n).length)
      (h.sourceChart n (Z n)) * hder
  refine ⟨hid, ?_⟩
  have hor : Tendsto (fun n => 1 + ρ h n ^ 2 * ‖Z n‖ ^ 2) (U u) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (((source_scale_small (h := h)).pow 2).mul (hZ.norm.pow 2))
  have htr : Tendsto (fun n => 1 + terminalScale h n ^ 2 * ‖h.prefix 0 n (Z n)‖ ^ 2)
      (U u) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((hs0.pow 2).mul (hF.norm.pow 2))
  have hrat := hor.div htr one_ne_zero
  have hprod := ((hR.mul hrat).mul hD.norm).congr' (EventuallyEq.symm hid)
  simpa using hprod

private theorem source_mem_level (hh : HasRescaledHistory h) {z : ℂ}
    (hz : z ∈ h.kernel) {Z : ℕ → ℂ} (hZ : Tendsto Z (U u) (𝓝 z)) :
    ∀ᶠ n in U u, h.sourceChart n (Z n) ∈
      (h.levels.history n).level (h.levels.history n).length := by
  obtain ⟨hE, h0, hH⟩ := hh.2.2.2.1
  have ho := (isDomain_pointedKernel _ hE h0).2.1
  obtain ⟨e, he, hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  have hc := eventuallyContainsCompacts_pointedKernel hE h0 hH
    (Metric.closedBall z e) (isCompact_closedBall ..) hK
  filter_upwards [hc, hZ.eventually (Metric.closedBall_mem_nhds z he)] with n hn hz'
  have hmem := hn hz'
  rw [← scaledDomain_eq_planeComplement] at hmem
  exact hmem

private theorem level_preimage_step (H : LevelHistory f) (N : ℕ) (hN : 0 < N) :
    H.level N = f.val ⁻¹' H.level (N - 1) := by
  change HiLevelSequenceSpec.LevelHistory.level H N =
    f.val ⁻¹' HiLevelSequenceSpec.LevelHistory.level H (N - 1)
  rw [LevelHistory.level_eq_preimage H N, LevelHistory.level_eq_preimage H (N - 1)]
  ext y
  change f.val^[N] y ∈ H.level 0 ↔ f.val^[N - 1] (f.val y) ∈ H.level 0
  conv_lhs => rw [show N = (N - 1) + 1 by omega, Function.iterate_succ_apply]

private theorem first_arrow_uniform (hh : HasRescaledHistory h)
    (hcrit : ∀ᶠ n in U u, (h.levels.history n).source ∈ DegreeDefsSpec.criticalSet univ f.val)
    (m B : ℝ) (hm : 0 < m) (hmB : m < B) :
    ∃ β > 0, ∀ z ∈ {z : ℂ | m < ‖z‖ ∧ ‖z‖ < B}, ∀ Z : ℕ → ℂ,
      z ∈ h.kernel → Tendsto Z (U u) (𝓝 z) →
      ∀ᶠ n in U u, β ≤ firstArrowRatio h n (Z n) := by
  let Crit := DegreeDefsSpec.criticalSet univ f.val
  have hd := (h.levels.history 0).admissible.1
  obtain ⟨F, hF, _⟩ := rat_total_ramification hd f
  have hfinite : Crit.Finite := F.finite_toSet.subset fun c hc => (hF c).2 hc
  let : Finite ↥Crit := hfinite.to_subtype
  obtain ⟨p, hp⟩ := finiteLabelSelection u.val
    (fun n (p : ↥Crit) => (h.levels.history n).source = p.val)
    (hcrit.mono fun _ hn => ⟨⟨_, hn⟩, rfl⟩)
  let E := Crit \ {p.val}
  obtain ⟨b, hb, hsep⟩ : ∃ b : ℝ, 0 < b ∧ ∀ c ∈ E, b ≤ dist p.val c := by
    have hpE : p.val ∉ E := by simp [E]
    by_cases hne : E.Nonempty
    · have hclosed : IsClosed E := ((hfinite.subset sdiff_subset) : E.Finite).isClosed
      exact ⟨Metric.infDist p.val E, (hclosed.notMem_iff_infDist_pos hne).mp hpE,
        fun c hc => Metric.infDist_le_dist_of_mem hc⟩
    · exact ⟨1, zero_lt_one, fun c hc => (hne ⟨c, hc⟩).elim⟩
  obtain ⟨l, L, hl, hL, hbounds⟩ := level_bounds h
  have hB : 0 < B := hm.trans hmB
  let K := (L + B + 1) / l
  have hK : 0 < K := by dsimp [K]; positivity
  let a := (m / 2) / K
  have ha : 0 < a := by dsimp [a]; positivity
  let Fam := range (fun p : ℕ × ℕ =>
    LeveldefsSpec.levelDomain f (h.levels.history p.1).seed p.2)
  obtain ⟨β, hβ, hratio⟩ := historyStepRadiusRatio f hd Fam h.levels.uniform_thickness a ha
  let D := Metric.closedBall (0 : ℂ) B
  obtain ⟨δ, hδ, hdist⟩ := physicalChart_scaledDist D (isCompact_closedBall ..) (min (m / 2) 1)
    (lt_min (by positivity) zero_lt_one)
  refine ⟨β, hβ.1, ?_⟩
  intro z hz Z hzK hZ
  have hZn : ∀ᶠ n in U u, m < ‖Z n‖ ∧ ‖Z n‖ < B :=
    (hZ.norm.eventually (lt_mem_nhds hz.1)).and (hZ.norm.eventually (gt_mem_nhds hz.2))
  have hsmall := (source_scale_small (h := h)).eventually
    (gt_mem_nhds (show 0 < min δ (b / (B + 1 + m / 2)) from lt_min hδ (by positivity)))
  filter_upwards [hp, hZn, hh.2.2.1.choose_spec.2.2, hsmall, source_mem_level hh hzK hZ]
    with n hpn hzn hn hnsmall hmem
  let H := h.levels.history n
  let V := H.level H.length
  let x := h.sourceChart n (Z n)
  have hx : x ∈ V := hmem
  have hpV : H.source ∈ V := H.source_mem_level
  have hzero : h.sourceChart n 0 = H.source := by
    change DiskSpec.A _ _ H.source _ 0 = H.source
    simpa [DiskSpec.A] using rotationAt_center h.sourceCoord h.sourcePhase H.source hn.1
  have hD₁ : Z n ∈ D := by simpa [D, Metric.mem_closedBall] using hzn.2.le
  have hD₀ : (0 : ℂ) ∈ D := Metric.mem_closedBall_self (hm.trans hmB).le
  have hbds := hdist h.sourceCoord h.sourcePhase H.source (ρ h n) hn.2
    (hnsmall.trans_le (min_le_left ..)) (Z n) hD₁ 0 hD₀
  change |DiskSpec.sphericalDist x (h.sourceChart n 0) / ρ h n - dist (Z n) 0| < _ at hbds
  rw [hzero, dist_zero_right] at hbds
  have hlow : (m / 2) * ρ h n ≤ dist x H.source := by
    rw [sphericalSpace_dist]
    apply (le_div_iff₀ hn.2).mp
    linarith [(abs_lt.mp hbds).1, min_le_left (m / 2) (1 : ℝ), hzn.1]
  have hhigh : dist x H.source ≤ (B + 1) * ρ h n := by
    rw [sphericalSpace_dist]
    apply (div_le_iff₀ hn.2).mp
    linarith [(abs_lt.mp hbds).2, min_le_right (m / 2) (1 : ℝ), hzn.2]
  have hRadius : R V x ≤ K * ρ h n := by
    have hxl : l * R V x ≤ CoverdefsSpec.boundaryDistance V x :=
      ((hbounds n H.length).2 x hx).1
    have hpu : CoverdefsSpec.boundaryDistance V H.source ≤ L * R V H.source :=
      ((hbounds n H.length).2 H.source hpV).2
    have heR : ρ h n = R V H.source := by
      change (h.levels.history n).radius ⟨H.length, Nat.lt_succ_self _⟩ = _
      simp [HiLevelSequenceSpec.LevelHistory.radius, HiLevelSequenceSpec.LevelHistory.mark,
        V, H, RatdefsSpec.ratIterate]
    rw [← heR] at hpu
    have hδx : CoverdefsSpec.boundaryDistance V x ≤
        CoverdefsSpec.boundaryDistance V H.source + dist x H.source := by
      rw [sphericalSpace_dist]
      exact boundary_lipschitz V x H.source
    have hle : l * R V x ≤ (L + B + 1) * ρ h n := by linarith
    apply (mul_le_mul_iff_right₀ hl).mp
    dsimp [K]
    calc
      l * R V x ≤ (L + B + 1) * ρ h n := hle
      _ = l * ((L + B + 1) / l * ρ h n) := by field_simp
  have haway : (m / 2) * ρ h n ≤ Metric.infDist x Crit := by
    apply (Metric.le_infDist ⟨p.val, p.property⟩).mpr
    intro c hc
    by_cases he : c = p.val
    · simpa [he, ← hpn] using hlow
    · have hc' : c ∈ E := ⟨hc, by simpa using he⟩
      have hfar := hsep c hc'
      rw [← hpn] at hfar
      have hrho : ρ h n < b / (B + 1 + m / 2) :=
        hnsmall.trans_le (min_le_right ..)
      have hsum := (lt_div_iff₀ (show 0 < B + 1 + m / 2 by positivity)).mp hrho
      linarith [dist_triangle_left H.source c x]
  have hclear : a * R V x ≤ DiskSpec.sphericalDistToSet x Crit := by
    rw [critical_dist_eq]
    apply le_trans (mul_le_mul_of_nonneg_left hRadius ha.le)
    calc
      a * (K * ρ h n) = (m / 2) * ρ h n := by dsimp [a]; field_simp
      _ ≤ Metric.infDist x Crit := haway
  have hV : V ∈ Fam := ⟨(n, H.base + H.length), rfl⟩
  have hV' : H.level (H.length - 1) ∈ Fam := ⟨(n, H.base + (H.length - 1)), rfl⟩
  exact (hratio hV hV' (level_preimage_step H _ H.length_pos) x hx hclear).1

private theorem shifted_width_le {n : ℕ} {s : ℝ} (hs : 0 < s)
    (j : ℕ) (Z : ℂ)
    (H' : HistorySpec.BackwardHistory f (fun i => (h.levels.history n).level (j + i))
      (h.levels.history n).length)
    (hmark : ∀ i, H'.mark i = RatdefsSpec.ratIterate f ((h.levels.history n).length - i.val)
      (h.sourceChart n Z)) :
    HistorySpec.historyWidth H' ⟨(h.levels.history n).length, Nat.lt_succ_self _⟩ / s ≤
      fullWidth h n Z / s := by
  let H := h.levels.history n
  let x := h.sourceChart n Z
  have hsys := LevelHistorySequence.history_system h.levels n
  have hsub := hsys.1 (show H.length ≤ j + H.length by omega)
  have hmon := coveringRadius_mono (M := .sphere)
    (thick_hyperbolic hsys.2.2 (mem_range_self (j + H.length)))
    (thick_hyperbolic hsys.2.2 (mem_range_self H.length)) hsub x
  have hmk := hmark ⟨H.length, Nat.lt_succ_self _⟩
  have hmk' : H'.mark ⟨H.length, Nat.lt_succ_self _⟩ = x := by
    change _ = RatdefsSpec.ratIterate f (H.length - H.length) x at hmk
    simpa [RatdefsSpec.ratIterate] using hmk
  apply div_le_div_of_nonneg_right _ hs.le
  change R (H.level (j + H.length)) (H'.mark _) * D# (RatdefsSpec.ratIterate f H.length) (H'.mark _) ≤
    R (H.level H.length) x * D# (RatdefsSpec.ratIterate f H.length) x
  rw [hmk']
  exact mul_le_mul_of_nonneg_right hmon
    (derivativeNorm_nonneg (M := .sphere) (N := .sphere) (RatdefsSpec.ratIterate f H.length) x)

private theorem deleted_width_mul {n : ℕ} (Z : ℂ)
    (H' : HistorySpec.BackwardHistory f (h.levels.history n).level
      ((h.levels.history n).length - 1))
    (hmark : ∀ i, H'.mark i = RatdefsSpec.ratIterate f ((h.levels.history n).length - i.val)
      (h.sourceChart n Z)) :
    firstArrowRatio h n Z *
      HistorySpec.historyWidth H' ⟨(h.levels.history n).length - 1, Nat.lt_succ_self _⟩ =
      fullWidth h n Z := by
  let H := h.levels.history n
  let x := h.sourceChart n Z
  let k := H.length - 1
  let i : Fin (k + 1) := ⟨k, Nat.lt_succ_self _⟩
  have hk : H.length - k = 1 := by have := H.length_pos; dsimp [k]; omega
  have hmk : H'.mark i = f.val x := by
    rw [hmark i, show H.length - i.val = 1 from hk]
    change f.val^[1] x = f.val x
    rw [Function.iterate_one]
  have hmem : f.val x ∈ H.level k := hmk ▸ H'.mem_level i
  have hsys := LevelHistorySequence.history_system h.levels n
  have hpos := radius_positive (thick_hyperbolic hsys.2.2 (mem_range_self k)) hmem
  have hiter : RatdefsSpec.ratIterate f H.length = RatdefsSpec.ratIterate f k ∘ f.val := by
    change f.val^[H.length] = f.val^[k] ∘ f.val
    rw [← Function.iterate_succ]
    congr 1
    have := H.length_pos
    dsimp [k]
    omega
  have hchain : D# (RatdefsSpec.ratIterate f H.length) x =
      D# (RatdefsSpec.ratIterate f k) (f.val x) * D# f.val x := by
    rw [hiter]
    exact derivative_norm_comp (M := .sphere) (N := .sphere) (P := .sphere)
      (rat_holomorphic f) (iterate_holomorphic f k)
      (mapsTo_univ _ _) (mem_univ x)
  change R (H.level H.length) x * D# f.val x / R (H.level k) (f.val x) *
    (R (H.level k) (H'.mark i) * D# (RatdefsSpec.ratIterate f k) (H'.mark i)) =
    R (H.level H.length) x * D# (RatdefsSpec.ratIterate f H.length) x
  rw [hmk, hchain]
  have hne : R (H.level k) (f.val x) ≠ 0 := hpos.ne'
  field_simp [hne]

private def WidthBoundAt (h : RescaledHistory f u) (n : ℕ) (Z : ℂ)
    (V : ℕ → Set S) (length : ℕ) (bound : ℝ) : Prop :=
  ∀ H' : HistorySpec.BackwardHistory f V length,
    (∀ i, H'.mark i = RatdefsSpec.ratIterate f
      ((h.levels.history n).length - i.val) (h.sourceChart n Z)) →
    HistorySpec.historyWidth H' ⟨length, Nat.lt_succ_self _⟩ / terminalScale h n ≤ bound

theorem historyWidthBound : rayHistoryWidth_type := by
  intro d f u h data α θ hc hb
  obtain ⟨hh, _, ht⟩ := terminal_data hc
  have hspos := ht.mono fun _ hn => hn.choose_spec.choose_spec.choose_spec.1
  have hCases : h.startTime = 0 ∨ (h.startTime = 1 ∧
      ∀ᶠ n in U u, (h.levels.history n).source ∈ DegreeDefsSpec.criticalSet univ f.val) := by
    rcases hc with hp | hs
    · left
      simp [RescaledHistory.startTime, hp.2.1]
    · cases he : h.terminal with
      | positiveScale => simp [RescaledHistory.startTime, he]
      | smallerScale c p y s k =>
        have hs' := hs.2
        rw [he] at hs'
        rcases hs'.2.2.2.1 with h0 | ⟨h1, hcrit⟩
        · left
          simp [RescaledHistory.startTime, he, h0]
        · right
          exact ⟨by simp [RescaledHistory.startTime, he, h1], hcrit.mono fun _ hn => hn.2⟩
  rcases hCases with h0 | ⟨h1, hcrit⟩
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, 0, ⟨le_rfl, zero_lt_one⟩, ?_⟩
    intro t ht' Z hZ j _ ε hε
    have hz := radial_mem data θ ⟨ht'.1.le, ht'.2⟩
    have hlim := (fullWidthLimit h hc hz Z hZ).2
    have hbound := hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
    filter_upwards [hbound, hspos] with n hn hs
    dsimp only
    refine ⟨fun hbad => (Nat.zero_ne_one (h0.symm.trans hbad)).elim, ?_⟩
    change WidthBoundAt h n (Z n) _ ((h.levels.history n).length - h.startTime) _
    rw [h0, Nat.sub_zero, one_mul]
    intro H' hmark
    exact (shifted_width_le hs (j n) (Z n) H' hmark).trans (le_of_lt hn)
  · obtain ⟨y, hy, _, hyLim, _⟩ := hb
    have hzero : (0 : ℂ) ∈ h.kernel :=
      mem_connectedComponentIn (show (0 : ℂ) ∈ KerneldefsSpec.planeComplement h.complementLimit
        from hh.2.2.2.1.2.1)
    have hopen : IsOpen h.kernel := (isDomain_pointedKernel _
      hh.2.2.2.1.1 hh.2.2.2.1.2.1).2.1
    have hny : y ≠ 0 := fun he => (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hopen)) (he ▸ hy) hzero
    let m := ‖y‖ / 2
    let B := ‖y‖ + 1
    have hm : 0 < m := div_pos (norm_pos_iff.mpr hny) (by norm_num)
    have hmB : m < B := by dsimp [m, B]; linarith [norm_nonneg y]
    obtain ⟨β, hβ, hratio⟩ := first_arrow_uniform hh hcrit m B hm hmB
    have hrad : ∀ᶠ t in 𝓝[<] (1 : ℝ), m < ‖data.sourcePoint θ t‖ ∧
        ‖data.sourcePoint θ t‖ < B :=
      (hyLim.norm.eventually (lt_mem_nhds (by dsimp [m] at hm ⊢; linarith))).and
        (hyLim.norm.eventually (gt_mem_nhds (by dsimp [B]; linarith)))
    obtain ⟨b, hb1, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hrad
    let t₀ := max 0 b
    have ht₀ : t₀ ∈ Ico (0 : ℝ) 1 := ⟨le_max_left .., max_lt zero_lt_one hb1⟩
    refine ⟨β⁻¹, β, inv_pos.mpr hβ, hβ, t₀, ht₀, ?_⟩
    intro t ht' Z hZ j hj ε hε
    have heqj : j = fun _ => 0 := by
      cases he : h.terminal with
      | positiveScale =>
        simp [RescaledHistory.startTime, he] at h1
      | smallerScale _ _ _ _ _ => simpa [he] using hj
    subst j
    have hz := radial_mem data θ ⟨ht₀.1.trans ht'.1.le, ht'.2⟩
    have hzrange := hsub ⟨(le_max_right 0 b).trans_lt ht'.1, ht'.2⟩
    have hbnd := hratio _ hzrange Z hz hZ
    have hlim := (fullWidthLimit h hc hz Z hZ).2
    have hbound := hlim.eventually
      (gt_mem_nhds (lt_add_of_pos_right _ (mul_pos hβ hε)))
    filter_upwards [hbnd, hbound, hspos] with n hbn hwn hs
    dsimp only
    refine ⟨fun _ => hbn, ?_⟩
    change WidthBoundAt h n (Z n) _ ((h.levels.history n).length - h.startTime) _
    rw [h1]
    have hV : (fun i => (h.levels.history n).level (0 + i)) = (h.levels.history n).level := by
      funext i
      rw [Nat.zero_add]
    rw [hV]
    intro H' hmark
    let k := (h.levels.history n).length - 1
    let i : Fin (k + 1) := ⟨k, Nat.lt_succ_self _⟩
    let w := HistorySpec.historyWidth H' i
    have hw : 0 ≤ w := by
      have hr := radius_positive
        (thick_hyperbolic H'.system.2.2 (mem_range_self i.val)) (H'.mem_level i)
      exact mul_nonneg hr.le (derivativeNorm_nonneg (M := .sphere) (N := .sphere) _ _)
    have he := deleted_width_mul (h := h) (n := n) (Z n) H' hmark
    have hc' : β * w ≤ fullWidth h n (Z n) := (mul_le_mul_of_nonneg_right hbn hw).trans_eq he
    have hscaled := div_le_div_of_nonneg_right hc' hs.le
    rw [mul_div_assoc] at hscaled
    change w / terminalScale h n ≤ _
    rw [inv_mul_eq_div]
    apply le_of_mul_le_mul_right _ hβ
    have heq : ((CoverdefsSpec.planeCoveringRadius h.kernel (data.sourcePoint θ t) *
        ‖deriv h.F (data.sourcePoint θ t)‖) / β + ε) * β =
        CoverdefsSpec.planeCoveringRadius h.kernel (data.sourcePoint θ t) *
          ‖deriv h.F (data.sourcePoint θ t)‖ + β * ε := by
      rw [add_mul, div_mul_cancel₀ _ hβ.ne', mul_comm ε β]
    rw [heq]
    linarith only [hscaled, hwn]

end RayWidth

theorem rayFullWidthLimit : HiRayWidthSpec.rayFullWidthLimit_type := RayWidth.fullWidthLimit

theorem rayHistoryWidth : HiRayWidthSpec.rayHistoryWidth_type := RayWidth.historyWidthBound

end YeChenII
