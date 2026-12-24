import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRayHistories
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiShiftCut
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiLevelSequence
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiLogder
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Field
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Limits
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
import Mathlib.MeasureTheory.Measure.OpenPos
import Batteries.Tactic.OpenPrivate

open Filter Set MeasureTheory
open scoped Topology ENNReal

noncomputable section

namespace YeChenII

abbrev HasMovingRadialClearance := @HiRayHistoriesSpec.HasMovingRadialClearance

namespace RayHistories

open HiRescaledSpec HiRadialDataSpec HiTargetDefsSpec HiLevelSequenceSpec
open CoefficientSpec (planeSphereBeltramiPull)
open LimitSpec (freeFilter FreeUltrafilter)
open D12Complex (SphereCoordinate sphereCoordinate finiteCoordinate)
open D12Complex.Chordal (chordal chordal_finite chordal_infty)

local notation "S" => DiskSpec.S
local notation "D" => DiskSpec.disk
local notation "R" => CoverdefsSpec.coveringRadius
local notation "δ" => CoverdefsSpec.boundaryDistance
local notation "d#" => DiskSpec.sphericalDist
local notation "A" => DiskSpec.A
local notation "J" => DynSpec.juliaSet
local notation "f^" => RatdefsSpec.ratIterate
local notation "U" => LimitSpec.freeFilter

variable {d : ℕ} {f : RatdefsSpec.Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}

private theorem julia_approximation (hh : HasRescaledHistory h) (z : ℂ) (e : ℝ) (he : 0 < e) :
    ∀ᶠ n in U u, ∃ Z ∈ Metric.closedBall z e, h.sourceChart n Z ∈ J f := by
  let : NeBot (U u) := inferInstanceAs (NeBot u.val.toFilter)
  let K := Metric.closedBall z e
  have hz : (0 : ℝ) < (volume K).toReal :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume z he).ne' measure_closedBall_lt_top.ne
  have hFatou := hh.1.1.2.2
  have hnull : DiskSpec.sphericalArea {p | p ∈ DynSpec.fatouSet f ∧ h.field p ≠ 0} = 0 := by
    have hf := (ae_restrict_iff' (fatouSet_open f).measurableSet).mp hFatou
    simpa only [ae_iff, not_imp] using hf
  have hchart := hh.2.2.1.choose_spec.2.2
  have hL := (hh.2.2.2.2.1.2 K (isCompact_closedBall z e) (subset_univ K)).2.2
  filter_upwards [hchart, hL.eventually (gt_mem_nhds hz)] with n hn hsmall
  by_contra! hmiss
  let E := {w | w ∈ K ∧ h.field (h.sourceChart n w) ≠ 0}
  have hE : volume E = 0 := by
    apply (physicalChart_null h.sourceCoord h.sourcePhase _ hn.1 _ hn.2 E).mp
    apply measure_mono_null _ hnull
    rintro p ⟨w, hw, rfl⟩
    change h.sourceChart n w ∈ DynSpec.fatouSet f ∧ _
    exact ⟨by simpa [DynSpec.juliaSet] using hmiss w hw.1, hw.2⟩
  have hzero : ∀ᵐ w ∂(volume : Measure ℂ).restrict K, h.field (h.sourceChart n w) = 0 := by
    apply (ae_restrict_iff' measurableSet_closedBall).mpr
    simpa only [ae_iff, not_imp] using hE
  have heq : (fun w => ‖planeSphereBeltramiPull (h.sourceChart n) h.field w - h.ω.val‖)
      =ᵐ[(volume : Measure ℂ).restrict K] (fun _ => (1 : ℝ)) := by
    filter_upwards [hzero] with w hw
    change ‖h.field (h.sourceChart n w) * CoefficientSpec.planeSphereBeltramiFactor
      (h.sourceChart n) w - h.ω.val‖ = 1
    rw [hw, zero_mul, zero_sub, norm_neg, h.ω.property]
  change (∫ w in K, ‖planeSphereBeltramiPull (h.sourceChart n) h.field w - h.ω.val‖) < _ at hsmall
  rw [integral_congr_ae heq, setIntegral_const] at hsmall
  simp only [smul_eq_mul, mul_one, measureReal_def] at hsmall
  exact (lt_irrefl _ hsmall)

theorem juliaPoints : HiRayHistoriesSpec.rayJuliaPoints_type := by
  intro d f u h hh z
  let radius (k : ℕ) := (1 : ℝ) / (k + 1 : ℝ)
  obtain ⟨depth, hd, _, ht⟩ := increasingTestDepth u
    (fun k n => ∃ Z ∈ Metric.closedBall z (radius k), h.sourceChart n Z ∈ J f)
    (fun k => julia_approximation hh z (radius k) (by dsimp [radius]; positivity))
  classical
  let Z (n : ℕ) : ℂ := if hn : 0 < depth n then (ht n (depth n - 1) (by omega)).choose else z
  have hZ : ∀ᶠ n in U u, dist (Z n) z ≤ radius (depth n - 1) ∧
      h.sourceChart n (Z n) ∈ J f := by
    filter_upwards [hd.eventually (eventually_ge_atTop 1)] with n hn
    have hp : 0 < depth n := hn
    simpa [Z, hp, Metric.mem_closedBall] using (ht n (depth n - 1) (by omega)).choose_spec
  refine ⟨Z, Metric.tendsto_nhds.mpr fun e he => ?_, hZ.mono fun _ hh => hh.2⟩
  have hr : Tendsto radius atTop (𝓝 0) := by
    simpa [radius, one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
  have hs : Tendsto (fun n => depth n - 1) (U u) atTop :=
    tendsto_atTop.mpr fun k => (hd.eventually (eventually_ge_atTop (k + 1))).mono fun _ hn => by omega
  filter_upwards [hZ, (hr.comp hs).eventually (gt_mem_nhds he)] with n hn he'
  exact hn.1.trans_lt he'

private theorem radial_mem (data : RadialData h) (θ : ℝ) {t : ℝ} (ht : t ∈ Ico 0 1) :
    data.sourcePoint θ t ∈ h.kernel := by
  apply data.subset_kernel
  rw [← data.parametrization_image]
  refine ⟨_, ?_, rfl⟩
  change dist ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) 0 < 1
  rw [dist_zero_right, norm_mul, Complex.norm_exp]
  simp [abs_of_nonneg ht.1, ht.2, Complex.mul_re]

private theorem moving_prefix (hh : HasRescaledHistory h) {z : ℂ} (hz : z ∈ h.kernel)
    {Z : ℕ → ℂ} (hZ : Tendsto Z (U u) (𝓝 z)) :
    Tendsto (fun n => h.prefix 0 n (Z n)) (U u) (𝓝 (h.F z)) ∧
      ∀ᶠ n in U u, h.physicalPrefix 0 n (Z n) = h.terminalChart n (h.prefix 0 n (Z n)) := by
  obtain ⟨_, _, _, _, _, _, hfull, _, _⟩ := hh
  obtain ⟨e, he, hK⟩ := Metric.mem_nhds_iff.mp (hfull.1.1.mem_nhds hz)
  let K := Metric.closedBall z (e / 2)
  have hsub : K ⊆ h.kernel :=
    (Metric.closedBall_subset_ball (by linarith : e / 2 < e)).trans hK
  have hZn := hZ.eventually (Metric.closedBall_mem_nhds z (by linarith : 0 < e / 2))
  obtain ⟨hol, k, hk, hdom, hlim⟩ := hfull
  have hk0 : k.val =ᶠ[U u] (fun _ => 0) := Quotient.exact hk
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε => ?_, ?_⟩
  · have hF := (Metric.tendsto_nhds.mp ((hol.2 z hz).continuousAt.tendsto.comp hZ))
        (ε / 2) (by linarith)
    filter_upwards [hk0, hZn, hlim K (isCompact_closedBall ..) hsub (ε / 2) (by linarith),
      hF] with n hn hz' hclose hf
    have hc := hclose (Z n) hz'
    change dist (h.prefix (k.val n) n (Z n)) (h.F (Z n)) < _ at hc
    rw [show k.val n = 0 from hn] at hc
    change dist (h.F (Z n)) (h.F z) < ε / 2 at hf
    linarith [dist_triangle (h.prefix 0 n (Z n)) (h.F (Z n)) (h.F z)]
  · filter_upwards [hk0, hZn, hdom K (isCompact_closedBall ..) hsub] with n hn hz' hd
    have hkz := hd hz'
    change Z n ∈ h.prefixDomain (k.val n) n at hkz
    rw [show k.val n = 0 from hn] at hkz
    have hmem : h.physicalPrefix 0 n (Z n) ∈ h.terminalChart n '' univ := by
      rw [image_univ]
      exact hkz
    exact (Function.invFunOn_eq hmem).symm

private theorem spherical_clearance (hh : HasRescaledHistory h) {data : RadialData h}
    {θ : ℝ} {M : S → S → S}
    (hm : ∀ c : HistoryCriticalPoint f, D12Complex.Mobius.IsMobiusTransformation (M c.val) ∧
      M c.val c.val = DiskSpec.sphereFinite 0)
    (hc : HasMovingRadialClearance data θ M) :
    ∃ ε > 0, ∀ t ∈ Ico (0 : ℝ) 1, ∀ Z : ℕ → ℂ,
      Tendsto Z (U u) (𝓝 (data.sourcePoint θ t)) →
      ∀ᶠ n in U u, ∀ l, h.startTime ≤ l → l < (h.levels.history n).length →
        ∀ c : HistoryCriticalPoint f,
          ε * (h.units n c).val ≤ d# (f^ f l (h.sourceChart n (Z n))) c.val := by
  obtain ⟨B, hB, hb⟩ := hh.2.1
  obtain ⟨ε, hε, hrad⟩ := hc
  have hc' (c : HistoryCriticalPoint f) :=
    criticalCoordinate_truncated_comparison (M c.val) (hm c).1 c.val (hm c).2 B hB
  choose k hk using hc'
  obtain ⟨F, hF, _⟩ := rat_total_ramification (h.levels.history 0).admissible.1 f
  have hfinit : (DegreeDefsSpec.criticalSet univ f.val).Finite :=
    F.finite_toSet.subset (fun c hc => (hF c).2 hc)
  let : Finite (HistoryCriticalPoint f) := hfinit.to_subtype
  obtain ⟨K₀, hK₀⟩ := (Set.finite_range k).bddAbove
  let K := max 1 K₀
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨ε / K, div_pos hε hK, fun t ht Z hz => ?_⟩
  filter_upwards [hb, hrad t ht Z hz] with n hn hradn
  intro l hl hN c
  let s := (h.units n c).val
  let z := f^ f l (h.sourceChart n (Z n))
  have hs : 0 < s := (h.units n c).property
  have hp := hradn l hl hN c
  change ε ≤ min 1 ‖finiteCoordinate (M c.val z) / (s : ℂ)‖ at hp
  have hfin : M c.val z ≠ DiskSpec.sphereInfty := by
    intro he
    rw [he] at hp
    change ε ≤ min 1 ‖(0 : ℂ) / (s : ℂ)‖ at hp
    simp [not_le_of_gt hε] at hp
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at hp
  have hcmp := ((hk c).2 s hs (hn.1 c) z hfin).2
  have hkK : k c ≤ K := (hK₀ (mem_range_self c)).trans (le_max_right ..)
  apply (le_div_iff₀ hs).mp
  apply (div_le_iff₀ hK).mpr
  calc
    ε ≤ _ := hp.trans hcmp
    _ ≤ K * (d# z c.val / s) :=
      mul_le_mul hkK (min_le_right _ _) (le_min zero_le_one (div_nonneg (by
        exact (D12Complex.Chordal.chordal_nonneg _ _).trans (sphericalChordalBounds _ _).2.2) hs.le))
        hK.le
    _ = _ := mul_comm _ _

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private boundary_eq_infDist le_boundary from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness

private abbrev sphereMetric : MetricSpace S := sphericalSpace
attribute [local instance] sphereMetric

private theorem sqrt_one_sq_le (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (1 + x ^ 2) ≤ 1 + x := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith

private theorem chart_margin (v : ℂ) {a : ℝ} (ha : 0 < a) :
    ∃ k > 0, ∀ c phase x (r : ℝ), 0 < r → r ≤ 1 → ∀ z ∈ D v (a / 2),
      ∀ p ∉ A c phase x r '' D v a, k * r ≤ d# (A c phase x r z) p := by
  let B := ‖v‖ + a / 2
  let D₀ := (1 + B) * (2 + 2 * B)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 < D₀ := by dsimp [D₀]; positivity
  let k := min (a / 2 / D₀) (1 / (4 * (1 + B)))
  have hk : 0 < k := lt_min (by positivity) (by positivity)
  have hka : k * D₀ ≤ a / 2 := (le_div_iff₀ hD).mp (min_le_left _ _)
  have hkB : k * (4 * (1 + B)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨k, hk, ?_⟩
  intro c phase x r hr hr1 z hz p hp
  let rot := DiskSpec.rotationAt c phase x
  obtain ⟨q, rfl⟩ := (rotationAt_isometry c phase x).1.surjective p
  change k * r ≤ d# (rot (DiskSpec.sphereFinite ((r : ℂ) * z))) (rot q)
  rw [(rotationAt_isometry c phase x).2]
  refine le_trans ?_ (sphericalChordalBounds _ _).2.2
  have hz' : ‖z - v‖ < a / 2 := by simpa [DiskSpec.disk, dist_eq_norm] using hz
  have hzn : ‖z‖ ≤ B := by
    have ht := norm_add_le (z - v) v
    rw [sub_add_cancel] at ht
    dsimp [B]
    linarith
  have hzr : ‖(r : ℂ) * z‖ ≤ B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr1).trans hzn
  have hsz : Real.sqrt (1 + ‖(r : ℂ) * z‖ ^ 2) ≤ 1 + B :=
    (sqrt_one_sq_le _ (norm_nonneg _)).trans (by linarith)
  have hkr : k * r ≤ k := mul_le_of_le_one_right hk.le hr1
  induction q using OnePoint.rec with
  | infty =>
    change k * r ≤ chordal (D12Complex.sphereFinite ((r : ℂ) * z)) D12Complex.sphereInfty
    rw [(chordal_infty.2 _).1]
    apply (le_div_iff₀ (Real.sqrt_pos.2 (by positivity))).mpr
    calc
      _ ≤ k * (1 + B) := mul_le_mul hkr hsz (by positivity) hk.le
      _ ≤ 1 := by nlinarith [mul_nonneg hk.le (show 0 ≤ 1 + B by positivity)]
  | coe w =>
    change k * r ≤ chordal (DiskSpec.sphereFinite ((r : ℂ) * z)) (DiskSpec.sphereFinite w)
    rw [chordal_finite]
    apply (le_div_iff₀ (mul_pos (Real.sqrt_pos.2 (by positivity))
      (Real.sqrt_pos.2 (by positivity)))).mpr
    have hw : a ≤ ‖w / (r : ℂ) - v‖ := by
      apply le_of_not_gt
      intro hw
      apply hp
      refine ⟨w / (r : ℂ), by simpa [DiskSpec.disk, dist_eq_norm] using hw, ?_⟩
      change rot (DiskSpec.sphereFinite ((r : ℂ) * (w / (r : ℂ)))) =
        rot (DiskSpec.sphereFinite w)
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
    have hsep : a / 2 ≤ ‖z - w / (r : ℂ)‖ := by
      have ht := norm_add_le (w / (r : ℂ) - z) (z - v)
      rw [sub_add_sub_cancel, norm_sub_rev (w / (r : ℂ)) z] at ht
      linarith
    have hnum : r * (a / 2) ≤ ‖(r : ℂ) * z - w‖ := by
      have he : (r : ℂ) * (z - w / (r : ℂ)) = (r : ℂ) * z - w := by
        rw [mul_sub, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
      rw [← he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left hsep hr.le
    have hsw := sqrt_one_sq_le ‖w‖ (norm_nonneg w)
    by_cases hwB : ‖w‖ ≤ 1 + 2 * B
    · have hden : Real.sqrt (1 + ‖(r : ℂ) * z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2) ≤ D₀ :=
        mul_le_mul hsz (hsw.trans (by linarith)) (by positivity) (by positivity)
      calc
        _ ≤ (k * r) * D₀ := mul_le_mul_of_nonneg_left hden (by positivity)
        _ = r * (k * D₀) := by ring
        _ ≤ r * (a / 2) := mul_le_mul_of_nonneg_left hka hr.le
        _ ≤ _ := hnum
    · have hn := norm_sub_norm_le w ((r : ℂ) * z)
      rw [norm_sub_rev] at hn
      have hden : Real.sqrt (1 + ‖(r : ℂ) * z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2) ≤
          (1 + B) * (2 * ‖w‖) :=
        mul_le_mul hsz (hsw.trans (by linarith)) (by positivity) (by positivity)
      calc
        _ ≤ k * ((1 + B) * (2 * ‖w‖)) :=
          mul_le_mul hkr hden (by positivity) hk.le
        _ = (k * (4 * (1 + B))) * (‖w‖ / 2) := by ring
        _ ≤ ‖w‖ / 2 := by simpa using mul_le_mul_of_nonneg_right hkB (by positivity : 0 ≤ ‖w‖ / 2)
        _ ≤ _ := by linarith

private theorem shifted_early {m : HistoryCutoffs f} {j i : ℕ}
    {c : HistoryCriticalPoint f} (hi : 1 ≤ i) (hcut : (i : ℕ∞) < shiftHistoryCutoffs j m c) :
    ((j + i : ℕ) : ℕ∞) < m c := by
  by_cases hh : m c = ⊤
  · rw [hh]
    exact ENat.natCast_lt_top _
  · let k := (m c).toNat
    have hmk : m c = (k : ℕ∞) := (ENat.natCast_toNat hh).symm
    change (i : ℕ∞) < HistorySpec.shiftHistoryCutoffs j m c at hcut
    rw [(shiftHistoryCutoffs_nat m c j k hmk).1, ENat.natCast_lt_natCast] at hcut
    rw [hmk, ENat.natCast_lt_natCast]
    omega

private theorem shifted_system {V : ℕ → Set S} (hs : IsHistorySystem f V) (j : ℕ) :
    IsHistorySystem f (fun i => V (j + i)) := by
  refine ⟨fun _ _ h => hs.1 (Nat.add_le_add_left h j), ?_, ?_⟩
  · intro i
    ext z
    change z ∈ V (j + i) ↔ f^ f i z ∈ V (j + 0)
    rw [Nat.add_zero, hs.2.1 (j + i), hs.2.1 j]
    change (f.val^[j + i]) z ∈ V 0 ↔ (f.val^[j]) ((f.val^[i]) z) ∈ V 0
    rw [Function.iterate_add_apply]
  · obtain ⟨⟨σ, hσ, hsep⟩, l, b, hl, hb, hcmp⟩ := hs.2.2
    have hsub : range (fun i => V (j + i)) ⊆ range V := by rintro _ ⟨i, rfl⟩; exact mem_range_self _
    exact ⟨⟨σ, hσ, fun V hV => hsep V (hsub hV)⟩, l, b, hl, hb, fun V hV => hcmp V (hsub hV)⟩

private theorem julia_iterate (x : S) (hx : x ∈ J f) (N : ℕ) : f^ f N x ∈ J f := by
  change (f.val^[N]) x ∈ J f
  apply MapsTo.iterate _ N hx
  intro y hy
  change y ∈ f.val ⁻¹' J f
  rwa [juliaSet_preimage f]

private theorem build_history {V : ℕ → Set S} (hs : IsHistorySystem f V) (hd : 2 ≤ d)
    {N start j : ℕ} (hstart : start ≤ N) {x : S}
    (hx : x ∈ J f) (hy : f^ f N x ∈ V j) :
    ∃ H : BackwardHistory f (fun i => V (j + i)) (N - start),
      ∀ i, H.mark i = f^ f (N - i.val) x := by
  let hs' := shifted_system hs j
  refine ⟨⟨hd, hs', fun i => f^ f (N - i.val) x, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro i
    rw [hs.2.1 (j + i.val)]
    change (f.val^[j + i.val]) ((f.val^[N - i.val]) x) ∈ V 0
    have hy' : (f.val^[j]) ((f.val^[N]) x) ∈ V 0 := by
      rw [hs.2.1 j] at hy
      exact hy
    rw [← Function.iterate_add_apply, Nat.add_assoc, Nat.add_sub_of_le (by have := i.isLt; omega),
      Function.iterate_add_apply]
    exact hy'
  · simpa using julia_iterate x hx N
  · intro i
    change (f.val^[1]) ((f.val^[N - (i.val + 1)]) x) = (f.val^[N - i.val]) x
    rw [← Function.iterate_add_apply]
    congr 2
    have := i.isLt
    omega

private def EndpointTests (h : RescaledHistory f u) (j : ℕ → ℕ) (n : ℕ)
    (Y : S) (η lower upper : ℝ) : Prop :=
  let H := h.levels.history n
  Y ∈ H.level (j n) ∧ lower * h.r n ≤ R (H.level (j n)) Y ∧
    R (H.level (j n)) Y ≤ upper * h.r n ∧
    ∀ c : HistoryCriticalPoint f, ∀ i : ℕ, 1 ≤ i → i ≤ H.length - h.startTime →
      (i : ℕ∞) < shiftHistoryCutoffs (j n) (h.cutoffs n) c →
      η * R (H.level (j n)) Y ≤ d# (f^ f i c.val) Y

private theorem spherical_symm (x y : S) : d# x y = d# y x := by
  exact (sphericalSpace_dist x y).symm.trans ((dist_comm x y).trans (sphericalSpace_dist y x))

private theorem boundary_lipschitz (V : Set S) (x y : S) :
    δ V x ≤ δ V y + d# x y := by
  simpa only [boundary_eq_infDist, ← sphericalSpace_dist] using
    (Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := Vᶜ))

private theorem shift_excludes (hα : α < h.α₀) {v : ℂ} {a : ℝ} {j n : ℕ}
    (he : EarlyCriticalDiskExclusion (h.cutoffs n) (h.terminalChart n) h.α₀)
    (hm : MapsTo (f^ f j) (h.terminalChart n '' D v a) (h.terminalChart n '' D 0 α))
    (c : HistoryCriticalPoint f) (i : ℕ) (hi : 1 ≤ i)
    (hc : (i : ℕ∞) < shiftHistoryCutoffs j (h.cutoffs n) c) :
    f^ f i c.val ∉ h.terminalChart n '' D v a := by
  intro hm'
  have hmem := hm hm'
  change (f.val^[j]) ((f.val^[i]) c.val) ∈ _ at hmem
  rw [← Function.iterate_add_apply] at hmem
  refine he c (j + i) (by omega) (shifted_early hi hc) (image_mono ?_ hmem)
  exact Metric.ball_subset_ball hα.le

private theorem target_scale_small (hh : HasRescaledHistory h) :
    ∀ᶠ n in U u, h.r n ≤ 1 := by
  obtain ⟨lower, upper, ht⟩ := hh.2.2.2.2.2.1
  let : NeBot (U u) := inferInstanceAs (NeBot u.val.toFilter)
  have hlower : 0 < lower := (ht.mono fun _ hn => hn.2.2.2.2.2.1).exists.choose_spec
  obtain ⟨k, hk⟩ := h.levels.uniform_decay lower hlower
  filter_upwards [ht, h.levels.base_tendsto.eventually (eventually_ge_atTop k)] with n hn hn'
  have hd := hk n (h.levels.history n).base hn' h.q hn.2.1
  have hlow := hn.2.2.2.2.2.2.2.1
  change lower * h.r n ≤ LeveldefsSpec.levelRadius f (h.levels.history n).seed
    ((h.levels.history n).base + 0) h.q at hlow
  rw [Nat.add_zero] at hlow
  apply le_of_lt
  apply (mul_lt_mul_iff_right₀ hlower).mp
  rw [mul_one]
  exact hlow.trans_lt ((le_abs_self _).trans_lt hd)

private theorem level_bounds (h : RescaledHistory f u) :
    ∃ l b : ℝ, 0 < l ∧ 0 < b ∧ ∀ n i : ℕ, ((h.levels.history n).level i)ᶜ.Nonempty ∧
      ∀ y ∈ (h.levels.history n).level i,
        l * R ((h.levels.history n).level i) y ≤ δ ((h.levels.history n).level i) y ∧
        δ ((h.levels.history n).level i) y ≤ b * R ((h.levels.history n).level i) y := by
  obtain ⟨⟨σ, hσ, hsep⟩, l, b, hl, hb, hcmp⟩ := h.levels.uniform_thickness
  refine ⟨l, b, hl, hb, fun n i => ?_⟩
  have hmem : (h.levels.history n).level i ∈ range (fun p : ℕ × ℕ =>
      LeveldefsSpec.levelDomain f (h.levels.history p.1).seed p.2) :=
    ⟨(n, (h.levels.history n).base + i), rfl⟩
  obtain ⟨x, hx, _⟩ := hsep _ hmem
  exact ⟨⟨x, hx⟩, (hcmp _ hmem).2⟩

private theorem positive_endpoint {v : ℂ} {a α : ℝ} {j : ℕ → ℕ}
    (hp : IsPositiveRescaledHistory h) (hα : α < h.α₀) (ha : 0 < a)
    (hshift : ∀ᶠ n in U u,
      (h.terminalChart n '' D v a) ⊆ (h.levels.history n).level (j n) ∧
      MapsTo (f^ f (j n)) (h.terminalChart n '' D v a) (h.terminalChart n '' D 0 α)) :
    (∀ᶠ n in U u, (h.terminalChart n '' D v a) ⊆ (h.levels.history n).level (j n) ∧
      MapsTo (f^ f (j n)) (h.terminalChart n '' D v a) (h.terminalChart n '' D 0 α) ∧
      ∀ c : HistoryCriticalPoint f, ∀ i : ℕ, 1 ≤ i →
        (i : ℕ∞) < shiftHistoryCutoffs (j n) (h.cutoffs n) c →
        f^ f i c.val ∉ h.terminalChart n '' D v a) ∧
    ∃ η lower upper : ℝ, 0 < η ∧ 0 < lower ∧ 0 < upper ∧
      ∀ᶠ n in U u, h.startTime ≤ (h.levels.history n).length ∧
        ∀ w ∈ D v (a / 2), EndpointTests h j n (h.terminalChart n w) η lower upper := by
  have hshift' : ∀ᶠ n in U u, (h.terminalChart n '' D v a) ⊆ (h.levels.history n).level (j n) ∧
      MapsTo (f^ f (j n)) (h.terminalChart n '' D v a) (h.terminalChart n '' D 0 α) ∧
      ∀ c : HistoryCriticalPoint f, ∀ i : ℕ, 1 ≤ i →
        (i : ℕ∞) < shiftHistoryCutoffs (j n) (h.cutoffs n) c →
        f^ f i c.val ∉ h.terminalChart n '' D v a := by
    filter_upwards [hshift, hp.2.2.2] with n hn he
    exact ⟨hn.1, hn.2, shift_excludes hα he hn.2⟩
  refine ⟨hshift', ?_⟩
  obtain ⟨l, b, hl, hb, hcmp⟩ := level_bounds h
  obtain ⟨k, hk, hmargin⟩ := chart_margin v ha
  obtain ⟨lo, up, htarget⟩ := hp.1.2.2.2.2.2.1
  let B := ‖v‖ + a / 2
  let upper := (b * up + B) / l
  have hB : 0 < B := by dsimp [B]; positivity
  let : NeBot (U u) := inferInstanceAs (NeBot u.val.toFilter)
  have hup : 0 < up := (htarget.mono fun _ hn => hn.2.2.2.2.2.2.1).exists.choose_spec
  have hupper : 0 < upper := by dsimp [upper]; positivity
  refine ⟨k / upper, k / b, upper, div_pos hk hupper, div_pos hk hb, hupper, ?_⟩
  filter_upwards [hshift', htarget, target_scale_small hp.1] with n hn ht hr1
  obtain ⟨_, _, hq, hr, hα₀, _, _, _, hqr, hqdisk, _⟩ := ht
  refine ⟨by simp [RescaledHistory.startTime, hp.2.1], ?_⟩
  intro w hw
  let V := (h.levels.history n).level
  let Y := h.terminalChart n w
  have hchart : h.terminalChart n = A h.targetCoord h.targetPhase h.q (h.r n) := by
    simp [RescaledHistory.terminalChart, hp.2.1, RescaledHistory.referenceChart]
  have hY : Y ∈ V (j n) := hn.1 ⟨w, Metric.ball_subset_ball (by linarith : a / 2 ≤ a) hw, rfl⟩
  have hsub : V (j n) ⊆ V 0 := (YeChenII.LevelHistorySequence.history_system h.levels n).1 (Nat.zero_le _)
  have hY0 := hsub hY
  have hq0 : h.q ∈ V 0 := by
    apply hqdisk
    refine ⟨0, by simpa using (show 0 ≤ 4 * h.α₀ by positivity), ?_⟩
    simpa [DiskSpec.A] using rotationAt_center h.targetCoord h.targetPhase h.q hq
  have hcY := (hcmp n (j n)).2 Y hY
  have hcq := (hcmp n 0).2 h.q hq0
  have hmg (p : S) (hp' : p ∉ h.terminalChart n '' D v a) : k * h.r n ≤ d# Y p := by
    rw [hchart] at hp'
    simpa [Y, hchart] using hmargin h.targetCoord h.targetPhase h.q (h.r n) hr hr1 w hw p hp'
  have hloδ : k * h.r n ≤ δ (V (j n)) Y :=
    le_boundary (hcmp n (j n)).1 fun p hp' => hmg p fun hmem => hp' (hn.1 hmem)
  have hmid : δ (V (j n)) Y ≤ δ (V 0) Y := by
    rw [boundary_eq_infDist, boundary_eq_infDist]
    exact Metric.infDist_le_infDist_of_subset (compl_subset_compl.mpr hsub) (hcmp n 0).1
  have hwB : ‖w‖ ≤ B := by
    have hw' : ‖w - v‖ < a / 2 := by simpa [DiskSpec.disk, dist_eq_norm] using hw
    have hh := norm_add_le (w - v) v
    rw [sub_add_cancel] at hh
    dsimp [B]
    linarith
  have hdist : d# Y h.q ≤ B * h.r n := by
    rw [spherical_symm Y h.q]
    change d# h.q (h.terminalChart n w) ≤ _
    rw [hchart, physicalChart_dist _ _ _ hq _ hr]
    exact (Real.arctan_le_self (by positivity)).trans
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hwB hr.le)
  have hhiδ : δ (V (j n)) Y ≤ (b * up + B) * h.r n := by
    have hδq := hcq.2.trans (mul_le_mul_of_nonneg_left hqr hb.le)
    linarith [hmid.trans (boundary_lipschitz (V 0) Y h.q), hdist]
  have hhi : R (V (j n)) Y ≤ upper * h.r n := by
    dsimp [upper]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hl).mpr (by linarith [hcY.1, hhiδ])
  refine ⟨hY, ?_, hhi, ?_⟩
  · rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hb).mpr (by linarith [hloδ.trans hcY.2])
  · intro c i hi _ hcut
    have hd := hmg _ (hn.2.2 c i hi hcut)
    rw [spherical_symm Y (f^ f i c.val)] at hd
    calc
      _ ≤ (k / upper) * (upper * h.r n) :=
        mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = k * h.r n := by field_simp
      _ ≤ _ := hd

private theorem smaller_endpoint {v : ℂ} {coord : SphereCoordinate} {phase : DiskSpec.UnitPhase}
    {y : ℕ → S} {s : ℕ → ℝ} {start : ℕ}
    (hs : IsSmallerRescaledHistory h) (ht : h.terminal = .smallerScale coord phase y s start) :
    ∃ η lower upper : ℝ, 0 < η ∧ 0 < lower ∧ 0 < upper ∧
      ∀ᶠ n in U u, h.startTime ≤ (h.levels.history n).length ∧
        ∀ w ∈ D v ((2 : ℝ) / 2),
          EndpointTests h (fun _ => 0) n (h.terminalChart n w) η lower upper := by
  have hs' := hs.2
  rw [ht] at hs'
  obtain ⟨_, hy, hsmall, hstart, η₀, hη₀, hearly⟩ := hs'
  have hstart' : ∀ᶠ n in U u, h.startTime ≤ (h.levels.history n).length := by
    rcases hstart with hs0 | ⟨_, hs1⟩
    · simp [RescaledHistory.startTime, ht, hs0]
    · simpa [RescaledHistory.startTime, ht] using hs1.mono (fun _ hn => hn.1)
  obtain ⟨l, b, hl, hb, hcmp⟩ := level_bounds h
  obtain ⟨lo, up, htarget⟩ := hs.1.2.2.2.2.2.1
  let : NeBot (U u) := inferInstanceAs (NeBot u.val.toFilter)
  have hlo : 0 < lo := (htarget.mono fun _ hn => hn.2.2.2.2.2.1).exists.choose_spec
  have hup : 0 < up := (htarget.mono fun _ hn => hn.2.2.2.2.2.2.1).exists.choose_spec
  let B := ‖v‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let e := min (l * lo / 2) (η₀ / 2)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  let upper := (b * up + e) / l
  have hupper : 0 < upper := by dsimp [upper]; positivity
  refine ⟨(η₀ / 2) / upper, (l * lo / 2) / b, upper,
    by positivity, by positivity, hupper, ?_⟩
  filter_upwards [hy, hsmall.2.bound (div_pos he hB), hstart', hearly, htarget] with n hyn hsn hst hen htgt
  obtain ⟨_, _, hq, hr, hα, _, _, _, _, hsub, hcomp⟩ := htgt
  refine ⟨hst, ?_⟩
  intro w hw
  let V := (h.levels.history n).level 0
  let Y := h.terminalChart n w
  have hyDisk : y n ∈ A h.targetCoord h.targetPhase h.q (h.r n) ''
      Metric.closedBall (0 : ℂ) (4 * h.α₀) := by
    obtain ⟨z, hz, hz'⟩ := hyn.2.1
    exact ⟨z, Metric.closedBall_subset_closedBall (by linarith) hz, hz'⟩
  have hyV : y n ∈ V := hsub hyDisk
  have hyRadius := hcomp (y n) hyDisk
  have hδy := (hcmp n 0).2 (y n) hyV
  have hloδ : (l * lo) * h.r n ≤ δ V (y n) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hyRadius.1 hl.le).trans hδy.1
  have hhiδ : δ V (y n) ≤ (b * up) * h.r n := by
    rw [mul_assoc]
    exact hδy.2.trans (mul_le_mul_of_nonneg_left hyRadius.2 hb.le)
  have hwB : ‖w‖ ≤ B := by
    have hw' : ‖w - v‖ < 1 := by simpa [DiskSpec.disk, dist_eq_norm] using hw
    have hh := norm_add_le (w - v) v
    rw [sub_add_cancel] at hh
    dsimp [B]
    linarith
  have hd : d# (y n) Y ≤ e * h.r n := by
    change d# (y n) (h.terminalChart n w) ≤ _
    simp only [RescaledHistory.terminalChart, ht]
    rw [physicalChart_dist coord phase _ hyn.1 _ hyn.2.2]
    have hsNorm := hsn
    simp only [Real.norm_eq_abs, abs_of_pos hyn.2.2, abs_of_pos hr] at hsNorm
    calc
      _ ≤ s n * ‖w‖ := Real.arctan_le_self (mul_nonneg hyn.2.2.le (norm_nonneg _))
      _ ≤ s n * B := mul_le_mul_of_nonneg_left hwB hyn.2.2.le
      _ ≤ _ := (mul_le_mul_of_nonneg_right hsNorm hB.le).trans_eq (by field_simp)
  have he₁ : e ≤ l * lo / 2 := min_le_left _ _
  have he₂ : e ≤ η₀ / 2 := min_le_right _ _
  have hyMargin : (l * lo / 2) * h.r n ≤ δ V Y := by
    have hsmall := hd.trans (mul_le_mul_of_nonneg_right he₁ hr.le)
    linarith [boundary_lipschitz V (y n) Y]
  have hY : Y ∈ V := by
    by_contra hY
    have hz : δ V Y ≤ 0 := by
      rw [boundary_eq_infDist, Metric.infDist_zero_of_mem hY]
    exact (not_le_of_gt (mul_pos (by positivity : 0 < l * lo / 2) hr)) (hyMargin.trans hz)
  have hdist' : d# Y (y n) ≤ e * h.r n := by
    simpa only [← sphericalSpace_dist, dist_comm Y (y n)] using hd
  have hhiY : δ V Y ≤ (b * up + e) * h.r n := by
    linarith [boundary_lipschitz V Y (y n)]
  have hδY := (hcmp n 0).2 Y hY
  have hhigh : R V Y ≤ upper * h.r n := by
    dsimp [upper]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hl).mpr (by linarith [hδY.1, hhiY])
  refine ⟨hY, ?_, hhigh, ?_⟩
  · rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hb).mpr (by linarith [hyMargin.trans hδY.2])
  · intro c i hi hiN hcut
    have hc : (i : ℕ∞) < h.cutoffs n c := by
      change (i : ℕ∞) < h.cutoffs n c - 0 at hcut
      simpa using hcut
    have hN : i ≤ (h.levels.history n).length - start := by
      simpa [RescaledHistory.startTime, ht] using hiN
    have hearly' := hen c i hi hN hc
    have htriangle : d# (f^ f i c.val) (y n) ≤ d# (f^ f i c.val) Y + d# Y (y n) := by
      simpa only [← sphericalSpace_dist] using dist_triangle (f^ f i c.val) Y (y n)
    calc
      _ ≤ ((η₀ / 2) / upper) * (upper * h.r n) :=
        mul_le_mul_of_nonneg_left hhigh (by positivity)
      _ = (η₀ / 2) * h.r n := by field_simp
      _ ≤ _ := by linarith [hdist'.trans (mul_le_mul_of_nonneg_right he₂ hr.le)]

private theorem assemble {data : RadialData h} {θ a : ℝ} {v' : ℂ} {j : ℕ → ℕ}
    (hh : HasRescaledHistory h) (ha : 0 < a)
    (hv : Tendsto (fun t => h.F (data.sourcePoint θ t)) (𝓝[<] (1 : ℝ)) (𝓝 v'))
    {ε : ℝ} (hε : 0 < ε)
    (hclear : ∀ t ∈ Ico (0 : ℝ) 1, ∀ Z : ℕ → ℂ, Tendsto Z (U u) (𝓝 (data.sourcePoint θ t)) →
      ∀ᶠ n in U u, ∀ l, h.startTime ≤ l → l < (h.levels.history n).length →
        ∀ c : HistoryCriticalPoint f,
          ε * (h.units n c).val ≤ d# (f^ f l (h.sourceChart n (Z n))) c.val)
    {η lower upper : ℝ}
    (hη : 0 < η) (hlower : 0 < lower) (hupper : 0 < upper)
    (hgeom : ∀ᶠ n in U u, h.startTime ≤ (h.levels.history n).length ∧
      ∀ w ∈ D v' (a / 2), EndpointTests h j n (h.terminalChart n w) η lower upper) :
    ∃ η ε lower upper : ℝ, 0 < η ∧ 0 < ε ∧ 0 < lower ∧ 0 < upper ∧
      ∃ t₀ ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ioo t₀ 1,
        ∃ Z : ℕ → ℂ, Tendsto Z (U u) (𝓝 (data.sourcePoint θ t)) ∧
          ∀ᶠ n in U u,
            let H := h.levels.history n
            let V := fun i => H.level (j n + i)
            let N := H.length
            h.startTime ≤ N ∧ h.sourceChart n (Z n) ∈ J f ∧
            ∃ H' : BackwardHistory f V (N - h.startTime),
              (∀ i, H'.mark i = f^ f (N - i.val) (h.sourceChart n (Z n))) ∧
              lower * h.r n ≤ historyRadius H' 0 ∧ historyRadius H' 0 ≤ upper * h.r n ∧
              HasHistoryClearance H' η ε (shiftHistoryCutoffs (j n) (h.cutoffs n)) (h.units n) := by
  have hnear := hv.eventually (Metric.ball_mem_nhds v' (by linarith : 0 < a / 2))
  obtain ⟨t₁, ht₁, hnear'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hnear
  refine ⟨η, ε, lower, upper, hη, hε, hlower, hupper, max t₁ 0, ⟨le_max_right _ _, max_lt ht₁ zero_lt_one⟩, ?_⟩
  intro t ht
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨(le_max_right t₁ 0).trans ht.1.le, ht.2⟩
  have hFnear : h.F (data.sourcePoint θ t) ∈ D v' (a / 2) :=
    hnear' ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
  obtain ⟨Z, hZ, hJ⟩ := juliaPoints h hh (data.sourcePoint θ t)
  obtain ⟨hFn, hreal⟩ := moving_prefix hh (radial_mem data θ ht') hZ
  have hw := hFn.eventually (Metric.isOpen_ball.mem_nhds hFnear)
  obtain ⟨_, _, hcuts⟩ := hh.2.1
  refine ⟨Z, hZ, ?_⟩
  filter_upwards [hgeom, hJ, hreal, hw, hclear t ht' Z hZ, hcuts] with n hg hj hphysical hW hclr hcutoff
  let H := h.levels.history n
  let x := h.sourceChart n (Z n)
  let Y := f^ f H.length x
  have hY : Y = h.terminalChart n (h.prefix 0 n (Z n)) := by
    simpa [Y, x, H, RescaledHistory.physicalPrefix] using hphysical
  have htest := hg.2 _ hW
  rw [← hY] at htest
  obtain ⟨hmem, hlo, hhi, hearly⟩ := htest
  let hsys := YeChenII.LevelHistorySequence.history_system h.levels n
  obtain ⟨H', hmarks⟩ := build_history hsys H.admissible.1 hg.1 hj hmem
  have h0 : H'.mark 0 = Y := by simpa [Y] using hmarks 0
  have hrad : historyRadius H' 0 = R (H.level (j n)) Y := by
    change R (H.level (j n + 0)) (H'.mark 0) = _
    rw [Nat.add_zero, h0]
  refine ⟨hg.1, hj, H', hmarks, hrad ▸ hlo, hrad ▸ hhi, hη, hε, ?_⟩
  intro i hi c
  constructor
  · intro hc
    change η * R (H.level (j n + 0)) (H'.mark 0) ≤ d# (f^ f i.val c.val) (H'.mark 0)
    rw [Nat.add_zero, h0]
    exact hearly c i.val hi (Nat.le_of_lt_succ i.isLt) hc
  · intro hc
    have hN : i.val ≤ H.length - h.startTime := Nat.le_of_lt_succ i.isLt
    have hsN : h.startTime ≤ H.length := hg.1
    have hfirst : h.startTime ≤ H.length - i.val := by omega
    have hlast : H.length - i.val < H.length := by
      have hipos : 0 < i.val := hi
      omega
    rw [hmarks i]
    exact ⟨hclr (H.length - i.val) hfirst hlast c,
      (shiftHistoryCutoffBounds hsys (h.cutoffs n) (h.units n) hcutoff.2 (j n) c).2.2 i.val hc⟩

theorem clearHistories : HiRayHistoriesSpec.rayClearHistories_type := by
  intro d f u h data α θ hscale hα hbad M hM hradial
  obtain ⟨_, _, v, _, hv, _, hshift⟩ := hbad
  have hh : HasRescaledHistory h := hscale.elim And.left And.left
  obtain ⟨ε, hε, hclear⟩ := spherical_clearance hh hM hradial
  rcases hscale with hp | hs
  · rw [hp.2.1] at hshift
    obtain ⟨a, ha, j, hj⟩ := hshift
    obtain ⟨hj', η, lower, upper, hη, hlower, hupper, hgeom⟩ :=
      positive_endpoint hp (hα hp.2.1) ha hj
    refine ⟨v, a, j, hv, ?_, assemble hh ha hv hε hclear hη hlower hupper hgeom⟩
    simpa only [hp.2.1] using And.intro ha hj'
  · cases ht : h.terminal with
    | positiveScale =>
      have hcontra := hs.2
      rw [ht] at hcontra
      exact hcontra.elim
    | smallerScale coord phase y s start =>
      obtain ⟨η, lower, upper, hη, hlower, hupper, hgeom⟩ := smaller_endpoint (v := v) hs ht
      refine ⟨v, 2, fun _ => 0, hv, ?_, assemble hh (by norm_num) hv hε hclear hη hlower hupper hgeom⟩
      rfl

end RayHistories

theorem rayJuliaPoints : HiRayHistoriesSpec.rayJuliaPoints_type := RayHistories.juliaPoints

theorem rayClearHistories : HiRayHistoriesSpec.rayClearHistories_type := RayHistories.clearHistories

end YeChenII
