import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrFlight
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiFlightLimit
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiFlightClear
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Chart
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.MetricSpace.HausdorffDistance
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrPositive
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrSmall

open Filter Set Function
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

namespace YeChenII

open AngularSpec CoefficientSpec CompactConvergenceSpec CoverdefsSpec DiskSpec
open HiFlightDataSpec HiLevelSequenceSpec HiPrependedSpec HiRescaledSpec HiTargetDefsSpec
open HistorySpec KerneldefsSpec LimitSpec RatdefsSpec TrFlightSpec

local notation "ratIterate" => RatdefsSpec.ratIterate
local notation "A" => DiskSpec.A
local notation "sphereSphericalDeriv" => DiskSpec.sphereSphericalDeriv
local notation "planeSphericalDeriv" => DiskSpec.planeSphericalDeriv
local notation "chartInverse" => LimitSpec.chartInverse
local notation "chartInverseDomain" => LimitSpec.chartInverseDomain

open private flightLevels_hyperbolic radius_positive from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPrepended
open private thicknessData from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
attribute [local instance] sphericalSpace

/-- Zero cutoffs make the early test vacuous and put the sole finite-cutoff
radius test at level zero. -/
theorem criticalFlightZeroCutoffs_conditional : criticalFlightZeroCutoffs_type := by
  intro d f u levels s chart α₀ hbounds
  obtain ⟨C, hC, hb⟩ := hbounds
  refine ⟨⟨C, hC, hb.mono fun n hn => ⟨fun c => (hn c).2, ?_⟩⟩, ?_⟩
  · intro c k hk
    change (0 : ℕ∞) = (k : ℕ∞) at hk
    have he : k = 0 := by exact_mod_cast hk.symm
    subst k
    exact (hn c).1
  · exact Eventually.of_forall fun n c i hi hik => (not_lt_of_ge bot_le hik).elim

/-- For the zero ordinary radius choice, all distances in the minimum
are positive because each of the intermediate marks belongs to level zero. -/
theorem criticalFlightZeroRadiusUnit_conditional : criticalFlightZeroRadiusUnit_type := by
  intro d f u a
  obtain ⟨_, _, hlevels⟩ := thicknessData a.levels.uniform_thickness
  filter_upwards [a.critical_source] with n hn c hc
  let h := a.levels.history n
  let D : Set ℝ := {v | ∃ i : ℕ, 1 ≤ i ∧ i < h.length ∧
    v = sphericalDist (ratIterate f i a.p.val) c.val}
  change ∃ s : ℝ, IsLeast (insert 1 D) s ∧ 0 < s ∧ s ≤ 1 ∧
    coveringRadius (h.level 0) c.val ≤ s ∧
    ∀ i : ℕ, 1 ≤ i → i < h.length → s ≤ sphericalDist (ratIterate f i a.p.val) c.val
  have hpos (i : ℕ) (hi : i < h.length) :
      0 < sphericalDist (ratIterate f i a.p.val) c.val := by
    let j : Fin (h.length + 1) := ⟨h.length - i, by omega⟩
    have hj : h.length - j.val = i := by dsimp [j]; omega
    have hm : h.mark j = ratIterate f i a.p.val := by
      change ratIterate f (h.length - j.val) (a.levels.history n).source = _
      rw [hj, hn]
    have hmem := LevelHistory.mark_mem_level h j
    have hanti := (LevelHistorySequence.history_system a.levels n).1
    have hm₀ : ratIterate f i a.p.val ∈ h.level 0 :=
      hm ▸ hanti (Nat.zero_le j.val) hmem
    have hne : ratIterate f i a.p.val ≠ c.val := by
      intro he
      have hU := hlevels (h.level 0) ⟨(n, h.base), rfl⟩
      have hh := radius_positive hU.1 (he ▸ hm₀)
      exact (ne_of_gt hh) hc
    rw [← sphericalSpace_dist]
    exact dist_pos.mpr hne
  have hfin : D.Finite := by
    apply ((Set.finite_lt_nat h.length).image
      (fun i => sphericalDist (ratIterate f i a.p.val) c.val)).subset
    rintro _ ⟨i, -, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  obtain ⟨s, hs⟩ := (hfin.insert 1).isCompact.exists_isLeast (insert_nonempty 1 D)
  have hspos : 0 < s := by
    rcases hs.1 with hOne | ⟨i, -, hi, hEq⟩
    · rw [hOne]
      exact zero_lt_one
    · rw [hEq]
      exact hpos i hi
  exact ⟨s, hs, hspos, hs.2 (mem_insert 1 D), (by change coveringRadius (h.level 0) c.val = 0 at hc; rw [hc]; exact hspos.le),
    fun i hi hiM => hs.2 (mem_insert_of_mem _ ⟨i, hi, hiM, rfl⟩)⟩

private theorem flight_width_lower {u : FreeUltrafilter} {w r : ℕ → ℝ}
    (hw : ∀ᶠ n in freeFilter u, 0 < w n) (hr : ∀ᶠ n in freeFilter u, 0 < r n)
    (hn : ¬ ScaleIsLittleO (freeFilter u) w r) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in freeFilter u, b * r n ≤ w n := by
  by_contra h
  apply hn
  refine ⟨hr, Asymptotics.isLittleO_iff.mpr fun b hb => ?_⟩
  have hc : ¬ ∀ᶠ n in freeFilter u, b * r n ≤ w n := fun he => h ⟨b, hb, he⟩
  have he : ∀ᶠ n in freeFilter u, ¬ b * r n ≤ w n :=
    Ultrafilter.eventually_not.2 hc
  filter_upwards [he, hw, hr] with n hn hwₙ hrₙ
  simpa only [Real.norm_eq_abs, abs_of_pos hwₙ, abs_of_pos hrₙ] using
    (lt_of_not_ge hn).le

/-- Extend the source mark and length on the large set where the incoming
witness belongs to the chosen levels. -/
private def flightMark {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) (n : ℕ) :
    {p : ℕ × S // 0 < p.1 ∧ p.2 ∈ DynSpec.juliaSet f ∧
      p.2 ∈ (a.levels.history n).level p.1} := by
  classical
  let h := a.levels.history n
  exact if hx : a.source n ∈ DynSpec.juliaSet f ∧ a.source n ∈ h.level (a.totalLength n) then
    ⟨(a.totalLength n, a.source n), Nat.lt_of_lt_of_le h.length_pos (Nat.le_add_left _ _), hx⟩
  else ⟨(h.length, h.source), h.length_pos, h.source_mem_julia, h.source_mem_level⟩

private def flightLevels {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) : HiLevelSequenceSpec.LevelHistorySequence f u :=
  { a.levels with history := fun n =>
    { a.levels.history n with
      length := (flightMark a n).val.1
      source := (flightMark a n).val.2
      length_pos := (flightMark a n).property.1
      source_mem_julia := (flightMark a n).property.2.1
      source_mem_level := (flightMark a n).property.2.2 } }

private theorem flightLevels_agree {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) :
    ∀ᶠ n in freeFilter u, ((flightLevels a).history n).source = a.source n ∧
      ((flightLevels a).history n).length = a.totalLength n :=
  (prependedGeometry a).1.mono fun n hn => by
    have hh : a.source n ∈ (a.levels.history n).level (a.totalLength n) := hn.2.1
    simp [flightLevels, flightMark, hn.1, hh]

private theorem flightLevels_target {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) :
    HasTransferTarget (flightLevels a) a.qCoord a.qPhase a.q.val a.r a.α₀ ∧
      HiLevelSequenceSpec.HasTransferCutoffs (flightLevels a) a.cutoffs a.units :=
  ⟨a.target, a.late⟩

open private physicalHolomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnKernel
open private physicalChart_injective from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private physical_center from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private scaledChart_surjective scaledChart_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.KernelDistance

private theorem flight_kernel {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) (c : SphereCoordinate) (v : UnitPhase) :
    ∃ E : Set S, IsClosed E ∧ TendstoSphericalHausdorff (freeFilter u)
      (fun n => scaledComplement c v (a.source n) (prependedRadius a n)
        (a.toCriticalFlightSegment.level n (a.totalLength n))) E := by
  classical
  obtain ⟨_, _, hlevels⟩ := flightLevels_hyperbolic a
  let K (n : ℕ) := scaledComplement c v (a.source n) (prependedRadius a n)
    (a.toCriticalFlightSegment.level n (a.totalLength n))
  let Q (n : ℕ) : TopologicalSpace.NonemptyCompacts S :=
    if hn : 0 < prependedRadius a n then
      { carrier := K n
        isCompact' := ((hlevels n (a.totalLength n)).1.1.isClosed_compl.preimage
          (scaledChart_continuous c v (a.source n) hn)).isCompact
        nonempty' := (hlevels n (a.totalLength n)).2.1.preimage (scaledChart_surjective c v (a.source n) hn) }
    else { carrier := {sphereInfty}, isCompact' := isCompact_singleton, nonempty' := singleton_nonempty _ }
  let J := Ultrafilter.map Q u.val
  let E := J.lim
  have hQ : Tendsto Q (freeFilter u) (𝓝 E) := J.le_nhds_lim
  have hlarge : ∀ᶠ n in freeFilter u, (Q n : Set S) = K n :=
    (prependedGeometry a).1.mono fun n hn => by dsimp only [Q]; rw [dite_eq_left hn.2.2.2]; rfl
  refine ⟨E, E.isCompact.isClosed, fun ε hε => ?_⟩
  filter_upwards [hlarge, Metric.tendsto_nhds.mp hQ ε hε] with n hKn hn
  rw [TopologicalSpace.NonemptyCompacts.dist_eq] at hn
  have hfin : Metric.hausdorffEDist (Q n : Set S) (E : Set S) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (Q n).nonempty E.nonempty
      (Q n).isCompact.isBounded E.isCompact.isBounded
  change (∀ p ∈ K n, ∃ q ∈ (E : Set S), sphericalDist p q < ε) ∧
    (∀ q ∈ (E : Set S), ∃ p ∈ K n, sphericalDist q p < ε)
  rw [← hKn]
  exact ⟨fun p hp => by simpa only [sphericalSpace_dist] using
      Metric.exists_dist_lt_of_hausdorffDist_lt hp hn hfin,
    fun q hq => by simpa only [sphericalSpace_dist, dist_comm] using
      Metric.exists_dist_lt_of_hausdorffDist_lt' hq hn hfin⟩

private def flightRescaled {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) (c : SphereCoordinate) (v ω : UnitPhase)
    (E : Set S) (F : ℂ → ℂ) (terminal : RescaledTerminal) : RescaledHistory f u where
  levels := flightLevels a
  field := a.μ
  units := a.units
  cutoffs := a.cutoffs
  sourceCoord := c
  sourcePhase := v
  targetCoord := a.qCoord
  targetPhase := a.qPhase
  q := a.q.val
  r := a.r
  α₀ := a.α₀
  terminal := terminal
  complementLimit := E
  F := F
  ω := ω

private theorem flightRescaled_source {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) (c : SphereCoordinate) (v ω : UnitPhase)
    (E : Set S) (F : ℂ → ℂ) (τ : RescaledTerminal) :
    let h := flightRescaled a c v ω E F τ
    ∀ᶠ n in freeFilter u, (h.levels.history n).source = a.source n ∧
      (h.levels.history n).length = a.totalLength n ∧ HiRescaledSpec.RescaledHistory.sourceScale h n = prependedRadius a n := by
  intro h
  filter_upwards [flightLevels_agree a] with n hn
  refine ⟨hn.1, hn.2, ?_⟩
  change coveringRadius (((flightLevels a).history n).level ((flightLevels a).history n).length)
      (ratIterate f (((flightLevels a).history n).length - ((flightLevels a).history n).length)
        ((flightLevels a).history n).source) = prependedRadius a n
  simp only [Nat.sub_self, RatdefsSpec.ratIterate, hn.1, hn.2, prependedRadius]
  rfl

private theorem flightRescaled_past {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) (c : SphereCoordinate) (v ω : UnitPhase)
    (E : Set S) (F : ℂ → ℂ) (τ : RescaledTerminal)
    (ht : HiRescaledSpec.RescaledHistory.startTime (flightRescaled a c v ω E F τ) = a.firstClearanceTime)
    {z : ℂ} (hz : z ∈ pointedKernel E) (hreg : deriv F z ≠ 0)
    {γ : ℝ} (hγ : 0 < γ)
    (hclear : ∀ᶠ n in freeFilter u, ∀ i : ℕ, a.firstClearanceTime ≤ i →
      i < a.totalLength n → ∀ k : HistoryCriticalPoint f,
        γ * (a.units n k).val ≤ sphericalDist
          (ratIterate f i (A c v (a.source n) (prependedRadius a n) z)) k.val) :
    HasRescaledPastClearance (flightRescaled a c v ω E F τ) := by
  refine ⟨z, hz, hreg, γ, hγ, ?_⟩
  filter_upwards [hclear, flightRescaled_source a c v ω E F τ] with n hn ha
  intro i hi hiN k
  rw [ht] at hi
  rw [ha.2.1] at hiN
  have hc := hn i hi hiN k
  rw [HiRescaledSpec.RescaledHistory.sourceChart, ha.1, ha.2.2]
  exact hc

open private landing_in_chart from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiCriticalSuffix

private theorem flightRescaled_small {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) (c : SphereCoordinate) (v ω yPhase : UnitPhase)
    (E : Set S) (F : ℂ → ℂ)
    (hw : ∀ᶠ n in freeFilter u, 0 < a.toCriticalFlightSegment.suffixWidth n)
    (hsmall : ScaleIsLittleO (freeFilter u) a.toCriticalFlightSegment.suffixWidth a.r)
    (hh : HasRescaledHistory (flightRescaled a c v ω E F
      (.smallerScale a.qCoord yPhase a.toCriticalFlightSegment.landing
        a.toCriticalFlightSegment.suffixWidth a.firstClearanceTime))) :
    IsSmallerRescaledHistory (flightRescaled a c v ω E F
      (.smallerScale a.qCoord yPhase a.toCriticalFlightSegment.landing
        a.toCriticalFlightSegment.suffixWidth a.firstClearanceTime)) := by
  letI : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨_, _, η, _, _, hη, hm⟩ := transferTargetMargin a.levels a.qCoord a.qPhase a.q.val
    a.r a.α₀ a.cutoffs a.toCriticalFlightSegment.landing a.landingCoords a.varpi
    a.target a.early a.landing_eq a.landing_tendsto a.varpi_mem
  obtain ⟨_, _, htarget⟩ := a.target
  have hq := (htarget.exists.choose_spec).2.2.1
  have hball := a.landing_tendsto.eventually (Metric.isOpen_ball.mem_nhds a.varpi_mem)
  refine ⟨hh, hq, ?_, hsmall, ?_, ⟨η, hη, ?_⟩⟩
  · filter_upwards [(landing_in_chart a).2, hw, hball, a.landing_eq] with n hy hwn hb he
    exact ⟨hy, ⟨a.landingCoords n, Metric.ball_subset_closedBall hb, he⟩, hwn⟩
  · cases h : a.witnessPrefix with
    | none =>
      refine Or.inr ⟨by simp [CriticalFlightData.firstClearanceTime, h], ?_⟩
      filter_upwards [flightLevels_agree a] with n hn
      change a.firstClearanceTime ≤ ((flightLevels a).history n).length ∧
        ((flightLevels a).history n).source ∈ DegreeDefsSpec.criticalSet univ f.val
      rw [hn.1, hn.2]
      simp only [CriticalFlightData.firstClearanceTime, h]
      exact ⟨Nat.lt_of_lt_of_le (a.levels.history n).length_pos (Nat.le_add_left _ _),
        by simpa only [CriticalFlightData.source, h] using a.p.property⟩
    | some b => exact Or.inl (by simp [CriticalFlightData.firstClearanceTime, h])
  · exact hm.mono fun n hn c i hi _ hic => hn.2.2.2.2 c i hi hic


open MeasureTheory GermSpec
open private chartInverse_left chartInverse_right coordinateMap_holomorphic moving_point_limit
  flightCompactSource flightFullConvergence iterate_split doubleOrder from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiFlightLimit
open private prefix_bounded prefix_derivative_lower bounded_holomorphic_ultralimit
  univalent_limit_on_smaller_disk prepended_iterate_holomorphic lebesgueValue_of_flight
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPrepended
open private physical_derivative from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness

private theorem flightSourceChart {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) :
    ∃ (c : SphereCoordinate) (v ω : UnitPhase),
      (∃ x ∈ (sphereCoordinate c).source, Tendsto a.source (freeFilter u) (𝓝 x)) ∧
      (∀ᶠ n in freeFilter u, a.source n ∈ (sphereCoordinate c).source) ∧
      CoefficientTendstoLocallyL1 (freeFilter u) (fun _ => univ)
        (fun n => planeSphereBeltramiPull (A c v (a.source n) (prependedRadius a n)) a.μ)
        univ (fun _ => (ω : ℂ)) := by
  have hcase := a.source_case
  obtain ⟨_, hρ, hg⟩ := prependedGeometry a
  cases h : a.witnessPrefix with
  | none =>
    rw [h] at hcase hg
    obtain ⟨ω, hω⟩ := hcase
    have hx (n : ℕ) : a.source n = a.p.val := by simp [CriticalFlightData.source, h]
    refine ⟨a.pCoord, a.pPhase, ω, ⟨a.p.val, a.p_in_chart, ?_⟩,
      Eventually.of_forall fun n => hx n ▸ a.p_in_chart, ?_⟩
    · exact tendsto_const_nhds.congr (fun n => (hx n).symm)
    · simpa only [hg, hx] using hω
  | some b =>
    rw [h] at hg
    obtain ⟨_, hbig⟩ := hg
    obtain ⟨c, ω, hω⟩ := lebesgueValue_of_flight a.xStar_lebesgue
    have hd := hbig.2.trans_tendsto hρ
    have hx : Tendsto a.source (freeFilter u) (𝓝 a.xStar) :=
      tendsto_iff_dist_tendsto_zero.mpr (by simpa only [sphericalSpace_dist] using hd)
    have hc := hx.eventually (((localPhysicalRotations.2 c ω).1).mem_nhds hω.1)
    let v : UnitPhase := ⟨1, norm_one⟩
    refine ⟨c, v, ω, ⟨a.xStar, hω.1, hx⟩, hc, ?_⟩
    simpa [v, CoefficientSpec.beltramiPullValue] using
      lebesgueMark_blowup (freeFilter u) c v a.μ a.xStar (ω : ℂ)
        a.normalized.2 hω ω.property a.source (prependedRadius a) hc hρ hbig

/-- Convergence of the incoming prefix in the selected source chart. -/
private theorem flightPrefixConvergence {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) (c : SphereCoordinate) (v : UnitPhase)
    (hc : ∀ᶠ n in freeFilter u, a.source n ∈ (sphereCoordinate c).source) :
    let P := fun n => A a.pCoord a.pPhase a.p.val (a.toCriticalFlightSegment.sourceRadius n)
    let Sₙ := fun n => A c v (a.source n) (prependedRadius a n)
    let H := fun n => ratIterate f (a.prefixLength n) ∘ Sₙ n
    let D := fun n => H n ⁻¹' chartInverseDomain univ (P n)
    let G := fun n => chartInverse univ (P n) ∘ H n
    ∃ R : ℝ, ∃ g : ℂ → ℂ, 0 < R ∧ g 0 = 0 ∧ UnivalentOn (disk 0 R) g ∧
      HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u) D G (disk 0 R) g ∧
      ∀ᶠ n in freeFilter u, UnivalentOn (disk 0 R) (G n) := by
  intro P Sₙ H D G
  letI : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨R, C, hR, hC, hbound⟩ := prefix_bounded a c v hc
  obtain ⟨κ, hκ, hκn⟩ := prefix_derivative_lower a
  have hpos := (criticalFlightRegularSource a).1.mono fun _ h => h.1
  have hactual : ∀ᶠ n in freeFilter u, Holomorphic (M := .plane) (N := .plane) (D n) (G n) ∧
      disk 0 R ⊆ D n ∧ G n 0 = 0 ∧ κ ≤ ‖deriv (G n) 0‖ ∧
      ∀ z ∈ disk 0 R, ‖G n z‖ ≤ C := by
    filter_upwards [hpos, (prependedGeometry a).1, hc, hbound, hκn] with n hs hg hcn hb hlo
    have hS := physicalHolomorphic c v (a.source n) hg.2.2.2
    have hP := physicalHolomorphic a.pCoord a.pPhase a.p.val hs
    have hH := Germs.holomorphic_comp hS (prepended_iterate_holomorphic f (a.prefixLength n))
      (mapsTo_univ _ _)
    have hG : Holomorphic (M := .plane) (N := .plane) (D n) (G n) := by
      have h := coordinateMap_holomorphic hP (physicalChart_injective _ _ _ _ hs) hH isOpen_univ
      rw [univ_inter] at h
      have hd : D n = H n ⁻¹' range (P n) := by
        change H n ⁻¹' (P n '' univ) = _
        rw [image_univ]
      rw [hd]
      exact h
    have hD : disk 0 R ⊆ D n := by
      intro z hz
      obtain ⟨w, _, hw⟩ := hb z hz
      exact ⟨w, mem_univ _, hw⟩
    have hSP : Sₙ n 0 = a.source n := physical_center c v (a.source n) hcn (prependedRadius a n)
    have hPP : P n 0 = a.p.val := physical_center a.pCoord a.pPhase a.p.val a.p_in_chart
      (a.toCriticalFlightSegment.sourceRadius n)
    have hH0 : H n 0 = P n 0 := by
      change ratIterate f (a.prefixLength n) (Sₙ n 0) = _
      exact (congrArg (ratIterate f (a.prefixLength n)) hSP).trans
        (hg.2.2.1.trans hPP.symm)
    have hG0 : G n 0 = 0 := by
      change chartInverse univ (P n) (H n 0) = 0
      rw [hH0]
      exact chartInverse_left hs 0
    have h0 := hD (Metric.mem_ball_self hR)
    have hPG : EqOn (P n ∘ G n) (H n) (D n) := by
      intro z hz
      change H n z ∈ P n '' univ at hz
      exact chartInverse_right (by rwa [image_univ] at hz)
    have hnorm :
        derivativeNorm (M := .plane) (N := .sphere) (P n ∘ G n) 0 =
        derivativeNorm (M := .plane) (N := .sphere) (H n) 0 := by
      have hPGh := Germs.holomorphic_comp hG hP (mapsTo_univ _ _)
      refine tendsto_nhds_unique (Germs.derivative_norm_distance_limit hPGh h0) ?_
      apply (Germs.derivative_norm_distance_limit hH (mem_univ 0)).congr'
      filter_upwards [nhdsWithin_le_nhds (hG.1.mem_nhds h0)] with z hz
      rw [hPG hz, hPG h0]
      rfl
    have hcomp := Germs.derivative_norm_comp hG hP (mapsTo_univ _ _) h0
    have hi := Germs.derivative_norm_comp hS (prepended_iterate_holomorphic f (a.prefixLength n))
      (mapsTo_univ _ _) (mem_univ (0 : ℂ))
    rw [hnorm] at hcomp
    change derivativeNorm (M := .plane) (N := .sphere) (H n) 0 = _ at hi
    rw [hi, hG0] at hcomp
    change sphereSphericalDeriv (ratIterate f (a.prefixLength n)) (Sₙ n 0) *
      planeSphericalDeriv (Sₙ n) 0 = planeSphericalDeriv (P n) 0 * ‖deriv (G n) 0‖ at hcomp
    have hSd : planeSphericalDeriv (Sₙ n) 0 = prependedRadius a n :=
      by
        have hd := physical_derivative c v (a.source n) hcn _ hg.2.2.2 0
        change planeSphericalDeriv (Sₙ n) 0 = _ at hd
        simpa using hd
    have hPd : planeSphericalDeriv (P n) 0 = a.toCriticalFlightSegment.sourceRadius n :=
      by
        have hd := physical_derivative a.pCoord a.pPhase a.p.val a.p_in_chart _ hs 0
        change planeSphericalDeriv (P n) 0 = _ at hd
        simpa using hd
    rw [hSP, hSd, hPd] at hcomp
    refine ⟨hG, hD, hG0, ?_, ?_⟩
    · apply le_of_mul_le_mul_left _ hs
      calc
        a.toCriticalFlightSegment.sourceRadius n * κ =
            κ * a.toCriticalFlightSegment.sourceRadius n := mul_comm _ _
        _ ≤ DiskSpec.sphereSphericalDeriv (ratIterate f (a.prefixLength n)) (a.source n) *
            prependedRadius a n := hlo
        _ = _ := hcomp
    · intro z hz
      obtain ⟨w, hw, he⟩ := hb z hz
      have he' : P n w = H n z := he
      change ‖chartInverse univ (P n) (H n z)‖ ≤ C
      have hleft : chartInverse univ (P n) (P n w) = w :=
        chartInverse_left (c := a.pCoord) (v := a.pPhase) (x := a.p.val) hs w
      rwa [← he', hleft]
  have hlocal : ∀ᶠ n in freeFilter u, HolomorphicOn (disk 0 R) (G n) :=
    hactual.mono fun _ h => ⟨Metric.isOpen_ball, fun z hz => h.1.2 z (h.2.1 hz)⟩
  obtain ⟨g, hg, hlim⟩ := bounded_holomorphic_ultralimit u Metric.isOpen_ball G C hC.le
    ((hlocal.and hactual).mono fun _ hn => ⟨hn.1, hn.2.2.2.2.2⟩)
  obtain ⟨r, hr, hrR, hg0, hgu, huniv⟩ := univalent_limit_on_smaller_disk hR hκ hlocal
    (hactual.mono fun _ h => h.2.2.1) (hactual.mono fun _ h => h.2.2.2.1) hg hlim
  refine ⟨r, g, hr, hg0, hgu, ⟨Metric.isOpen_ball, hactual.mono fun _ h => h.1, ?_, ?_⟩, huniv⟩
  · exact fun _ _ hK => hactual.mono fun _ h => hK.trans ((Metric.ball_subset_ball hrR).trans h.2.1)
  · intro K hK hKr ε hε
    have he := (tendstoLocallyUniformlyOn_iff_forall_isCompact hg.1).mp hlim
      K (hKr.trans (Metric.ball_subset_ball hrR)) hK
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp he ε hε] with n hn z hz
    simpa only [GermSpec.distance, dist_comm] using hn z hz

open private localL1_congr from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiAngleTransport

private theorem flightRescaled_common {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) (c : SphereCoordinate) (v ω : UnitPhase)
    (E : Set S) (F : ℂ → ℂ) (τ : RescaledTerminal)
    (hx : ∃ x ∈ (sphereCoordinate c).source, Tendsto a.source (freeFilter u) (𝓝 x))
    (hc : ∀ᶠ n in freeFilter u, a.source n ∈ (sphereCoordinate c).source)
    (hE : IsClosed E) (hzero : sphereFinite 0 ∉ E)
    (hK : TendstoSphericalHausdorff (freeFilter u)
      (fun n => scaledComplement c v (a.source n) (prependedRadius a n)
        (a.toCriticalFlightSegment.level n (a.totalLength n))) E)
    (hfield : CoefficientTendstoLocallyL1 (freeFilter u) (fun _ => univ)
      (fun n => planeSphereBeltramiPull (A c v (a.source n) (prependedRadius a n)) a.μ)
      univ (fun _ => (ω : ℂ)))
    (hpast : HasRescaledPastClearance (flightRescaled a c v ω E F τ))
    (hF : let h := flightRescaled a c v ω E F τ
      let H := fun n => ratIterate f (a.totalLength n) ∘ A c v (a.source n) (prependedRadius a n)
      HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
        (fun n => H n ⁻¹' range (HiRescaledSpec.RescaledHistory.terminalChart h n))
        (fun n => chartInverse univ (HiRescaledSpec.RescaledHistory.terminalChart h n) ∘ H n) (pointedKernel E) F) :
    HasRescaledHistory (flightRescaled a c v ω E F τ) := by
  letI : (freeFilter u).NeBot := u.val.neBot
  let h := flightRescaled a c v ω E F τ
  have he := flightRescaled_source a c v ω E F τ
  obtain ⟨x, hxc, hxt⟩ := hx
  have hdomain := (flightLevels_target a).1
  have hcut := (flightLevels_target a).2
  have haq : h.field = a.μ := rfl
  have hkp : (HiRescaledSpec.RescaledHistory.kernel h) = pointedKernel E := rfl
  have hsrc (n : ℕ) (hn : (h.levels.history n).source = a.source n ∧
      (h.levels.history n).length = a.totalLength n ∧ HiRescaledSpec.RescaledHistory.sourceScale h n = prependedRadius a n) :
      HiRescaledSpec.RescaledHistory.sourceChart h n = A c v (a.source n) (prependedRadius a n) := by
    rw [HiRescaledSpec.RescaledHistory.sourceChart, hn.1, hn.2.2]
    rfl
  refine ⟨a.normalized, hcut, ⟨x, hxc, hxt.congr' (he.mono fun _ hn => hn.1.symm), ?_⟩,
    ⟨hE, hzero, ?_⟩, ?_, hdomain, ?_, ?_, hpast⟩
  · filter_upwards [he, hc, (prependedGeometry a).1] with n hn hc hg
    exact ⟨hn.1.symm ▸ hc, hn.2.2.symm ▸ hg.2.2.2⟩
  · intro ε hε
    filter_upwards [he, hK ε hε] with n hn hKn
    let K := scaledComplement c v (h.levels.history n).source (HiRescaledSpec.RescaledHistory.sourceScale h n)
      ((h.levels.history n).level (h.levels.history n).length)
    have hKn' : K = scaledComplement c v (a.source n) (prependedRadius a n)
        (a.toCriticalFlightSegment.level n (a.totalLength n)) := by
      dsimp only [K]
      rw [hn.1, hn.2.1, hn.2.2]
      rfl
    change (∀ p ∈ K, ∃ q ∈ E, sphericalDist p q < ε) ∧
      (∀ q ∈ E, ∃ p ∈ K, sphericalDist q p < ε)
    rwa [hKn']
  · exact localL1_congr hfield hfield.1 (Filter.EventuallyEq.rfl) fun K _ _ =>
      he.mono fun n hn => by rw [hsrc n hn, haq]
  · let j : RescaledLagSequence h := ⟨fun _ => 0, Eventually.of_forall fun _ => Nat.zero_le _⟩
    refine ⟨holomorphicLimit hF, j, rfl, ?_, ?_⟩
    · intro K hk hKB
      filter_upwards [he, hF.2.2.1 K hk hKB] with n hn hf
      have hlen : (h.levels.history n).length = a.totalLength n := hn.2.1
      change K ⊆ HiRescaledSpec.RescaledHistory.prefixDomain h 0 n
      simpa only [HiRescaledSpec.RescaledHistory.prefixDomain, HiRescaledSpec.RescaledHistory.physicalPrefix,
        Nat.sub_zero, hsrc n hn, hlen] using hf
    · intro K hk hKB ε hε
      filter_upwards [he, hF.2.2.2 K hk hKB ε hε] with n hn hf
      have hlen : (h.levels.history n).length = a.totalLength n := hn.2.1
      change ∀ x ∈ K, dist (HiRescaledSpec.RescaledHistory.prefix h 0 n x) (F x) < ε
      simpa only [GermSpec.distance, HiRescaledSpec.RescaledHistory.prefix, HiRescaledSpec.RescaledHistory.physicalPrefix,
        Nat.sub_zero, hsrc n hn, hlen] using hf
  · obtain ⟨z, hz, hdz, _⟩ := hpast
    refine ⟨z, hz, ?_⟩
    by_contra! heq
    apply hdz
    have hzB : ∀ᶠ w in 𝓝 z, w ∈ pointedKernel E := hF.1.mem_nhds hz
    have hEq : h.F =ᶠ[𝓝 z] fun _ => h.F z := hzB.mono fun w hw => (heq w hw).symm
    rw [hEq.deriv_eq, deriv_const]

private theorem flightRescaled_witness {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (positive : TrPositiveSpec.rescaledPositiveScale_type)
    (a : CriticalFlightData f u) (c : SphereCoordinate) (v ω : UnitPhase)
    (E : Set S) (F : ℂ → ℂ)
    (hh : HasRescaledHistory (flightRescaled a c v ω E F .positiveScale))
    (hF0 : F 0 = a.varpi) {b : FlightWitnessPrefix} (hb : a.witnessPrefix = some b) :
    ∃ B : ℝ, 8 ≤ B ∧ ∀ᶠ n in freeFilter u, ∃ I : S → S,
      TrDefWitnessSpec.StrongWitness f a.xStar a.q.val (a.r n)
        (flightUnitsOnSphere (a.units n)) B (a.totalLength n) I := by
  classical
  let h := flightRescaled a c v ω E F .positiveScale
  have hp : IsPositiveRescaledHistory h := by
    refine ⟨hh, rfl, ?_, a.early⟩
    simpa [h, flightRescaled, hF0, DiskSpec.disk, Metric.mem_ball] using a.varpi_mem
  have hgeo := (prependedGeometry a).2.2
  rw [hb] at hgeo
  obtain ⟨_, hd⟩ := hgeo
  have hd' : ScaleIsBigO (freeFilter u)
      (fun n => sphericalDist (h.levels.history n).source a.xStar) (HiRescaledSpec.RescaledHistory.sourceScale h) := by
    have he := flightRescaled_source a c v ω E F .positiveScale
    exact ⟨(he.and hd.1).mono fun n hn => hn.1.2.2.symm ▸ hn.2,
      (hd.2.congr' (he.mono fun n hn => by
        change sphericalDist (a.source n) a.xStar = sphericalDist (h.levels.history n).source a.xStar
        exact congrArg (fun z => sphericalDist z a.xStar) hn.1.symm) (he.mono fun n hn => hn.2.2.symm))⟩
  obtain ⟨_, B, hB, hI⟩ := (positive hp).2.2.2 a.xStar hd'
  refine ⟨B, hB, ?_⟩
  filter_upwards [hI, flightLevels_agree a] with n hn hlen
  have hl : (h.levels.history n).length = a.totalLength n := hlen.2
  rw [hl] at hn
  exact hn

open D12Complex.Mobius
open private rotationMatrix rotationMatrix_regular rotationMatrix_map rotationMatrix_continuous
  fractionalCore eventually_denominator from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Chart
open private coordinate_continuousAt from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic

private theorem flight_landing_tendsto {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) :
    Tendsto a.toCriticalFlightSegment.landing (freeFilter u) (𝓝 a.q.val) := by
  letI : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨_, _, htarget⟩ := a.target
  have hq := (htarget.exists.choose_spec).2.2.1
  let V := A a.qCoord a.qPhase a.q.val 1
  have hV := (Germs.holomorphic_iff _ _).mp (physicalHolomorphic a.qCoord a.qPhase a.q.val one_pos)
  have hV0 : V 0 = a.q.val := physical_center _ _ _ hq _
  have hsmall : Tendsto (fun n => (a.r n : ℂ) * a.landingCoords n)
      (freeFilter u) (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto 0).comp (landing_in_chart a).1).mul a.landing_tendsto
  -- The fixed reference rotation sees the physical coordinate rₙ zₙ.
  have h := (hV.2 0 trivial).1.tendsto.comp hsmall
  change Tendsto (V ∘ _) _ (𝓝 (V 0)) at h
  rw [hV0] at h
  apply h.congr'
  filter_upwards [a.landing_eq] with n hn
  simpa only [V, comp_apply, DiskSpec.A, Complex.ofReal_one, one_mul] using hn

private theorem flight_width_ratio {u : FreeUltrafilter} {w r : ℕ → ℝ}
    {b C : ℝ} (hb : 0 < b)
    (hr : ∀ᶠ n in freeFilter u, 0 < r n)
    (hw : ∀ᶠ n in freeFilter u, b * r n ≤ w n ∧ w n ≤ C * r n) :
    ∃ β : ℝ, 0 < β ∧ Tendsto (fun n => w n / r n) (freeFilter u) (𝓝 β) := by
  have hI : ∀ᶠ n in freeFilter u, w n / r n ∈ Icc b C := by
    filter_upwards [hr, hw] with n hn h
    exact ⟨(le_div_iff₀ hn).2 h.1, (div_le_iff₀ hn).2 h.2⟩
  obtain ⟨β, hβ, hlim⟩ := (isCompact_Icc (a := b) (b := C)).ultrafilter_le_nhds'
    (u.val.map fun n => w n / r n) hI
  exact ⟨β, hb.trans_le hβ.1, hlim⟩

/-- The chart at the landing, expressed in the chart at the reference
critical point, tends to a nondegenerate affine map on plane compacta. -/
private theorem flight_target_transition {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) (yPhase : UnitPhase) {β : ℝ} (hβ : 0 < β)
    (hquot : Tendsto (fun n => a.toCriticalFlightSegment.suffixWidth n / a.r n)
      (freeFilter u) (𝓝 β))
    (hw : ∀ᶠ n in freeFilter u, 0 < a.toCriticalFlightSegment.suffixWidth n) :
    let P := fun n => A a.qCoord a.qPhase a.q.val (a.r n)
    let Q := fun n => A a.qCoord yPhase (a.toCriticalFlightSegment.landing n)
      (a.toCriticalFlightSegment.suffixWidth n)
    ∃ m : ℂ, m ≠ 0 ∧ HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
      (fun n => Q n ⁻¹' range (P n)) (fun n => chartInverse univ (P n) ∘ Q n)
      univ (fun z => a.varpi + m * z) := by
  intro P Q
  letI : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨_, _, ht⟩ := a.target
  have hq := (ht.exists.choose_spec).2.2.1
  let c := a.qCoord
  let X := rotationMatrix c a.qPhase (sphereCoordinate c a.q.val)
  let Y (n : ℕ) := rotationMatrix c yPhase (sphereCoordinate c (a.toCriticalFlightSegment.landing n))
  let Y₀ := rotationMatrix c yPhase (sphereCoordinate c a.q.val)
  let N (n : ℕ) := inverseCoefficients X * Y n
  let N₀ := inverseCoefficients X * Y₀
  let w := a.toCriticalFlightSegment.suffixWidth
  have hX : Regular X := rotationMatrix_regular _ _ _
  have hY₀ : Regular Y₀ := rotationMatrix_regular _ _ _
  have hN₀ : Regular N₀ := regular_mul _ _ (regular_inverseCoefficients _ hX) hY₀
  have hNy : Tendsto N (freeFilter u) (𝓝 N₀) := tendsto_const_nhds.mul <|
    (rotationMatrix_continuous c yPhase).continuousAt.tendsto.comp
      ((coordinate_continuousAt c a.q.val hq).tendsto.comp (flight_landing_tendsto a))
  have hN0z : mobiusMap N₀ (sphereFinite 0) = sphereFinite 0 := by
    rw [mobiusMap_mul _ _ (regular_inverseCoefficients _ hX) hY₀, comp_apply]
    have hXq : mobiusMap X (sphereFinite 0) = a.q.val := by
      rw [rotationMatrix_map]
      exact rotationAt_center c a.qPhase a.q.val hq
    have hYq : mobiusMap Y₀ (sphereFinite 0) = a.q.val := by
      rw [rotationMatrix_map]
      exact rotationAt_center c yPhase a.q.val hq
    rw [hYq, ← hXq]
    exact (mobiusMap_inverse _ hX).1 _
  have hden₀ : N₀ 1 1 ≠ 0 := by
    intro h
    have hinfty : mobiusMap N₀ (sphereFinite 0) = sphereInfty :=
      (spherePair_eq_infty_iff _ _).mpr (by simp [h])
    exact OnePoint.coe_ne_infty _ (hN0z.symm.trans hinfty)
  have hentry (i j : Fin 2) : Tendsto (fun n => N n i j) (freeFilter u) (𝓝 (N₀ i j)) :=
    (continuous_apply j).continuousAt.tendsto.comp ((continuous_apply i).continuousAt.tendsto.comp hNy)
  have hr := (landing_in_chart a).1
  have hwzero : Tendsto w (freeFilter u) (𝓝 0) := by
    have hc := hquot.mul hr
    rw [mul_zero] at hc
    apply hc.congr'
    filter_upwards [ht] with n hn
    exact div_mul_cancel₀ _ hn.2.2.2.1.ne'
  let e (n : ℕ) : ℂ := (w n / a.r n : ℝ) * (N n).det / (N n 1 1)^2
  let m : ℂ := (β : ℂ) * N₀.det / (N₀ 1 1)^2
  have hm : m ≠ 0 := div_ne_zero (mul_ne_zero (by exact_mod_cast hβ.ne') hN₀) (pow_ne_zero _ hden₀)
  have he : Tendsto e (freeFilter u) (𝓝 m) := by
    exact (((Complex.continuous_ofReal.tendsto β).comp hquot).mul
      (continuous_id.matrix_det.continuousAt.tendsto.comp hNy)).div ((hentry 1 1).pow 2)
      (pow_ne_zero _ hden₀)
  let k (n : ℕ) : ℂ := N n 1 0 * (w n : ℂ) / N n 1 1
  have hk : Tendsto k (freeFilter u) (𝓝 0) := by
    simpa only [k, Pi.div_def, comp_apply, Complex.ofReal_zero, mul_zero, zero_div] using ((hentry 1 0).mul
      ((Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hwzero)).div (hentry 1 1) hden₀
  have hform : ∀ᶠ n in freeFilter u, ∀ z : ℂ, 1 + k n * z ≠ 0 →
      Q n z = P n (a.landingCoords n + e n * fractionalCore (k n) z) := by
    filter_upwards [ht, a.landing_eq, (landing_in_chart a).2, (hentry 1 1).eventually_ne hden₀]
      with n htn hlanding hy hden z hz
    have hrn := htn.2.2.2.1
    have hrnC : (a.r n : ℂ) ≠ 0 := by exact_mod_cast hrn.ne'
    have hYn : Regular (Y n) := rotationMatrix_regular _ _ _
    have hnormalize (p : S) : mobiusMap (inverseCoefficients X) (mobiusMap X p) = p :=
      (mobiusMap_inverse _ hX).1 p
    have hA (v : ℂ) : P n v = mobiusMap X (sphereFinite ((a.r n : ℂ) * v)) := by
      simp only [P, DiskSpec.A, X, c, rotationMatrix_map]
    have hQ (v : ℂ) : Q n v = mobiusMap (Y n) (sphereFinite ((w n : ℂ) * v)) := by
      simp only [Q, DiskSpec.A, Y, c, w, rotationMatrix_map]
    have hcenter : N n 0 1 / N n 1 1 = (a.r n : ℂ) * a.landingCoords n := by
      apply D12Complex.sphereFinite_injective
      have h1 := congrArg (mobiusMap (inverseCoefficients X)) hlanding
      change mobiusMap (inverseCoefficients X) (P n (a.landingCoords n)) =
        mobiusMap (inverseCoefficients X) (a.toCriticalFlightSegment.landing n) at h1
      have hzero : Q n 0 = a.toCriticalFlightSegment.landing n :=
        physical_center c yPhase _ hy (w n)
      rw [hA, hnormalize, ← hzero, hQ] at h1
      simp only [mul_zero, ← comp_apply (f := mobiusMap (inverseCoefficients X)),
        ← mobiusMap_mul _ _ (regular_inverseCoefficients _ hX) hYn] at h1
      rw [mobiusMap_finite _ _ (by simpa using hden)] at h1
      simpa only [mul_zero, zero_mul, zero_add] using h1.symm
    have hdenz : N n 1 0 * ((w n : ℂ) * z) + N n 1 1 = N n 1 1 * (1 + k n * z) := by
      dsimp [k]
      field_simp
      ring
    apply (mobiusMap_bijective _ (regular_inverseCoefficients _ hX)).1
    rw [hQ, hA, hnormalize, ← comp_apply (f := mobiusMap (inverseCoefficients X)),
      ← mobiusMap_mul _ _ (regular_inverseCoefficients _ hX) hYn]
    have hdz : N n 1 0 * ((w n : ℂ) * z) + N n 1 1 ≠ 0 :=
      hdenz ▸ mul_ne_zero hden hz
    rw [mobiusMap_finite _ _ hdz]
    congr 1
    rw [mul_add, ← hcenter, hdenz]
    simp only [e, fractionalCore, Complex.ofReal_div, Matrix.det_fin_two]
    have hK : (N n 1 1) * (k n) = N n 1 0 * (w n : ℂ) := by dsimp [k]; field_simp
    generalize hκ : k n = κ at hK hz ⊢
    generalize hν : 1 + κ * z = ν at hz ⊢
    field_simp [hrnC, hden, hz]
    rw [← hν]
    linear_combination -(N n 0 1) * z * hK
  have hh : ∀ᶠ n in freeFilter u, GermSpec.Holomorphic (M := .plane) (N := .plane)
      (Q n ⁻¹' range (P n)) (chartInverse univ (P n) ∘ Q n) := by
    filter_upwards [ht, hw] with n htn hwn
    have hpn := physicalHolomorphic a.qCoord a.qPhase a.q.val htn.2.2.2.1
    have hqn := physicalHolomorphic a.qCoord yPhase (a.toCriticalFlightSegment.landing n) hwn
    simpa only [univ_inter] using coordinateMap_holomorphic hpn
      (physicalChart_injective _ _ _ _ htn.2.2.2.1) hqn isOpen_univ
  refine ⟨m, hm, isOpen_univ, hh, ?_, ?_⟩
  · intro K hK _
    filter_upwards [hform, eventually_denominator hk hK] with n hn hkn z hz
    exact ⟨_, (hn z (hkn z hz)).symm⟩
  · intro K hK _ ε hε
    have hconv : ∀ᶠ n in freeFilter u, ∀ z ∈ K,
        dist (a.landingCoords n + e n * fractionalCore (k n) z) (a.varpi + m * z) < ε := by
      have hp := a.landing_tendsto.prodMk_nhds (he.prodMk_nhds hk)
      apply hp.eventually (p := fun (p : ℂ × ℂ × ℂ) => ∀ z ∈ K,
        dist (p.1 + p.2.1 * fractionalCore p.2.2 z) (a.varpi + m * z) < ε)
      apply hK.eventually_forall_of_forall_eventually
      intro z hz
      have hc : ContinuousAt (fun p : (ℂ × ℂ × ℂ) × ℂ =>
          dist (p.1.1 + p.1.2.1 * fractionalCore p.1.2.2 p.2) (a.varpi + m * p.2))
          ((a.varpi, m, 0), z) := by
        unfold fractionalCore
        fun_prop (disch := simp)
      exact hc.eventually_lt continuousAt_const (by simpa [fractionalCore] using hε)
    filter_upwards [hform, eventually_denominator hk hK, ht, hconv] with n hn hkn htn hcn z hz
    change dist (chartInverse univ (P n) (Q n z)) (a.varpi + m * z) < ε
    rw [hn z (hkn z hz)]
    change dist (chartInverse univ (A a.qCoord a.qPhase a.q.val (a.r n))
      (A a.qCoord a.qPhase a.q.val (a.r n) _)) _ < ε
    have hleft : chartInverse univ (A a.qCoord a.qPhase a.q.val (a.r n))
        (A a.qCoord a.qPhase a.q.val (a.r n) (a.landingCoords n + e n * fractionalCore (k n) z)) =
        a.landingCoords n + e n * fractionalCore (k n) z :=
      chartInverse_left (c := a.qCoord) (v := a.qPhase) (x := a.q.val) htn.2.2.2.1 _
    exact hleft.symm ▸ hcn z hz

open private degree_one_of_injOn componentwiseNonconstant_of_injOn compact_convergence_complex
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

private theorem flightLimitGerm {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) (c : SphereCoordinate) (v yPhase : UnitPhase)
    {B : Set ℂ} {F : ℂ → ℂ} (h0 : (0 : ℂ) ∈ B)
    (hF : let Sₙ := fun n => A c v (a.source n) (prependedRadius a n)
      let Q := fun n => A a.qCoord yPhase (a.toCriticalFlightSegment.landing n)
        (a.toCriticalFlightSegment.suffixWidth n)
      let H := fun n => ratIterate f (a.totalLength n) ∘ Sₙ n
      HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
        (fun n => (Sₙ n ⁻¹' a.toCriticalFlightSegment.level n (a.totalLength n)) ∩
          H n ⁻¹' range (Q n))
        (fun n => chartInverse univ (Q n) ∘ H n) B F)
    {R : ℝ} (hR : 0 < R) {G : ℂ → ℂ} (hG0 : G 0 = 0) (huG : UnivalentOn (disk 0 R) G)
    (hG : let P := fun n => A a.pCoord a.pPhase a.p.val (a.toCriticalFlightSegment.sourceRadius n)
      let Sₙ := fun n => A c v (a.source n) (prependedRadius a n)
      let H := fun n => ratIterate f (a.prefixLength n) ∘ Sₙ n
      HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
        (fun n => H n ⁻¹' chartInverseDomain univ (P n))
        (fun n => chartInverse univ (P n) ∘ H n) (disk 0 R) G) :
    F 0 = 0 ∧ DegreeDefsSpec.planeLocalDegree F 0 = 2 := by
  letI : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨k, hk⟩ := (localPhysicalRotations.1 a.toCriticalFlightSegment.criticalValue)
  let vp : UnitPhase := ⟨1, norm_one⟩
  obtain ⟨_, ⟨r, hr, T, hT, _, hT0, hTd⟩, _, _⟩ :=
    criticalFlightSuffixLimit a k vp yPhase hk
  obtain ⟨b, hb, hK⟩ := criticalFlightQuadraticLimit a k vp hk
  have hr0 : (0 : ℂ) ∈ disk 0 r := Metric.mem_ball_self hr
  have hR0 : (0 : ℂ) ∈ disk 0 R := Metric.mem_ball_self hR
  have analytic_at {W : Set ℂ} {g : ℂ → ℂ}
      (h : Holomorphic (M := .plane) (N := .plane) W g) {z : ℂ} (hz : z ∈ W) :
      AnalyticAt ℂ g z :=
    (show DifferentiableOn ℂ g W from fun _ hz => (h.2 _ hz).differentiableWithinAt).analyticOnNhd h.1 _ hz
  have haG := analytic_at (holomorphicLimit hG) hR0
  have haT := analytic_at (holomorphicLimit hT) hr0
  have haF := analytic_at (holomorphicLimit hF) h0
  have hdG : deriv G 0 ≠ 0 := by
    have hd := degree_one_of_injOn (holomorphicLimit hG) huG.2 hR0
    intro h
    have hc := (Germs.derivative_order (M := .plane) (N := .plane) () ()
      (holomorphicLimit hG) (componentwiseNonconstant_of_injOn (M := .plane) (N := .plane)
        Metric.isOpen_ball huG.2) hR0 trivial trivial).2.mpr h
    exact (lt_irrefl (1 : ℕ)) (hd ▸ hc.2)
  refine doubleOrder haF haT haG hT0 hG0 (fun h => by simp [h] at hTd) hdG hb ?_
  let J := fun z => b * G z ^ 2
  have hJ : Tendsto J (𝓝 0) (𝓝 0) := by
    have ht : ContinuousAt J 0 := continuousAt_const.mul (haG.continuousAt.pow 2)
    simpa only [show J 0 = 0 by simp [J, hG0]] using ht.tendsto
  filter_upwards [hF.1.mem_nhds h0, Metric.isOpen_ball.mem_nhds hR0,
    hJ.eventually (Metric.isOpen_ball.mem_nhds hr0)] with z hz hzG hzT
  have hGz := (compact_convergence_complex hG.1 hG.2.2).tendsto_at hzG
  obtain ⟨hKz, hkz⟩ := moving_point_limit (mem_univ (G z)) hK
    (continuousAt_const.mul (continuous_id.continuousAt.pow 2)) hGz
  obtain ⟨hTz, ht_z⟩ := moving_point_limit hzT hT
    (analytic_at (holomorphicLimit hT) hzT).continuousAt hKz
  apply tendsto_nhds_unique ((compact_convergence_complex hF.1 hF.2.2).tendsto_at hz)
  apply hTz.congr'
  have hGd := hG.2.2.1 {z} isCompact_singleton (singleton_subset_iff.mpr hzG)
  filter_upwards [hGd, hkz] with n hn hkz
  let Sₙ := A c v (a.source n) (prependedRadius a n)
  let P := A a.pCoord a.pPhase a.p.val (a.toCriticalFlightSegment.sourceRadius n)
  let V := A k vp a.toCriticalFlightSegment.criticalValue (a.toCriticalFlightSegment.suffixRadius n)
  let Q := A a.qCoord yPhase (a.toCriticalFlightSegment.landing n)
    (a.toCriticalFlightSegment.suffixWidth n)
  let g := chartInverse univ P (ratIterate f (a.prefixLength n) (Sₙ z))
  let j := chartInverse univ V (f.val (P g))
  have hg : P g = ratIterate f (a.prefixLength n) (Sₙ z) :=
    chartInverse_right (by
      have hmem : ratIterate f (a.prefixLength n) (Sₙ z) ∈ chartInverseDomain univ P :=
        hn (mem_singleton z)
      simpa only [LimitSpec.chartInverseDomain, image_univ] using hmem)
  have hj : V j = f.val (P g) := chartInverse_right hkz
  change chartInverse univ Q (ratIterate f (a.toCriticalFlightSegment.length n - 1) (V j)) =
    chartInverse univ Q (ratIterate f (a.totalLength n) (Sₙ z))
  rw [hj, hg]
  have hm : 0 < a.toCriticalFlightSegment.length n := (a.levels.history n).length_pos
  have hN : a.totalLength n =
      (a.toCriticalFlightSegment.length n - 1) + (1 + a.prefixLength n) := by
    dsimp only [CriticalFlightData.totalLength]
    omega
  rw [hN]
  congr 1
  calc
    _ = ratIterate f (a.toCriticalFlightSegment.length n - 1)
        (ratIterate f (1 + a.prefixLength n) (Sₙ z)) := by
      exact congrArg (ratIterate f (a.toCriticalFlightSegment.length n - 1))
        (iterate_split f 1 (a.prefixLength n) (Sₙ z)).symm
    _ = _ := (iterate_split f _ _ _).symm

/-- A holomorphic germ of local degree two has a regular point in every
sufficiently small disk around its marked point. -/
private theorem flight_regular_test {F : ℂ → ℂ} {B : Set ℂ}
    (hF : Holomorphic (M := .plane) (N := .plane) B F) (h0 : (0 : ℂ) ∈ B)
    (hd : DegreeDefsSpec.planeLocalDegree F 0 = 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ z, z ∈ B ∧ z ∈ disk 0 ε ∧ z ≠ 0 ∧ deriv F z ≠ 0 := by
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.mp hF.1 0 h0
  let t := min r ε
  have ht : 0 < t := lt_min hr hε
  have htB : disk 0 t ⊆ B := (Metric.ball_subset_ball (min_le_left _ _)).trans hrB
  have htε : disk 0 t ⊆ disk 0 ε := Metric.ball_subset_ball (min_le_right _ _)
  by_contra! h
  have hder (z : ℂ) (hz : z ∈ disk 0 t) (hn : z ≠ 0) : deriv F z = 0 :=
    h z (htB hz) (htε hz) hn
  have hdiff : DifferentiableOn ℂ F B := fun _ hz => (hF.2 _ hz).differentiableWithinAt
  have han := hdiff.analyticOnNhd hF.1
  have hz0 : deriv F 0 = 0 := by
    have hpun : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv F z = 0 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds _ ht), self_mem_nhdsWithin]
        with z hz hn
      exact hder z hz hn
    have he := (han 0 h0).deriv.frequently_zero_iff_eventually_zero.mp hpun.frequently
    exact he.self_of_nhds
  have hconst (z : ℂ) (hz : z ∈ disk 0 t) : F z = F 0 := by
    apply (convex_ball (0 : ℂ) t).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hF.2 _ (htB hw)).differentiableWithinAt) _ hz (Metric.mem_ball_self ht)
    intro w hw
    rw [DifferentiableAt.fderivWithin (hF.2 _ (htB hw))
      ((Metric.isOpen_ball : IsOpen (disk 0 t)).uniqueDiffWithinAt hw), ← toSpanSingleton_deriv]
    simp [if h : w = 0 then h ▸ hz0 else hder w hw h]
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ disk 0 t := Metric.ball_mem_nhds _ ht
  have he : ∀ᶠ z in 𝓝 (0 : ℂ), F z - F 0 = 0 :=
    hnear.mono fun z hz => sub_eq_zero.mpr (hconst z hz)
  change analyticOrderNatAt (fun z => F z - F 0) 0 = 2 at hd
  simp [analyticOrderNatAt, analyticOrderAt_eq_top.mpr he] at hd


open private degree_one_of_chart_derivative from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport
open private physical_field_aestronglyMeasurable physical_field_norm_le from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrAngular
open private suffix_pullback angular_congr from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiCriticalSuffix
open CoefficientLawsSpec

private theorem flight_angular_transport {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) (yPhase : UnitPhase) {m : ℂ} (hm : m ≠ 0)
    (hw : ∀ᶠ n in freeFilter u, 0 < a.toCriticalFlightSegment.suffixWidth n)
    (hr : ∀ᶠ n in freeFilter u, 0 < a.r n)
    (hang : AngularSingularity (freeFilter u) (fun _ => univ)
      (fun n => planeSphereBeltramiPull (A a.qCoord yPhase
        (a.toCriticalFlightSegment.landing n) (a.toCriticalFlightSegment.suffixWidth n)) a.μ) 0)
    (hT : let P := fun n => A a.qCoord a.qPhase a.q.val (a.r n)
      let Q := fun n => A a.qCoord yPhase (a.toCriticalFlightSegment.landing n)
        (a.toCriticalFlightSegment.suffixWidth n)
      HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
        (fun n => Q n ⁻¹' range (P n)) (fun n => chartInverse univ (P n) ∘ Q n)
        univ (fun z => a.varpi + m * z)) :
    AngularSingularity (freeFilter u) (fun _ => univ)
      (fun n => planeSphereBeltramiPull (A a.qCoord a.qPhase a.q.val (a.r n)) a.μ) a.varpi := by
  letI : (freeFilter u).NeBot := u.val.neBot
  let P := fun n => A a.qCoord a.qPhase a.q.val (a.r n)
  let Q := fun n => A a.qCoord yPhase (a.toCriticalFlightSegment.landing n)
    (a.toCriticalFlightSegment.suffixWidth n)
  let D := fun n => Q n ⁻¹' range (P n)
  let T := fun n => chartInverse univ (P n) ∘ Q n
  let g := fun z : ℂ => a.varpi + m * z
  let p := fun n => planeSphereBeltramiPull (P n) a.μ
  let q := fun n => planeSphereBeltramiPull (Q n) a.μ
  have hp (n) : AEStronglyMeasurable (p n) (planeArea.restrict univ) := by
    rw [Measure.restrict_univ]
    exact physical_field_aestronglyMeasurable _ _ _ _ a.μ
  have hq (n) : AEStronglyMeasurable (q n) (planeArea.restrict univ) := by
    rw [Measure.restrict_univ]
    exact physical_field_aestronglyMeasurable _ _ _ _ a.μ
  let p' : ℕ → PlaneCoefficient univ := fun n => AEEqFun.mk (p n) (hp n)
  let q' : ℕ → PlaneCoefficient univ := fun n => AEEqFun.mk (q n) (hq n)
  have hp' (n) : (p' n : ℂ → ℂ) =ᵐ[planeArea] p n := by
    simpa only [Measure.restrict_univ] using AEEqFun.coeFn_mk (p n) (hp n)
  have hq' (n) : (q' n : ℂ → ℂ) =ᵐ[planeArea] q n := by
    simpa only [Measure.restrict_univ] using AEEqFun.coeFn_mk (q n) (hq n)
  have hdeg : degree (M := .plane) (N := .plane) g 0 = 1 := by
    apply degree_one_of_chart_derivative (c := ()) (d := ()) (holomorphicLimit hT)
      (mem_univ (0 : ℂ)) trivial trivial
    change deriv g 0 ≠ 0
    have h := ((hasDerivAt_id (0 : ℂ)).const_mul m).const_add a.varpi
    simpa [g, h.deriv] using hm
  have hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in freeFilter u,
      (∀ᵐ z ∂planeArea, ‖q' n z‖ ≤ C) ∧ (∀ᵐ z ∂planeArea, ‖p' n z‖ ≤ C) := by
    refine ⟨1, zero_le_one, ?_⟩
    filter_upwards [hw, hr] with n hwn hrn
    constructor
    · filter_upwards [hq' n, physical_field_norm_le _ _ _ hwn a.normalized.2] with z hz h
      exact hz.symm ▸ h
    · filter_upwards [hp' n, physical_field_norm_le _ _ _ hrn a.normalized.2] with z hz h
      exact hz.symm ▸ h
  have heq : ∀ᶠ n in freeFilter u, (q' n : ℂ → ℂ) =ᵐ[planeArea.restrict (D n)]
      planeBeltramiPull (T n) (p' n) := by
    filter_upwards [hT.2.1, hw, hr] with n hTn hwn hrn
    have he : EqOn (P n ∘ T n) (Q n) (D n) := fun z hz => chartInverse_right hz
    have hQi : Injective (Q n) := physicalChart_injective _ _ _ _ hwn
    have hi : InjOn (T n) (D n) := by
      intro z hz w hw hew
      apply hQi
      rw [← he hz, ← he hw]
      exact congrArg (P n) hew
    have hlink := suffix_pullback (N := 0) a.normalized (physicalHolomorphic _ _ _ hwn) hQi
      (physicalHolomorphic _ _ _ hrn) hTn hi he
    have hae := coefficientPull_ae (M := .plane) (N := .plane) hTn
      (componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hTn.1 hi)
      isOpen_univ (mapsTo_univ _ _) (by
        change p n =ᵐ[planeArea.restrict univ] (p' n : ℂ → ℂ)
        simpa only [Measure.restrict_univ] using (hp' n).symm)
    rw [coefficientPull_coordinates.1, coefficientPull_coordinates.1] at hae
    have hsrc : (q' n : ℂ → ℂ) =ᵐ[planeArea.restrict (D n)] q n :=
      ae_mono Measure.restrict_le_self (hq' n)
    exact hsrc.trans (hlink.trans hae)
  have he := trAngular_transport q' p' hT (mem_univ (0 : ℂ)) isOpen_univ (mem_univ (g 0))
    (fun _ _ _ => Eventually.of_forall fun _ => subset_univ _)
    (fun _ _ _ => Eventually.of_forall fun _ => subset_univ _) hdeg hb
    (by simpa only [preimage_univ, inter_univ, univ_inter] using heq)
  have h := angular_congr (Eventually.of_forall hp')
    (he.mp (angular_congr (Eventually.of_forall fun n => (hq' n).symm) hang))
  simpa [g, p, P] using h

private theorem flight_reference_limit {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) (c : SphereCoordinate) (v yPhase : UnitPhase)
    {B : Set ℂ} {F : ℂ → ℂ} {m : ℂ}
    (hr : ∀ᶠ n in freeFilter u, 0 < a.r n)
    (hF : let Sₙ := fun n => A c v (a.source n) (prependedRadius a n)
      let Q := fun n => A a.qCoord yPhase (a.toCriticalFlightSegment.landing n)
        (a.toCriticalFlightSegment.suffixWidth n)
      let H := fun n => ratIterate f (a.totalLength n) ∘ Sₙ n
      HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
        (fun n => Sₙ n ⁻¹' a.toCriticalFlightSegment.level n (a.totalLength n) ∩ H n ⁻¹' range (Q n))
        (fun n => chartInverse univ (Q n) ∘ H n) B F)
    (hT : let P := fun n => A a.qCoord a.qPhase a.q.val (a.r n)
      let Q := fun n => A a.qCoord yPhase (a.toCriticalFlightSegment.landing n)
        (a.toCriticalFlightSegment.suffixWidth n)
      HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
        (fun n => Q n ⁻¹' range (P n)) (fun n => chartInverse univ (P n) ∘ Q n)
        univ (fun z => a.varpi + m * z)) :
    let P := fun n => A a.qCoord a.qPhase a.q.val (a.r n)
    let Sₙ := fun n => A c v (a.source n) (prependedRadius a n)
    let H := fun n => ratIterate f (a.totalLength n) ∘ Sₙ n
    HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
      (fun n => H n ⁻¹' range (P n)) (fun n => chartInverse univ (P n) ∘ H n)
      B (fun z => a.varpi + m * F z) := by
  intro P Sₙ H
  letI : (freeFilter u).NeBot := u.val.neBot
  let Q := fun n => A a.qCoord yPhase (a.toCriticalFlightSegment.landing n)
    (a.toCriticalFlightSegment.suffixWidth n)
  let Fn := fun n => chartInverse univ (Q n) ∘ H n
  let Tn := fun n => chartInverse univ (P n) ∘ Q n
  let D := fun n => Sₙ n ⁻¹' a.toCriticalFlightSegment.level n (a.totalLength n) ∩ H n ⁻¹' range (Q n)
  have hFB := holomorphicLimit hF
  have hk (K : Set ℂ) (hK : IsCompact K) (hKB : K ⊆ B) :
      ∃ L : Set ℂ, IsCompact L ∧ ∀ᶠ n in freeFilter u, MapsTo (Fn n) K L := by
    have hFK : IsCompact (F '' K) := hK.image_of_continuousOn <|
      (((Germs.holomorphic_iff _ _).mp hFB).2 |> fun hh =>
        show ContinuousOn F B from fun z hz => ((hh z hz).1).continuousWithinAt).mono hKB
    obtain ⟨R, hR, hRb⟩ := hFK.isBounded.subset_ball_lt 0 (0 : ℂ)
    refine ⟨Metric.closedBall 0 (R + 1), isCompact_closedBall _ _, ?_⟩
    filter_upwards [hF.2.2.2 K hK hKB 1 zero_lt_one] with n hn z hz
    have hFR := hRb (mem_image_of_mem F hz)
    have h1 : dist (Fn n z) (F z) < 1 := hn z hz
    exact (dist_triangle (Fn n z) (F z) 0).trans (by linarith [Metric.mem_ball.mp hFR])
  refine ⟨hF.1, ?_, ?_, ?_⟩
  · filter_upwards [hr, (prependedGeometry a).1] with n hrn hn
    have hH := Germs.holomorphic_comp (physicalHolomorphic c v (a.source n) hn.2.2.2)
      (prepended_iterate_holomorphic f (a.totalLength n)) (mapsTo_univ _ _)
    have h := coordinateMap_holomorphic (physicalHolomorphic a.qCoord a.qPhase a.q.val hrn)
      (physicalChart_injective a.qCoord a.qPhase a.q.val (a.r n) hrn) hH isOpen_univ
    rw [univ_inter] at h
    exact h
  · intro K hK hKB
    obtain ⟨L, hL, hFL⟩ := hk K hK hKB
    filter_upwards [hFL, hF.2.2.1 K hK hKB, hT.2.2.1 L hL (subset_univ _)] with n hn hDn hTn z hz
    have he : Q n (Fn n z) = H n z := chartInverse_right (hDn hz).2
    change H n z ∈ range (P n)
    rw [← he]
    exact hTn (hn hz)
  · intro K hK hKB ε hε
    obtain ⟨L, hL, hFL⟩ := hk K hK hKB
    have hδ : 0 < ε / (2 * (‖m‖ + 1)) := by positivity
    filter_upwards [hFL, hF.2.2.1 K hK hKB, hT.2.2.2 L hL (subset_univ _) (ε/2) (by positivity),
      hF.2.2.2 K hK hKB _ hδ] with n hn hDn hTn hFn z hz
    have he : Q n (Fn n z) = H n z := chartInverse_right (hDn hz).2
    have hdist : dist (a.varpi + m * Fn n z) (a.varpi + m * F z) < ε / 2 := by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, ← dist_eq_norm]
      have hlt : dist (Fn n z) (F z) < ε / (2 * (‖m‖ + 1)) := hFn z hz
      have h := (lt_div_iff₀ (by positivity : 0 < 2 * (‖m‖ + 1))).mp hlt
      nlinarith [dist_nonneg (x := Fn n z) (y := F z)]
    have ht := (dist_triangle (Tn n (Fn n z)) (a.varpi + m * Fn n z) (a.varpi + m * F z)).trans_lt
      (add_lt_add (hTn _ (hn hz)) hdist)
    change dist (chartInverse univ (P n) (H n z)) (a.varpi + m * F z) < ε
    simpa only [Tn, comp_apply, he, add_halves] using ht



/-- Proposition 15.2 conditional on the two rescaled terminal-scale
propositions. The prepended history is constructed in the original level
system, so its cutoff tests use the original units at every label. -/
theorem criticalFlightTransfer_conditional
    (positive : TrPositiveSpec.rescaledPositiveScale_type)
    (small : TrSmallSpec.smallerTerminalScale_type) :
    criticalFlightTransfer_type := by
  intro d f u a
  letI : (freeFilter u).NeBot := u.val.neBot
  let seg := a.toCriticalFlightSegment
  let yPhase : UnitPhase := a.qPhase
  obtain ⟨k, hk⟩ := localPhysicalRotations.1 seg.criticalValue
  obtain ⟨⟨C, hC, hwidth⟩, _, _, hAngularWidth⟩ :=
    criticalFlightSuffixLimit a k yPhase yPhase hk
  have hw := hwidth.mono fun _ hn => hn.1
  obtain ⟨_, _, ht⟩ := a.target
  have hr := ht.mono fun _ hn => hn.2.2.2.1
  obtain ⟨c, v, ω, hx, hc, hfield⟩ := flightSourceChart a
  obtain ⟨R, G, hR, hG0, hGu, hG, hGn⟩ := flightPrefixConvergence a c v hc
  obtain ⟨ε, hε, _, hclear⟩ := criticalFlightClearance a c v R G hR hc hG0 hGu hG hGn
  obtain ⟨E, hE, hHaus⟩ := flight_kernel a c v
  obtain ⟨h0, hB, hdist⟩ := flightCompactSource a c v E hc hE hHaus
  obtain ⟨F, hF⟩ := flightFullConvergence a yPhase v c E hB hdist ⟨C, hC, hwidth⟩
  have hB0 : (0 : ℂ) ∈ pointedKernel E := mem_connectedComponentIn h0
  have ⟨hF0, hdeg⟩ := flightLimitGerm a c v yPhase hB0 hF hR hG0 hGu hG
  obtain ⟨z, hz, hzε, hz0, hregular⟩ := flight_regular_test (holomorphicLimit hF) hB0 hdeg hε
  obtain ⟨γ, hγ, hpast⟩ := hclear z hzε hz0
  let Sₙ := fun n => A c v (a.source n) (prependedRadius a n)
  let Q := fun n => A a.qCoord yPhase (seg.landing n) (seg.suffixWidth n)
  let H := fun n => ratIterate f (a.totalLength n) ∘ Sₙ n
  have hFull : HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
      (fun n => H n ⁻¹' range (Q n)) (fun n => chartInverse univ (Q n) ∘ H n)
      (pointedKernel E) F := by
    refine ⟨hB, ?_, ?_, hF.2.2.2⟩
    · filter_upwards [hw, (prependedGeometry a).1] with n hwn hn
      have hH := Germs.holomorphic_comp (physicalHolomorphic c v (a.source n) hn.2.2.2)
        (prepended_iterate_holomorphic f (a.totalLength n)) (mapsTo_univ _ _)
      have h := coordinateMap_holomorphic (physicalHolomorphic a.qCoord yPhase (seg.landing n) hwn)
        (physicalChart_injective a.qCoord yPhase (seg.landing n) (seg.suffixWidth n) hwn) hH isOpen_univ
      rw [univ_inter] at h
      exact h
    · intro K hK hKB
      exact (hF.2.2.1 K hK hKB).mono fun n hn z hz => (hn hz).2
  have hnotSmall : ¬ ScaleIsLittleO (freeFilter u) seg.suffixWidth a.r := by
    intro hsmall
    let τ := RescaledTerminal.smallerScale a.qCoord yPhase seg.landing seg.suffixWidth a.firstClearanceTime
    have hp := flightRescaled_past a c v ω E F τ rfl hz hregular hγ hpast
    have hh := flightRescaled_common a c v ω E F τ hx hc hE h0 hHaus hfield hp hFull
    exact small (flightRescaled_small a c v ω yPhase E F hw hsmall hh)
  obtain ⟨b, hb, hlower⟩ := flight_width_lower hw hr hnotSmall
  have hscale : ScalesComparable (freeFilter u) seg.suffixWidth a.r := by
    refine ⟨⟨hr, Asymptotics.IsBigO.of_bound C ?_⟩,
      ⟨hw, Asymptotics.IsBigO.of_bound b⁻¹ ?_⟩⟩
    · filter_upwards [hwidth, hr] with n hn hrn
      change ‖a.toCriticalFlightSegment.suffixWidth n‖ ≤ C * ‖a.r n‖
      simpa only [Real.norm_eq_abs, abs_of_pos hn.1, abs_of_pos hrn] using hn.2
    · filter_upwards [hlower, hw, hr] with n hn hwn hrn
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hwn, abs_of_pos hrn, ← div_eq_inv_mul]
      exact (le_div_iff₀ hb).2 (by simpa [mul_comm] using hn)
  obtain ⟨β, hβ, hratio⟩ := flight_width_ratio hb hr
    ((hlower.and hwidth).mono fun _ hn => ⟨hn.1, hn.2.2⟩)
  obtain ⟨m, hm, hT⟩ := flight_target_transition a yPhase hβ hratio hw
  have hAngular := flight_angular_transport a yPhase hm hw hr hAngularWidth hT
  have hvarpi : a.varpi ≠ 0 := by
    intro h
    rw [h] at hAngular
    exact trAngular_critical_center a.normalized a.q.property.2 (ht.exists.choose_spec).2.2.1
      hr (landing_in_chart a).1 hAngular
  refine ⟨hscale, hAngular, hvarpi, fun pref hpref => ?_⟩
  let F' := fun z => a.varpi + m * F z
  have hF' := flight_reference_limit a c v yPhase hr hF hT
  have hzreg : deriv F' z ≠ 0 := by
    have hzD := (holomorphicLimit hF).2 z hz
    have hDer := (hzD.hasDerivAt.const_mul m).const_add a.varpi
    have he : deriv F' z = m * deriv F z := hDer.deriv
    rw [he]
    exact mul_ne_zero hm hregular
  have ht0 : HiRescaledSpec.RescaledHistory.startTime (flightRescaled a c v ω E F' .positiveScale) = a.firstClearanceTime := by
    symm
    simp [CriticalFlightData.firstClearanceTime, hpref, flightRescaled, HiRescaledSpec.RescaledHistory.startTime]
  have hp := flightRescaled_past a c v ω E F' .positiveScale ht0 hz hzreg hγ hpast
  have hh := flightRescaled_common a c v ω E F' .positiveScale hx hc hE h0 hHaus hfield hp hF'
  exact flightRescaled_witness positive a c v ω E F' hh (by simp [F', hF0]) hpref

end YeChenII

theorem _root_.«YeChenII».«criticalFlightTransfer» : _root_.«YeChenII».«TrFlightSpec».«criticalFlightTransfer_type» :=
  @_root_.«YeChenII».«criticalFlightTransfer_conditional» (@_root_.«YeChenII».«rescaledPositiveScale») (@_root_.«YeChenII».«smallerTerminalScale»)
theorem _root_.«YeChenII».«criticalFlightZeroCutoffs» : _root_.«YeChenII».«TrFlightSpec».«criticalFlightZeroCutoffs_type» :=
  @_root_.«YeChenII».«criticalFlightZeroCutoffs_conditional»
theorem _root_.«YeChenII».«criticalFlightZeroRadiusUnit» : _root_.«YeChenII».«TrFlightSpec».«criticalFlightZeroRadiusUnit_type» :=
  @_root_.«YeChenII».«criticalFlightZeroRadiusUnit_conditional»
