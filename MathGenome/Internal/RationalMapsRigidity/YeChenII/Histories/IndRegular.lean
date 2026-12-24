import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.IndRegular
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiActiveReturn
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrFlight
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Mark
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Active
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Samehistory
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiAngleTransport
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiActiveReturn
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiActiveScales
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrFlight
open Set Filter MeasureTheory
open scoped Topology ENNReal
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII

open HiActiveDefsSpec (activeCriticalSet inactiveCriticalSet orbitOmegaLimit)
open LimitSpec (FreeUltrafilter freeFilter)
open HistorySpec (HistoryCriticalPoint HistoryUnits historyLevel)
open HiTwoDefsSpec (twoLevelDomain)
open HiLevelSequenceSpec (LevelHistory LevelHistorySequence)
open HiFlightDataSpec (CriticalFlightSegment CriticalFlightData FlightUnitLebesguePoint)
open FieldsSpec (NormalizedJuliaField)

local notation "S" => DiskSpec.S
local notation "A" => DiskSpec.A
local notation "disk" => DiskSpec.disk
local notation "sDist" => DiskSpec.sphericalDist
local notation "Rat" => RatdefsSpec.Rat
local notation "iter" => RatdefsSpec.ratIterate
local notation "Crit" => DegreeDefsSpec.criticalSet
local notation "R" => CoverdefsSpec.coveringRadius

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private exists_rotation_center from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private half_le_arctan from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private finite_ae_iff from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Mark
open private localL1_unique from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport
open private localL1_mono from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiAngleTransport

private theorem flightMark_of_finiteMark {μ : CoefficientSpec.SphereCoefficient univ}
    {x : S} {v : ℂ} (hnorm : CoefficientSpec.CoefficientNormalized μ)
    (hm : MarkSpec.coefficientLebesgueValue .finite μ x v) (hv : ‖v‖ = 1) :
    FlightUnitLebesguePoint μ x := by
  let b : ℂ → ℂ := μ ∘ DiskSpec.sphereFinite
  have hmeas : Measurable b := μ.measurable.comp D12Complex.continuous_sphereFinite.measurable
  have hn : ∀ᵐ p ∂DiskSpec.sphericalArea, ‖μ p‖ = 0 ∨ ‖μ p‖ = 1 := by
    simpa only [CoefficientSpec.CoefficientNormalized, Measure.restrict_univ] using hnorm
  have hb : ∀ᵐ z ∂DiskSpec.planeArea, ‖b z‖ ≤ 1 :=
    (finite_ae_iff.mp hn).mono fun z hz => by rcases hz with hz | hz <;> simp [b, hz]
  have hloc : LocallyIntegrable b DiskSpec.planeArea :=
    (memLp_top_of_bound (μ := (volume : Measure ℂ)) hmeas.aestronglyMeasurable 1 hb).locallyIntegrable
      (by simp)
  refine ⟨.finite, ⟨v, hv⟩, hm.1, ⟨1, one_pos, ?_⟩, ?_⟩
  · exact (hloc.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, htest⟩ := hm.2 ε hε
    have he : ∀ᶠ r in 𝓝[Set.Ioi 0] (0 : ℝ), r ∈ Metric.ball 0 δ ∩ Ioi 0 :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ)) self_mem_nhdsWithin
    filter_upwards [he] with r hr
    have hp : 0 < r := hr.2
    have hsmall : r < δ := by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hp] using hr.1
    have hvol : DiskSpec.planeArea.real (disk (sphereCoordinate .finite x) r) =
        Real.pi * r ^ 2 := by
      rw [Measure.real, show DiskSpec.planeArea = volume from rfl, DiskSpec.disk, Complex.volume_ball,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hp.le]
      simp [mul_comm]
    rw [setAverage_eq, smul_eq_mul, hvol, Real.dist_eq, sub_zero, abs_of_nonneg]
    · simpa [div_eq_inv_mul] using htest r hp hsmall
    · exact mul_nonneg (inv_nonneg.mpr (by positivity)) (integral_nonneg fun _ => norm_nonneg _)

private theorem no_angular_of_constant {l : Filter ℕ} [l.NeBot] {F : ℕ → ℂ → ℂ}
    {w c : ℂ}
    (hconst : CoefficientSpec.CoefficientTendstoLocallyL1 l (fun _ => univ) F univ (fun _ => c)) :
    ¬ AngularSpec.AngularSingularity l (fun _ => univ) F w := by
  rintro ⟨r, hr, τ, ν, hτ, hunit, _, hν, hlim⟩
  have he : (fun _ : ℂ => c) =ᵐ[DiskSpec.planeArea.restrict (disk w r)] (ν : ℂ → ℂ) :=
    localL1_unique (M := .plane) (D := disk w r) Metric.isOpen_ball
      (localL1_mono hconst (subset_univ _)) hlim (Eventually.of_forall fun _ => EventuallyEq.rfl)
  have he' : (fun _ : ℂ => c) =ᵐ[DiskSpec.planeArea.restrict (disk w r \ {w})]
      (ν : ℂ → ℂ) := ae_restrict_of_ae_restrict_of_subset sdiff_subset he
  exact angularPhase_noContinuousRepresentative hr hτ hunit
    ⟨fun _ => c, continuousOn_const, Filter.EventuallyEq.trans he' hν⟩

private theorem active_mem_julia {d : ℕ} {f : Rat d} {x c : S}
    (hx : x ∈ DynSpec.juliaSet f) (hc : c ∈ activeCriticalSet f x) : c ∈ DynSpec.juliaSet f := by
  have hmap : MapsTo f.val (DynSpec.juliaSet f) (DynSpec.juliaSet f) := by
    intro z hz
    change z ∈ f.val ⁻¹' DynSpec.juliaSet f
    rwa [juliaSet_preimage f]
  have h₀ := mem_iInter.mp hc.1 0
  exact closure_minimal (by
    rintro _ ⟨j, _, rfl⟩
    exact hmap.iterate j hx) (juliaSet_closed f) h₀

private theorem firstEntry_exists {d : ℕ} {f : Rat d} {x p q : S}
    {r : S → ℝ} {β : ℝ} (hβ : 0 < β) (hr : ∀ c, 0 < r c)
    (hq : q ∈ activeCriticalSet f x)
    (hclose : q ∈ closure (range (fun n => iter f (n + 1) p))) :
    ∃ M : ℕ, 0 < M ∧
      (∃ c ∈ activeCriticalSet f x, sDist c (iter f M p) < Real.arctan (r c * β)) ∧
      ∀ j, 0 < j → j < M → ∀ c ∈ activeCriticalSet f x,
        Real.arctan (r c * β) ≤ sDist c (iter f j p) := by
  classical
  let : MetricSpace S := sphericalSpace
  let hit := fun j => 0 < j ∧ ∃ c ∈ activeCriticalSet f x,
    sDist c (iter f j p) < Real.arctan (r c * β)
  have hex : ∃ j, hit j := by
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.mp hclose _
      (Real.arctan_pos.mpr (mul_pos (hr q) hβ))
    exact ⟨j + 1, Nat.succ_pos _, q, hq, by
      simpa only [sphericalSpace_dist] using hj⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro j hj hlt c hc
  exact le_of_not_gt fun h => Nat.find_min hex hlt ⟨hj, c, hc, h⟩

set_option maxHeartbeats 1200000 in
theorem regularJuliaField_conditional :
    HiActiveReturnSpec.hi_active_return_type →
    HiActiveScalesSpec.hi_active_scales_type →
    TrFlightSpec.criticalFlightTransfer_type →
    IndRegularSpec.regularJuliaField_type := by
  classical
  intro returns scales transfer d hd f μ hμ hnz
  by_contra hnoreg
  obtain ⟨x, hxJ, hunit, hmark, havoid⟩ := existsJuliaLebesgueMark hd f μ hμ hnz
  obtain ⟨⟨p, hp⟩, δ, hδ, _, hinactive⟩ :=
    activeCriticalOrbit f hd μ hμ hnz hnoreg x hxJ havoid .finite (μ x) hmark hunit
  obtain ⟨H, hH⟩ := exists_twoLevelSystem f hd x
  obtain ⟨σ, hσ⟩ := exists_twoLevelSeparation f x H hH
  obtain ⟨hpos, _, ⟨B, hB, hbound⟩, hdecay⟩ := maxLevelRadius_properties f x H hH
  obtain ⟨_, _, ⟨a, lower, upper, ha, hlower, hupper, hdisk⟩⟩ := ind_two f x H σ hH hσ
  obtain ⟨ath, C, hath, hC, hhistory⟩ := samehistory f x H σ hH hσ
  obtain ⟨thick, _, decay, _⟩ := samehistory_uniform f x H hH
  obtain ⟨_, _, q₀, hq₀, hclose⟩ :=
    returns hd f μ x .finite (μ x) H hμ hnz hnoreg hxJ hmark hunit havoid hH p hp
  have hscales := (scales hd f μ x .finite (μ x) H hμ hnz hnoreg hxJ hmark hunit havoid hH).2
  -- The entry disk fits both separated-disk estimates. Its physical radius
  -- is at least half its coordinate radius, uniformly on all active labels.
  let β := min (min (a / 2) (ath / 2)) (1 / B)
  let α := 3 * a / 4
  have hβ : 0 < β := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hβa : β ≤ a / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hβath : β ≤ ath / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hβB : β ≤ 1 / B := min_le_right _ _
  have hβα : β < α := by dsimp [α]; linarith
  have hαa : α ≤ a := by dsimp [α]; linarith
  let r := HiTwoDefsSpec.maxLevelRadius f H
  have hr : ∀ n c, 0 < r n c := fun n c => hpos c n
  have first (n : ℕ) := firstEntry_exists hβ (hr n) hq₀ hclose
  choose M hM landing earlier using first
  choose qn hqn hhit using landing
  choose i hi using fun n : ℕ => hσ.2 (qn n) n
  have chart_exists (c : S) : ∃ k : SphereCoordinate, c ∈ (sphereCoordinate k).source := by
    obtain ⟨k, _, hk, _⟩ := exists_rotation_center c
    exact ⟨k, hk⟩
  choose k hk using chart_exists
  let phase : DiskSpec.UnitPhase := ⟨1, norm_one⟩
  have coord_exists (n : ℕ) :
      ∃ z ∈ disk 0 β, A (k (qn n)) phase (qn n) (r n (qn n)) z = iter f (M n) p := by
    have hm := physicalChart_disk (k (qn n)) phase (qn n) (hk _) (r n (qn n)) (hr _ _)
      (Real.arctan (r n (qn n) * β))
      (Real.arctan_nonneg.mpr (mul_nonneg (hr _ _).le hβ.le)) (Real.arctan_lt_pi_div_two _)
    rw [Real.tan_arctan, mul_div_cancel_left₀ _ (hr _ _).ne'] at hm
    change iter f (M n) p ∈ A (k (qn n)) phase (qn n) (r n (qn n)) '' disk 0 β
    rw [hm]
    exact hhit n
  choose Z hZ hZe using coord_exists
  have hZn (n : ℕ) : ‖Z n‖ < β := by simpa [DiskSpec.disk, Metric.mem_ball] using hZ n
  have hland (n : ℕ) :
      iter f (M n) p ∈ A (k (qn n)) phase (qn n) (r n (qn n)) ''
        Metric.closedBall (0 : ℂ) (4 * ath) := by
    refine ⟨Z n, ?_, hZe n⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [hZn n]
  have hpJ := active_mem_julia hxJ hp
  have histories (n : ℕ) := hhistory _ n (i n) (hi n) _ phase (hk _) (M n) p (hland n)
  -- The same system chosen at the landing is used at every level of this flight.
  let levelsAt (n : ℕ) : LevelHistory f :=
    { seed := H (i n)
      admissible := (hH.2 (i n)).1
      base := n
      length := M n
      length_pos := hM n
      source := p
      source_mem_julia := hpJ
      source_mem_level := by
        have h := (histories n).1 (M n) le_rfl
        rw [Nat.sub_self] at h
        exact h }
  let u : FreeUltrafilter := ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩
  have : (freeFilter u).NeBot := u.val.neBot
  let levels : LevelHistorySequence f u :=
    { history := levelsAt
      base_tendsto := tendsto_id'.mpr u.property
      uniform_thickness := by
        obtain ⟨⟨t, ht, trip⟩, l, h, hl, hh, comp⟩ := thick
        have hsub : range (fun j : ℕ × ℕ => LeveldefsSpec.levelDomain f (levelsAt j.1).seed j.2) ⊆
            range (fun j : Fin 2 × ℕ => twoLevelDomain f H j.1 j.2) := by
          rintro U ⟨⟨n, j⟩, rfl⟩
          exact ⟨(i n, j), rfl⟩
        exact ⟨⟨t, ht, fun U hU => trip U (hsub hU)⟩, l, h, hl, hh,
          fun U hU => comp U (hsub hU)⟩
      uniform_decay := by
        intro ε hε
        obtain ⟨N, hN⟩ := decay ε hε
        exact ⟨N, fun n j hj z hz => hN (i n) j hj z hz⟩ }
  obtain ⟨crit, hcrit, _⟩ := rat_total_ramification hd f
  have hfin : (activeCriticalSet f x).Finite :=
    crit.finite_toSet.subset fun z hz => (hcrit z).mpr hz.2
  -- Fix the target on a large set before taking the limit in its charts.
  obtain ⟨q, hq, hqeq⟩ := (Ultrafilter.eventually_exists_mem_iff (f := u.val)
    (P := fun q n => qn n = q) hfin).mp (Eventually.of_forall fun n => ⟨qn n, hqn n, rfl⟩)
  have hqeq' : ∀ᶠ n in freeFilter u, qn n = q := hqeq
  have hqJ := active_mem_julia hxJ hq
  obtain ⟨w, hw, hW⟩ := (isCompact_closedBall (0 : ℂ) β).ultrafilter_le_nhds'
    (u.val.map Z) (show ∀ᶠ n in freeFilter u, Z n ∈ Metric.closedBall (0 : ℂ) β from
      Eventually.of_forall fun n => Metric.ball_subset_closedBall (hZ n))
  have hwα : w ∈ disk 0 α := Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt hβα)
  let segment : CriticalFlightSegment f u :=
    { levels := levels
      p := ⟨p, hp.2⟩
      q := ⟨q, hq.2⟩
      p_julia := hpJ
      q_julia := hqJ
      critical_source := Eventually.of_forall fun _ => rfl }
  let units (n : ℕ) : HistoryUnits f := fun c =>
    if c.val ∈ activeCriticalSet f x then ⟨r n c.val, hr _ _⟩ else ⟨B, hB⟩
  have hlate : HiLevelSequenceSpec.HasTransferCutoffs levels (fun _ _ => 0) units := by
    refine ⟨B, hB, Eventually.of_forall fun n => ⟨?_, ?_⟩⟩
    · intro c
      by_cases hc : c.val ∈ activeCriticalSet f x
      · simpa [units, hc, r] using hbound c.val n
      · simp [units, hc]
    · intro c j hj
      have hj0 : j = 0 := by
        change (0 : ℕ∞) = (j : ℕ∞) at hj
        exact_mod_cast hj.symm
      subst j
      have hrad : R ((levels.history n).level 0) c.val ≤ r n c.val := by
        change R (historyLevel f (H (i n)) n 0) c.val ≤ r n c.val
        exact (histories n).2.2.2 0 c.val
      by_cases hc : c.val ∈ activeCriticalSet f x
      · simpa [units, hc] using hrad
      · simpa [units, hc] using hrad.trans (hbound c.val n)
  have hclear : ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in freeFilter u, ∀ j : ℕ,
      1 ≤ j → j < segment.length n → ∀ c : HistoryCriticalPoint f,
        γ * (units n c).val ≤ sDist (iter f j p) c.val := by
    refine ⟨min (β / 2) (δ / B), lt_min (by positivity) (by positivity),
      Eventually.of_forall fun n j hj hjM c => ?_⟩
    by_cases hc : c.val ∈ activeCriticalSet f x
    · have hbr : r n c.val * β ≤ 1 := by
        calc
          r n c.val * β ≤ B * β := mul_le_mul_of_nonneg_right (hbound _ _) hβ.le
          _ ≤ B * (1 / B) := mul_le_mul_of_nonneg_left hβB hB.le
          _ = 1 := by field_simp
      have hlow := half_le_arctan (mul_nonneg (hr _ _).le hβ.le) hbr
      have hfirst := earlier n j hj hjM c.val hc
      have hsym : sDist c.val (iter f j p) = sDist (iter f j p) c.val := by
        let : MetricSpace S := sphericalSpace
        exact (sphericalSpace_dist _ _).symm.trans ((dist_comm _ _).trans
          (sphericalSpace_dist _ _))
      rw [hsym] at hfirst
      simp only [units, hc, ite_true]
      calc
        _ ≤ (β / 2) * r n c.val := mul_le_mul_of_nonneg_right (min_le_left _ _) (hr _ _).le
        _ = r n c.val * β / 2 := by ring
        _ ≤ _ := hlow.trans hfirst
    · have hd := hinactive p hp j c.val ⟨c.property, hc⟩
      simp only [units, hc, ite_false]
      calc
        _ ≤ (δ / B) * B := mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le
        _ = δ := by field_simp
        _ ≤ _ := hd
  have htarget : HiTargetDefsSpec.HasTransferTarget levels (k q) phase q (fun n => r n q) α := by
    refine ⟨lower, upper, ?_⟩
    filter_upwards [hqeq'] with n he
    have hsep := hi n
    rw [he] at hsep
    have hall := hdisk q n (i n) hsep (k q) phase (hk q)
    have hsmall : A (k q) phase q (r n q) '' Metric.closedBall (0 : ℂ) (4 * α) ⊆
        A (k q) phase q (r n q) '' Metric.closedBall (0 : ℂ) (4 * a) :=
      image_mono (Metric.closedBall_subset_closedBall (by linarith))
    have hcenter : q ∈ A (k q) phase q (r n q) '' Metric.closedBall (0 : ℂ) (4 * a) := by
      refine ⟨0, Metric.mem_closedBall_self (by positivity), ?_⟩
      simpa only [DiskSpec.A, mul_zero] using rotationAt_center (k q) phase q (hk q)
    have hqcmp := hall q hcenter
    exact ⟨hq.2, hqJ, hk q, hr n q, by dsimp [α]; positivity, hlower, hupper,
      hqcmp.2.1, hqcmp.2.2.1, fun z hz => (hall z (hsmall hz)).1,
      fun z hz => ⟨(hall z (hsmall hz)).2.1, (hall z (hsmall hz)).2.2.1⟩⟩
  have hsource_pos (n : ℕ) : 0 < segment.sourceRadius n :=
    (mul_pos hC (hr _ _)).trans_le (histories n).2.2.1
  have hsource_lim : Tendsto segment.sourceRadius (freeFilter u) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := decay ε hε
    filter_upwards [u.property (eventually_ge_atTop N)] with n hn
    rw [Real.dist_eq, sub_zero]
    exact hN (i n) (n + M n) (by omega) p hpJ
  have hq_lim : Tendsto (fun n => r n q) (freeFilter u) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hdecay ε hε
    filter_upwards [u.property (eventually_ge_atTop N)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (hr n q)]
    exact hN n hn q hqJ
  let flight : CriticalFlightData f u :=
    { toCriticalFlightSegment := segment
      degree_ge_two := hd
      μ := μ
      normalized := hμ
      xStar := x
      xStar_lebesgue := flightMark_of_finiteMark hμ.2 hmark hunit
      pCoord := k p
      pPhase := phase
      p_in_chart := hk p
      qCoord := k q
      qPhase := phase
      r := fun n => r n q
      α₀ := α
      cutoffs := fun _ _ => 0
      units := units
      target := htarget
      late := hlate
      early := Eventually.of_forall fun n c j hj hlt => (not_lt_of_ge (zero_le : (0 : ℕ∞) ≤ (j : ℕ∞)) hlt).elim
      landingCoords := Z
      varpi := w
      varpi_mem := hwα
      landing_eq := hqeq'.mono fun n hn => by
        change A (k q) phase q (r n q) (Z n) = iter f (M n) p
        simpa only [hn] using hZe n
      landing_tendsto := hW
      intermediate_clearance := hclear
      witnessPrefix := none
      source_case := (hscales p hp).2 u (k p) phase _ (hk p)
        (Eventually.of_forall hsource_pos) hsource_lim }
  obtain ⟨_, hang, _, _⟩ := transfer flight
  obtain ⟨ω, hconst⟩ := (hscales q hq).2 u (k q) phase _ (hk q)
    (Eventually.of_forall fun n => hr n q) hq_lim
  exact no_angular_of_constant hconst hang

end YeChenII

theorem _root_.«YeChenII».«regularJuliaField» : _root_.«YeChenII».«IndRegularSpec».«regularJuliaField_type» :=
  @_root_.«YeChenII».«regularJuliaField_conditional» (@_root_.«YeChenII».«hi_active_return») (@_root_.«YeChenII».«hi_active_scales») (@_root_.«YeChenII».«criticalFlightTransfer»)
