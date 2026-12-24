import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiOnCircle
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrFlight
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Samehistory
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiTestChoices
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiWitnessScale
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiAngleTransport
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiIntermediate
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrFlight
open Set Filter MeasureTheory
open scoped ENNReal Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

open private coordinate_coefficient_measurable coordinate_coefficient_bound
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Mark
open private regular_limit_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRotations
open private localL1_mono from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiAngleTransport
open private localL1_unique from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport

private theorem flightLebesguePoint_of_value {μ : CoefficientSpec.SphereCoefficient univ}
    {x : S} {k : SphereCoordinate} {v : ℂ} (hμ : CoefficientSpec.CoefficientNormalized μ)
    (h : MarkSpec.coefficientLebesgueValue k μ x v) (hv : ‖v‖ = 1) :
    HiFlightDataSpec.FlightUnitLebesguePoint μ x := by
  have hb : ∀ᵐ p ∂DiskSpec.sphericalArea, ‖μ p‖ ≤ 1 := by
    have hn : ∀ᵐ p ∂DiskSpec.sphericalArea, ‖μ p‖ = 0 ∨ ‖μ p‖ = 1 := by
      simpa only [CoefficientSpec.CoefficientNormalized, Measure.restrict_univ] using hμ
    filter_upwards [hn] with p hp
    rcases hp with hp | hp <;> simp [hp]
  have hloc := (memLp_top_of_bound (μ := (volume : Measure ℂ))
    (coordinate_coefficient_measurable k μ).aestronglyMeasurable
    1 (coordinate_coefficient_bound k μ hb)).locallyIntegrable (by simp)
  refine ⟨k, ⟨v, hv⟩, h.1,
    ⟨1, one_pos, (hloc.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall⟩, ?_⟩
  apply tendsto_order.2
  refine ⟨?_, ?_⟩
  · intro l hl
    apply Eventually.of_forall
    intro r
    exact hl.trans_le (integral_nonneg fun _ => norm_nonneg _)
  · intro ε hε
    obtain ⟨δ, hδ, hb⟩ := h.2 ε hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ),
      self_mem_nhdsWithin] with r hrδ hr
    rw [setAverage_eq]
    simpa [DiskSpec.disk, DiskSpec.planeArea, measureReal_def, Complex.volume_ball,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (le_of_lt hr),
      div_eq_inv_mul, mul_comm Real.pi] using hb r hr hrδ

private theorem regularLimit_excludes_angular {ι : Type*} {l : Filter ι} [l.NeBot]
    {k : SphereCoordinate} {phase : DiskSpec.UnitPhase} {q : S} {r : ι → ℝ}
    {μ : CoefficientSpec.SphereCoefficient univ} {θ : ℝ} {w : ℂ}
    (hreg : AngularSpec.NormalizedRegularLimit l k phase q r μ θ)
    (hw : w ∈ DiskSpec.disk 0 θ) :
    ¬ AngularSpec.AngularSingularity l (fun _ => univ)
      (fun n => CoefficientSpec.planeSphereBeltramiPull (DiskSpec.A k phase q (r n)) μ) w := by
  obtain ⟨_, _, hθ, ω, G, hG, _, _, hlim⟩ := hreg
  rintro ⟨ρ, hρ, τ, ν, hτ, hu, _, hν, hconv⟩
  obtain ⟨β, hβ, hsub⟩ := Metric.isOpen_iff.mp
    (Metric.isOpen_ball.inter Metric.isOpen_ball : IsOpen (DiskSpec.disk 0 θ ∩ DiskSpec.disk w ρ))
    w ⟨hw, Metric.mem_ball_self hρ⟩
  have h₁ : DiskSpec.disk w β ⊆ DiskSpec.disk 0 θ := hsub.trans inter_subset_left
  have h₂ : DiskSpec.disk w β ⊆ DiskSpec.disk w ρ := hsub.trans inter_subset_right
  have he := localL1_unique (M := .plane) (D := DiskSpec.disk w β) Metric.isOpen_ball
    (localL1_mono hlim h₁) (localL1_mono hconv h₂)
    (Eventually.of_forall fun _ => EventuallyEq.rfl)
  refine angularPhase_noContinuousRepresentative hβ (hτ.mono h₂)
    (fun z hz => hu z (h₂ hz)) ⟨_, (regular_limit_continuous ω hθ hG).mono h₁, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset he,
    ae_restrict_of_ae_restrict_of_subset (sdiff_subset_sdiff_left h₂) hν] with z hz hz'
  exact hz.trans hz'

private theorem coordinateDistance_in_chart (k : SphereCoordinate) (v : DiskSpec.UnitPhase)
    (q : S) (hq : q ∈ (sphereCoordinate k).source) (r : ℝ) (hr : 0 ≤ r) (z : ℂ) :
    HiTwoDefsSpec.criticalCoordinateDistance q (DiskSpec.A k v q r z) =
      ENNReal.ofReal (r * ‖z‖) := by
  have hdist (y : S) :
      HiTwoDefsSpec.criticalCoordinateDistance q y = criticalCoordinateDistance q y := by
    unfold HiTwoDefsSpec.criticalCoordinateDistance criticalCoordinateDistance
    by_cases hy : DiskSpec.sphericalDist y q = Real.pi / 2
    · rw [ite_eq_left hy]
    · rw [ite_eq_right hy]
  rw [hdist]
  have h := criticalCoordinateDistance_rotation k v q hq ((r : ℂ) * z)
  simpa only [DiskSpec.A, Complex.ofReal_one, one_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr] using h

set_option maxHeartbeats 1000000 in
theorem firstEntryOnCircle_conditional :
    HiIntermediateSpec.firstEntryIntermediate_type →
    TrFlightSpec.criticalFlightTransfer_type →
    HiOnCircleSpec.firstEntryOnCircle_type := by
  classical
  intro hinter hflight d hd f x H u b μ k phase σ aStar R kStar vStar a δ lam t D
    hsetup hμ hx havoid hleb hv hbad hsize hretain hslack hdepth
  obtain ⟨p, q, L, z, w, γ, B, hp, hq, hz, hw, hγ, hB, hentry⟩ :=
    hinter hd f x H u b μ k phase σ aStar R kStar vStar a δ lam t D
      hsetup hμ hx havoid hleb hv hbad hsize hretain hslack hdepth
  refine ⟨p, q, L, z, w, γ, B, hp, hq, hz, le_antisymm hw ?_, hγ, hB, hentry⟩
  by_contra! hinterior
  obtain ⟨α, hwα, hαt⟩ := exists_between hinterior
  have hα : 0 < α := (norm_nonneg w).trans_lt hwα
  have hsetupData := hsetup
  obtain ⟨hH, hb, hsep, haStar, hR, hRbound, C, hC, hdisk⟩ := hsetupData
  have ht : t q ≤ 1 := by
    by_cases hg : q ∈ HiTestsSpec.firstEntryGood f x H u b
    · exact (hsize.2.1 q hg).2.1
    · rw [hsize.2.2 q ⟨hq, hg⟩]
  have hlam : 0 < lam := by linarith [hretain.1]
  have hαa : α < aStar := calc
    α < lam * t q := hαt
    _ ≤ lam := by simpa using mul_le_mul_of_nonneg_left ht hlam.le
    _ < aStar := by linarith [hretain.2.1]
  have hqchart := hsize.1 q hq
  have hpchart := hsize.1 p hp.1
  have hdisj : Disjoint (forwardOrbit f x) (criticalSet univ f.val) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨j, rfl⟩ hc
    exact havoid j hc
  obtain ⟨_, _, hJulia, η, hη, _, hinactive⟩ := orbitAvoid hd f x hx hdisj
  let pc : HistorySpec.HistoryCriticalPoint f := ⟨p, hp.1.2⟩
  let qc : HistorySpec.HistoryCriticalPoint f := ⟨q, hq.2⟩
  let r := fun n => HiTwoDefsSpec.maxLevelRadius f H (b n) q
  let m := fun n c => HiTestsSpec.firstEntryCutoff f x H u b n (D n) lam t c
  let s := fun n c => HiTestsSpec.firstEntryUnit f x H u b n (D n) lam t R c
  let M := fun n => max 1 (m n p)
  have hM : ∀ᶠ n in freeFilter u, M n = m n p :=
    hentry.mono fun n hn => max_eq_right hn.2.2.2.2.1
  choose system hsystem using fun n => hsep.2 q (b n)
  have hpU (n : ℕ) : p ∈ HistorySpec.historyLevel f (H (system n)) (b n) (M n) :=
    fun h => disjoint_left.mp ((hH.2 (system n)).2 p (mem_insert_of_mem _ hp.1.2))
      h (mem_range_self (b n + M n))
  obtain ⟨hthick, _, hdecay, _⟩ := samehistory_uniform f x H hH
  let levels : HiLevelSequenceSpec.LevelHistorySequence f u :=
    { history := fun n => ⟨H (system n), (hH.2 (system n)).1, b n, M n,
        le_max_left 1 _, p, hJulia hp.1.1, hpU n⟩
      base_tendsto := hb.mono_left u.property
      uniform_thickness := by
        have hsub : range (fun v : ℕ × ℕ => LeveldefsSpec.levelDomain f
            (H (system v.1)) v.2) ⊆
            range (fun v : Fin 2 × ℕ => twoLevelDomain f H v.1 v.2) := by
          rintro _ ⟨⟨n, j⟩, rfl⟩
          exact ⟨(system n, j), rfl⟩
        obtain ⟨⟨ε, hε, htriple⟩, l, h, hl, hh, hcmp⟩ := hthick
        exact ⟨⟨ε, hε, fun U hU => htriple U (hsub hU)⟩,
          l, h, hl, hh, fun U hU => hcmp U (hsub hU)⟩
      uniform_decay := fun ε hε => by
        obtain ⟨N, hN⟩ := hdecay ε hε
        exact ⟨N, fun n j hj c hc => hN (system n) j hj c hc⟩ }
  let segment : HiFlightDataSpec.CriticalFlightSegment f u :=
    ⟨levels, pc, qc, hJulia hp.1.1, hJulia hq.1, Eventually.of_forall fun _ => rfl⟩
  let cutoffs : ℕ → HistorySpec.HistoryCutoffs f := fun n c => (m n c.val : ℕ∞)
  let units : ℕ → HistorySpec.HistoryUnits f := fun n c =>
    ⟨s n c.val, ((firstEntryUnitTests f x H u b σ aStar R n (D n) lam t
      hsetup c.val c.property).1).1⟩
  have hpos (n : ℕ) : 0 < r n := (maxLevelRadius_properties f x H hH).1 q (b n)
  have hcoords : ∀ᶠ n in freeFilter u, ‖z n‖ < α := by
    exact hz.norm.eventually (Iio_mem_nhds hwα)
  have hlanding : ∀ᶠ n in freeFilter u,
      DiskSpec.A (k q) (phase q) q (r n) (z n) = segment.landing n := by
    filter_upwards [hentry, hM] with n hn hm
    change _ = ratIterate f (M n) p
    rw [hm]
    obtain ⟨_, _, _, _, _, _, _, heq, _⟩ := hn
    exact heq
  have hall (n : ℕ) {v : ℂ} (hv : ‖v‖ ≤ 4 * α) :=
    hdisk (k q) (phase q) q hqchart (system n) (b n) (hsystem n)
      (DiskSpec.A (k q) (phase q) q (r n) v)
      ⟨v, Metric.mem_closedBall.2 (by rw [dist_zero_right]; linarith), rfl⟩
  have hdiv (n : ℕ) : (1 / C) * r n = r n / C :=
    ((div_eq_mul_one_div (r n) C).trans (mul_comm _ _)).symm
  have htarget : HiTargetDefsSpec.HasTransferTarget levels (k q) (phase q) q r α := by
    refine ⟨1 / C, C, Eventually.of_forall fun n => ?_⟩
    have hzero := hall n (v := 0) (by simp [hα.le])
    have hcenter : DiskSpec.A (k q) (phase q) q (r n) 0 = q := by
      simpa [DiskSpec.A] using rotationAt_center (k q) (phase q) q hqchart
    rw [hcenter] at hzero
    refine ⟨hq.2, hJulia hq.1, hqchart, hpos n, hα, by positivity, by linarith,
      ?_, hzero.2.2.1, ?_, ?_⟩
    · rw [hdiv]
      exact hzero.2.1
    · rintro _ ⟨v, hv, rfl⟩
      exact (hall n (by simpa [dist_zero_right] using Metric.mem_closedBall.mp hv)).1
    · rintro _ ⟨v, hv, rfl⟩
      have h := (hall n (by simpa [dist_zero_right] using Metric.mem_closedBall.mp hv)).2
      exact ⟨by rw [hdiv]; exact h.1, h.2.1⟩
  have hlate : HiLevelSequenceSpec.HasTransferCutoffs levels cutoffs units := by
    refine ⟨R, hR, Eventually.of_forall fun n => ⟨?_, ?_⟩⟩
    · intro c
      exact (firstEntryUnitTests f x H u b σ aStar R n (D n) lam t
        hsetup c.val c.property).1.2.1
    · intro c j hj
      have he : m n c.val = j := by exact WithTop.coe_injective hj
      subst j
      exact (firstEntryUnitTests f x H u b σ aStar R n (D n) lam t
        hsetup c.val c.property).1.2.2 (system n)
  have hearly : HiTargetDefsSpec.HasEarlyCriticalDiskExclusion u cutoffs
      (fun n => DiskSpec.A (k q) (phase q) q (r n)) α := by
    refine Eventually.of_forall fun n c j hj hcut hmem => ?_
    obtain ⟨v, hv', hv⟩ := hmem
    have hlt : j < m n c.val := WithTop.coe_lt_coe.mp hcut
    have htest := firstEntry_avoidance f x H u b n (D n) lam t c.val c.property j hj hlt q hq
    rw [← hv, coordinateDistance_in_chart (k q) (phase q) q hqchart (r n) (hpos n).le] at htest
    have hvnorm : ‖v‖ < α := by simpa [DiskSpec.disk, dist_zero_right] using hv'
    have hre : r n * ‖v‖ ≤ lam * t q * r n := by
      rw [mul_comm (lam * t q)]
      exact mul_le_mul_of_nonneg_left (hvnorm.trans hαt).le (hpos n).le
    exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal hre)) htest
  have hclear : ∃ γ' : ℝ, 0 < γ' ∧ ∀ᶠ n in freeFilter u,
      ∀ j : ℕ, 1 ≤ j → j < segment.length n → ∀ c : HistorySpec.HistoryCriticalPoint f,
        γ' * (units n c).val ≤ DiskSpec.sphericalDist (ratIterate f j p) c.val := by
    refine ⟨min γ (η / R), lt_min hγ (div_pos hη hR), ?_⟩
    filter_upwards [hentry, hM] with n hn hm j hj hjM c
    change j < M n at hjM
    rw [hm] at hjM
    change min γ (η / R) * s n c.val ≤ _
    by_cases hc : c.val ∈ HiActiveDefsSpec.activeCriticalSet f x
    · have hsc : s n c.val ≤ HiTwoDefsSpec.maxLevelRadius f H (b n) c.val := by
        simp only [s, HiTestsSpec.firstEntryUnit, ite_eq_left hc]
        exact (maxLevelRadius_properties f x H hH).2.1 c.val (Nat.le_add_right _ _)
      have hspos : 0 ≤ s n c.val := (units n c).property.le
      calc
        _ ≤ γ * s n c.val := mul_le_mul_of_nonneg_right (min_le_left ..) hspos
        _ ≤ γ * HiTwoDefsSpec.maxLevelRadius f H (b n) c.val := mul_le_mul_of_nonneg_left hsc hγ.le
        _ ≤ _ := by
          obtain ⟨_, _, _, _, _, _, _, _, _, hordinary, _⟩ := hn
          exact hordinary j hj hjM c.val hc
    · have hs : s n c.val = R := by simp [s, HiTestsSpec.firstEntryUnit, hc]
      rw [hs]
      calc
        _ ≤ (η / R) * R := mul_le_mul_of_nonneg_right (min_le_right ..) hR.le
        _ = η := div_mul_cancel₀ _ hR.ne'
        _ ≤ _ := hinactive p hp.1 j c.val ⟨c.property, hc⟩
  obtain ⟨K, hK, hcompare⟩ := (ind_two f x H σ hH hsep).1
  have hsrc : ∀ᶠ n in freeFilter u,
      K * s n p ≤ segment.sourceRadius n ∧ segment.sourceRadius n ≤ s n p := by
    filter_upwards [hcoords, hlanding, hM] with n hn hland hm
    have hs := (hall n (v := z n) (by linarith)).2.2.2
    rw [hland] at hs
    have hsep' : IsLevelSeparated f H σ (system n) (b n + M n) p := by
      change σ ≤ DiskSpec.sphericalDistToSet ((f.val^[b n + M n]) p) _
      rw [Function.iterate_add_apply]
      exact hs
    have he : s n p = HiTwoDefsSpec.maxLevelRadius f H (b n + M n) p := by
      simp [s, HiTestsSpec.firstEntryUnit, hp.1, hm, m]
    rw [he]
    exact hcompare p (b n + M n) (system n) hsep'
  have hprefix : ∀ᶠ n in freeFilter u, ∃ I : S → S,
      TrDefWitnessSpec.StrongWitness f x p (s n p) (s n) B (L n) I :=
    hentry.mono fun n hn => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hstrong, _⟩ := hn
      exact hstrong
  let I : ℕ → S → S := fun n => if h : ∃ I : S → S,
      TrDefWitnessSpec.StrongWitness f x p (s n p) (s n) B (L n) I
    then h.choose else id
  let incoming : HiFlightDataSpec.FlightWitnessPrefix := ⟨B * max 1 (1 / K), L, I⟩
  have hnewB : 8 ≤ incoming.bound := calc
    8 ≤ B := hB
    _ = B * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left ..) (by linarith)
  have hnews : ∀ᶠ n in freeFilter u, 0 < segment.sourceRadius n := by
    filter_upwards [hsrc] with n hn
    exact (mul_pos hK (units n pc).property).trans_le hn.1
  have hnewsWitness : ∀ᶠ n in freeFilter u,
      TrDefWitnessSpec.StrongWitness f x p (segment.sourceRadius n)
        (HiFlightDataSpec.flightUnitsOnSphere (units n)) incoming.bound (L n) (I n) := by
    filter_upwards [hsrc, hprefix, hnews] with n hn hI hs
    have hI' : TrDefWitnessSpec.StrongWitness f x p (s n p) (s n) B (L n) (I n) := by
      simpa only [I, dite_eq_left hI] using hI.choose_spec
    have hW := strongWitnessRescale hI' hs
    have hscale : max (s n p / segment.sourceRadius n) (segment.sourceRadius n / s n p) ≤
        max 1 (1 / K) := by
      apply max_le
      · refine ((div_le_div_iff₀ hs hK).2 ?_).trans (le_max_right _ _)
        simpa [mul_comm] using hn.1
      · exact ((div_le_one (units n pc).property).2 hn.2).trans (le_max_left _ _)
    have hW' := strongWitnessMono hW (mul_le_mul_of_nonneg_left hscale (by linarith : 0 ≤ B))
    refine ⟨hW'.1, ?_, ?_⟩
    · intro c hc
      simpa [HiFlightDataSpec.flightUnitsOnSphere, hc, units] using hW'.2.1 c hc
    · intro j hj c hc
      simpa [HiFlightDataSpec.flightUnitsOnSphere, hc, units, incoming] using hW'.2.2 j hj c hc
  have hbig : ScaleIsBigO (freeFilter u) (fun n => (units n pc).val) segment.sourceRadius := by
    refine ⟨hnews, Asymptotics.IsBigO.of_bound (1 / K) ?_⟩
    filter_upwards [hsrc, hnews] with n hn hs
    rw [Real.norm_of_nonneg (units n pc).property.le, Real.norm_of_nonneg hs.le]
    calc
      _ ≤ segment.sourceRadius n / K :=
        (le_div_iff₀ hK).2 (by simpa [mul_comm] using hn.1)
      _ = _ := (div_eq_mul_one_div _ _).trans (mul_comm _ _)
  let flight : HiFlightDataSpec.CriticalFlightData f u :=
    { toCriticalFlightSegment := segment
      degree_ge_two := hd
      μ := μ
      normalized := hμ
      xStar := x
      xStar_lebesgue := flightLebesguePoint_of_value hμ.2 hleb hv
      pCoord := k p
      pPhase := phase p
      p_in_chart := hpchart
      qCoord := k q
      qPhase := phase q
      r := r
      α₀ := α
      cutoffs := cutoffs
      units := units
      target := htarget
      late := hlate
      early := hearly
      landingCoords := z
      varpi := w
      varpi_mem := by simpa [DiskSpec.disk, dist_zero_right] using hwα
      landing_eq := hlanding
      landing_tendsto := hz
      intermediate_clearance := hclear
      witnessPrefix := some incoming
      source_case := ⟨hnewB, hnewsWitness, hbig⟩ }
  have hresult := hflight flight
  by_cases hg : q ∈ HiTestsSpec.firstEntryGood f x H u b
  · obtain ⟨θ, hθ, hreg⟩ := (hsize.2.1 q hg).2.2
    have hwθ : w ∈ DiskSpec.disk 0 θ := by
      change dist w 0 < θ
      rw [dist_zero_right]
      calc
        ‖w‖ ≤ lam * t q := hw
        _ ≤ aStar * t q := mul_le_mul_of_nonneg_right (by linarith [hretain.2.1])
          (hsize.2.1 q hg).1.le
        _ < θ := hθ
    let : NeBot (freeFilter u) := inferInstanceAs (NeBot u.val.toFilter)
    exact regularLimit_excludes_angular (l := freeFilter u) (k := k q) (phase := phase q)
      (q := q) (r := r) (μ := μ) hreg hwθ hresult.2.1
  · obtain ⟨B', _, hW⟩ := hresult.2.2.2 incoming rfl
    exact hg ⟨hq, B', hW.mono fun n ⟨J, hJ⟩ => ⟨flight.totalLength n, J, hJ.1⟩⟩

end YeChenII

theorem _root_.«YeChenII».«firstEntryOnCircle» : _root_.«YeChenII».«HiOnCircleSpec».«firstEntryOnCircle_type» :=
  @_root_.«YeChenII».«firstEntryOnCircle_conditional» (@_root_.«YeChenII».«firstEntryIntermediate») (@_root_.«YeChenII».«criticalFlightTransfer»)
