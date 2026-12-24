import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiEnergyContacts
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiEnergyData
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.RbPair
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

open Set Filter MeasureTheory D12Complex
open scoped Topology

noncomputable section

namespace YeChenII

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private boundary_pos hyperbolic_of_triple from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private disk_eq_ball from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.GreenDecay
open private thick_boundaryVanishingGreen tendsto_greenDifference
  continuous_greenDifference harmonic_greenDifference charge_of_cutoff_sub
  cutoffCharge_eq pairing_boundaryDifference from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.RbPair

open private sphere_locallyConnected from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic

attribute [local instance] sphericalSpace
open HiEnergyContactsSpec

private theorem greenDifference_eq_zero_off {X Y : Set S} {z y : S}
    (hYX : Y ⊆ X) (hz : z ∈ Y) (hy : y ∉ X) :
    greenDifference X Y z y = 0 := by
  have hne : y ≠ z := by
    rintro rfl
    exact hy (hYX hz)
  rw [greenDifference_of_ne X Y hne,
    sphereGreen_eq_zero (fun h => hy (connectedComponentIn_subset X z h.1)),
    sphereGreen_eq_zero (fun h => hy (hYX (connectedComponentIn_subset Y z h.1))),
    sub_zero]

private theorem harmonicMeasure_ae_frontier {X : Set S} {z : S}
    (hX : HasBoundaryVanishingGreen X z) :
    ∀ᵐ p ∂harmonicMeasure X z, p ∈ frontier (connectedComponentIn X z) := by
  have h := (greenHarmonicMeasure_limit X z 0 hX le_rfl).1.2.1
  rw [greenSuperlevel_zero X z hX.1] at h
  exact ae_iff.mpr h

private theorem sphericalDisk_boundaryVanishing_regularPart (a : S) {r : ℝ}
    (hr : 0 < r) (hr' : r < Real.pi / 2) :
    HasBoundaryVanishingGreen (sphericalDisk a r) a ∧
      Tendsto (fun y => sphereGreen (sphericalDisk a r) a y +
        Real.log (sphericalDist a y)) (𝓝[≠] a) (𝓝 (Real.log (Real.tan r))) := by
  let B := sphericalDisk a r
  obtain ⟨hG, hformula⟩ := sphericalDiskGreen a r hr hr'
  have hdist (x : S) : sphericalDist a x = dist x a := by
    exact (sphericalSpace_dist a x).symm.trans (dist_comm a x)
  have hd : Continuous (sphericalDist a) := by
    convert (continuous_id.dist continuous_const : Continuous fun x : S => dist x a) using 1
    exact funext hdist
  have htan := Real.tan_pos_of_pos_of_lt_pi_div_two hr hr'
  have hB : IsOpen B := by rw [show B = Metric.ball a r from disk_eq_ball a r]; exact Metric.isOpen_ball
  have ha : a ∈ B := by rw [show B = Metric.ball a r from disk_eq_ball a r]; exact Metric.mem_ball_self hr
  refine ⟨⟨hG, ?_⟩, ?_⟩
  · intro y hy
    have hne : y ≠ a := hy
    have hne' : 0 < sphericalDist a y := by
      rw [hdist]
      exact dist_pos.mpr hne
    by_cases hfar : r < sphericalDist a y
    · apply ContinuousAt.continuousWithinAt
      apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      have he : sphereGreen B a =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hfar)] with q hq
        exact sphereGreen_eq_zero fun h => hq.not_ge (le_of_lt (connectedComponentIn_subset B a h.1))
      exact he
    · have hynear : sphericalDist a y < Real.pi / 2 := (le_of_not_gt hfar).trans_lt hr'
      let f : ℝ → ℝ := fun t => max (Real.log (Real.tan r / Real.tan t)) 0
      have htanY := Real.tan_pos_of_pos_of_lt_pi_div_two hne' hynear
      have hf : ContinuousAt f (sphericalDist a y) :=
        (((continuousAt_const.div (Real.continuousAt_tan.mpr (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [Real.pi_pos], hynear⟩).ne') htanY.ne').log
          (div_ne_zero htan.ne' htanY.ne')).max continuousAt_const)
      apply ContinuousAt.continuousWithinAt
      apply (hf.comp hd.continuousAt).congr_of_eventuallyEq
      have he : sphereGreen B a =ᶠ[𝓝 y] f ∘ sphericalDist a := by
        filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hne'),
          hd.continuousAt.eventually (gt_mem_nhds hynear)] with q hq hq'
        have hqne : q ≠ a := by
          intro e
          subst q
          simp [hdist] at hq
        have htq := Real.tan_pos_of_pos_of_lt_pi_div_two hq hq'
        by_cases hqb : q ∈ B
        · have hlt : sphericalDist a q < r := hqb
          have hle := Real.strictMonoOn_tan
            (show sphericalDist a q ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from
              ⟨by linarith [Real.pi_pos], hq'⟩)
            (show r ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from
              ⟨by linarith [Real.pi_pos], hr'⟩) hlt
          change sphereGreen B a q = max (Real.log (Real.tan r / Real.tan (sphericalDist a q))) 0
          rw [max_eq_left (Real.log_nonneg ((one_le_div htq).mpr hle.le))]
          exact hformula q ⟨hqb, hqne⟩
        · have hlt : r ≤ sphericalDist a q := le_of_not_gt hqb
          have hle := Real.strictMonoOn_tan.monotoneOn
            (show r ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from
              ⟨by linarith [Real.pi_pos], hr'⟩)
            (show sphericalDist a q ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from
              ⟨by linarith [Real.pi_pos], hq'⟩) hlt
          rw [Function.comp_apply, sphereGreen_eq_zero
            (fun h => hqb (connectedComponentIn_subset B a h.1))]
          exact (max_eq_right (Real.log_nonpos (by positivity) ((div_le_one htq).mpr hle))).symm
      exact he
  · have hdt : Tendsto (sphericalDist a) (𝓝[≠] a) (𝓝[≠] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · simpa only [hdist a, dist_self] using hd.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[≠] a ≤ 𝓝 a)
      · filter_upwards [self_mem_nhdsWithin (a := a) (s := {a}ᶜ)] with q hq
        exact (ne_of_gt (show 0 < sphericalDist a q by rw [hdist]; exact dist_pos.mpr hq))
    have hlim := (Real.tendsto_tan_div_nhdsNE_zero.comp hdt)
    have hl := (tendsto_const_nhds (x := Real.log (Real.tan r))).sub
      (hlim.log (show (1 : ℝ) ≠ 0 by norm_num))
    apply (show Tendsto (fun y => Real.log (Real.tan r) -
        Real.log (Real.tan (sphericalDist a y) / sphericalDist a y))
        (𝓝[≠] a) (𝓝 (Real.log (Real.tan r))) by simpa using hl).congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hB.mem_nhds ha), self_mem_nhdsWithin] with y hy hyne
    have hdy : 0 < sphericalDist a y := by rw [hdist]; exact dist_pos.mpr hyne
    have hty := Real.tan_pos_of_pos_of_lt_pi_div_two hdy
      ((show sphericalDist a y < r from hy).trans hr')
    have hfy : sphereGreen (sphericalDisk a r) a y =
        Real.log (Real.tan r / Real.tan (sphericalDist a y)) := hformula y ⟨hy, hyne⟩
    rw [hfy, Real.log_div htan.ne' hty.ne',
      Real.log_div hty.ne' hdy.ne']
    ring

private theorem difference_pair_boundaryVanishing {X Y : Set S} {z : S}
    (hX : HasBoundaryVanishingGreen X z) (hY : HasBoundaryVanishingGreen Y z)
    (hYX : Y ⊆ X) (hz : z ∈ Y)
    (hrX : Tendsto (fun y => sphereGreen X z y + Real.log (sphericalDist z y))
      (𝓝[≠] z) (𝓝 (greenRegularPart X z)))
    (hrY : Tendsto (fun y => sphereGreen Y z y + Real.log (sphericalDist z y))
      (𝓝[≠] z) (𝓝 (greenRegularPart Y z)))
    (hmono : ∀ y, sphereGreen Y z y ≤ sphereGreen X z y) :
    let u := greenDifference X Y z
    (∀ y, 0 ≤ u y) ∧ HasFiniteDirichletEnergy u ∧
      dirichletEnergy u = greenRegularPart X z - greenRegularPart Y z ∧
      ∀ v : S → ℝ, HasFiniteDirichletEnergy v →
        dirichletPairing u v =
          (∫ y, v y ∂harmonicMeasure Y z) - ∫ y, v y ∂harmonicMeasure X z := by
  let u := greenDifference X Y z
  have hlim := tendsto_greenDifference hrX hrY
  have hu := continuous_greenDifference hX hY hlim
  have hh := harmonic_greenDifference hX.1 hY.1 hYX hu
  have hn (y : S) (hy : y ≠ z) : 0 ≤ u y := by
    change 0 ≤ greenDifference X Y z y
    rw [greenDifference_of_ne X Y hy]
    exact sub_nonneg.mpr (hmono y)
  refine ⟨fun y => ?_, ?_⟩
  · by_cases hy : y = z
    · subst y
      apply ge_of_tendsto hlim
      filter_upwards [@self_mem_nhdsWithin S _ z ({z}ᶜ : Set S)] with q hq
      exact hn q hq
    · exact hn y hy
  · have hμX := (greenHarmonicMeasure_limit X z 0 hX le_rfl).1
    have hμY := (greenHarmonicMeasure_limit Y z 0 hY le_rfl).1
    have hc := charge_of_cutoff_sub hX hY le_rfl le_rfl hu (by
      intro y hy
      change greenDifference X Y z y = EnergySpec.greenAboveHeight X z 0 y -
        EnergySpec.greenAboveHeight Y z 0 y
      rw [greenDifference_of_ne X Y hy, greenAboveHeight_zero X z hX.1 hy,
        greenAboveHeight_zero Y z hY.1 hy])
    rw [cutoffCharge_eq (D := X) rfl, cutoffCharge_eq (D := Y) rfl] at hc
    have hcharge : HasSphereCharge u
        (RbPairSpec.signedHarmonicMeasure Y z - RbPairSpec.signedHarmonicMeasure X z) := by
      convert hc using 1
      abel
    let : IsProbabilityMeasure (harmonicMeasure X z) := hμX.1
    let : IsProbabilityMeasure (harmonicMeasure Y z) := hμY.1
    obtain ⟨he, ht⟩ := pairing_boundaryDifference hu hcharge
    refine ⟨he, ?_, ht⟩
    have hYavg : (∫ y, u y ∂harmonicMeasure Y z) = u z := by
      apply greenHarmonicMeasure_average Y z 0 hY le_rfl u hu.continuousOn
      rwa [greenSuperlevel_zero Y z hY.1]
    have hXzero : (∫ y, u y ∂harmonicMeasure X z) = 0 := by
      calc
        _ = ∫ _ : S, (0 : ℝ) ∂harmonicMeasure X z :=
          integral_congr_ae ((harmonicMeasure_ae_frontier hX).mono fun y hy => by
            let : LocallyConnectedSpace S := sphere_locallyConnected
            rw [hX.1.1.connectedComponentIn.frontier_eq] at hy
            have hyz : y ≠ z := by
              rintro rfl
              exact hy.2 (mem_connectedComponentIn (hYX hz))
            change greenDifference X Y z y = 0
            rw [greenDifference_of_ne X Y hyz, sphereGreen_eq_zero (fun h => hy.2 h.1),
              sphereGreen_eq_zero (fun h => hy.2 (connectedComponentIn_mono z hYX h.1)), sub_zero])
        _ = 0 := integral_zero _ _
    change dirichletPairing u u = _
    rw [ht u he, hYavg, hXzero, sub_zero]
    exact greenDifference_pole X Y z

open private exists_rotation_center dist_zero_finite from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private cover_has_preimage cover_maps from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.KernelSeries
open private spherical_disk_cover from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Potential

private theorem ball_radius_lt_half_pi {X : Set S} {a : S} {r : ℝ} {σ : ℝ}
    (hσ : 0 < σ)
    (ht : ∃ x ∈ Xᶜ, ∃ y ∈ Xᶜ, ∃ z ∈ Xᶜ,
      σ ≤ sphericalDist x y ∧ σ ≤ sphericalDist x z ∧ σ ≤ sphericalDist y z)
    (hsub : sphericalDisk a r ⊆ X) : r < Real.pi / 2 := by
  obtain ⟨c, u, _, hcenter⟩ := exists_rotation_center a
  have hfar (p : S) (hp : r ≤ sphericalDist a p) (hr : Real.pi / 2 ≤ r) :
      p = rotationAt c u a sphereInfty := by
    obtain ⟨v, rfl⟩ := (rotationAt_isometry c u a).1.surjective p
    have he : sphericalDist a (rotationAt c u a v) =
        sphericalDist (sphereFinite 0) v := by
      nth_rw 1 [← hcenter]
      exact (rotationAt_isometry c u a).2 _ _
    induction v using OnePoint.rec with
    | infty => rfl
    | coe w =>
      have hp' := hp.trans_eq he
      change r ≤ DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) (DiskSpec.sphereFinite w) at hp'
      rw [dist_zero_finite] at hp'
      exact ((hr.trans hp').not_gt (Real.arctan_lt_pi_div_two _)).elim
  by_contra! hr
  obtain ⟨x, hx, y, hy, z, hz, hxy, _, _⟩ := ht
  have hx' := hfar x (le_of_not_gt fun h => hx (hsub h)) hr
  have hy' := hfar y (le_of_not_gt fun h => hy (hsub h)) hr
  rw [← sphericalSpace_dist, hx', hy', dist_self] at hxy
  exact hσ.not_ge hxy

private theorem sphericalDisk_connected (a : S) {r : ℝ} (hr : 0 < r)
    (hr' : r < Real.pi / 2) : IsConnected (sphericalDisk a r) := by
  obtain ⟨p, hp, _, _, _⟩ := spherical_disk_cover a hr hr'
  have he : p '' unitDisk = sphericalDisk a r :=
    subset_antisymm (fun _ ⟨v, hv, h⟩ => h ▸ cover_maps hp hv)
      (fun y hy => cover_has_preimage hp hy)
  rw [← he]
  exact ((convex_ball (0 : ℂ) 1).isConnected ⟨0, Metric.mem_ball_self one_pos⟩).image p
    (fun z hz => (hp.1.2 z hz).1.continuousWithinAt)

private theorem innerBall_pair {X : Set S} {a : S} {r : ℝ}
    (hX : HasBoundaryVanishingGreen X a) (hH : CoverdefsSpec.IsHyperbolic X)
    (hr : 0 < r) (hr' : r < Real.pi / 2) (hsub : sphericalDisk a r ⊆ X)
    (hreg : Tendsto (fun y => sphereGreen X a y + Real.log (sphericalDist a y))
      (𝓝[≠] a) (𝓝 (greenRegularPart X a))) :
    let A := sphericalDisk a r
    let u := greenDifference X A a
    (∀ y, 0 ≤ u y) ∧ HasFiniteDirichletEnergy u ∧
      dirichletEnergy u = greenRegularPart X a - Real.log (Real.tan r) ∧
      (∀ v : S → ℝ, HasFiniteDirichletEnergy v →
        dirichletPairing u v =
          (∫ y, v y ∂harmonicMeasure A a) - ∫ y, v y ∂harmonicMeasure X a) ∧
      (∀ᵐ y ∂harmonicMeasure A a, y ∈ frontier A) := by
  let A := sphericalDisk a r
  have hA : IsOpen A := by rw [show A = Metric.ball a r from disk_eq_ball a r]; exact Metric.isOpen_ball
  have ha : a ∈ A := by rw [show A = Metric.ball a r from disk_eq_ball a r]; exact Metric.mem_ball_self hr
  obtain ⟨hG, hlim⟩ := sphericalDisk_boundaryVanishing_regularPart a hr hr'
  have hpart := greenRegularPart_eq_of_tendsto hG.1 hlim
  have hmono := (sphereGreenMonotoneOfAmbient hA hH hsub ha hX.1).2
  obtain ⟨hn, he, henergy, ht⟩ := difference_pair_boundaryVanishing hX hG hsub ha hreg
    (hpart.symm ▸ hlim) hmono
  refine ⟨hn, he, henergy.trans (congrArg _ hpart), ht, ?_⟩
  simpa only [(sphericalDisk_connected a hr hr').2.connectedComponentIn ha]
    using harmonicMeasure_ae_frontier hG


private theorem positive_pair_hits_inner_frontier {X Y A B : Set S} {z w : S}
    (hBY : B ⊆ Y) (hw : w ∈ B)
    (hv : ∀ y, 0 ≤ greenDifference Y B w y)
    (he : HasFiniteDirichletEnergy (greenDifference Y B w))
    (ht : ∀ v : S → ℝ, HasFiniteDirichletEnergy v →
      dirichletPairing (greenDifference X A z) v =
        (∫ y, v y ∂harmonicMeasure A z) - ∫ y, v y ∂harmonicMeasure X z)
    (hfront : ∀ᵐ y ∂harmonicMeasure A z, y ∈ frontier A)
    (hpos : 0 < dirichletPairing (greenDifference X A z) (greenDifference Y B w)) :
    (frontier A ∩ Y).Nonempty := by
  by_contra hcontact
  rw [ht _ he] at hpos
  have hz : (∫ y, greenDifference Y B w y ∂harmonicMeasure A z) = 0 := by
    calc
      _ = ∫ _ : S, (0 : ℝ) ∂harmonicMeasure A z :=
        integral_congr_ae (hfront.mono fun y hy =>
          greenDifference_eq_zero_off hBY hw fun hyY => hcontact ⟨y, hy, hyY⟩)
      _ = 0 := integral_zero _ _
  rw [hz] at hpos
  exact (not_lt_of_ge (sub_nonpos.mpr (integral_nonneg hv))) hpos

theorem markedInnerBall_energy_contacts : markedInnerBall_energy_contacts_type := by
  intro 𝒰 hthick b α hb hα
  obtain ⟨K, hK, hparts⟩ := uniformlyThick_greenRegularPart hthick
  obtain ⟨σ, hσ, htrip⟩ := hthick.1
  let C := max 0 (max (K - Real.log (α * b)) (K - Real.log α))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro d b₀ hmarked hdomains hrat hballs
  have hYsub (i : ℤ) : d.Y i ⊆ d.D i := fun _ h =>
    (connectedComponentIn_subset _ _ h).1
  have hzi (i : ℤ) (hi : i ∈ d.indices) : d.z i ∈ d.Y i :=
    mem_connectedComponentIn (hmarked.2 i hi).2.2.2
  have hAi (i : ℤ) (hi : i ∈ d.indices) : d.A α i ⊆ d.Y i :=
    subset_closure.trans (hballs.2 i hi).2
  have hradius {U : Set S} (hU : U ∈ 𝒰) {z : S} (hz : z ∈ U) :
      0 < CoverdefsSpec.coveringRadius U z := by
    obtain ⟨l, k, hl, hk, hcmp⟩ := hthick.2
    obtain ⟨p, hp, _⟩ := htrip U hU
    have hδ : 0 < CoverdefsSpec.boundaryDistance U z := boundary_pos (hcmp U hU).1 ⟨p, hp⟩ hz
    exact pos_of_mul_pos_right (hδ.trans_le ((hcmp U hU).2 z hz).2) hk.le
  have hYpos (i : ℤ) (hi : i ∈ d.indices) :
      0 < CoverdefsSpec.coveringRadius (d.Y i) (d.z i) :=
    hradius (hdomains.2.2 i hi).2 (hzi i hi)
  have hApos (i : ℤ) (hi : i ∈ d.indices) : d.z i ∈ d.A α i := by
    change d.z i ∈ DiskSpec.sphericalDisk (d.z i) _
    rw [disk_eq_ball]
    exact Metric.mem_ball_self (mul_pos hα (hYpos i hi))
  have hpair (i : ℤ) (hi : i ∈ d.indices) (X : Set S) (hX : X ∈ 𝒰)
      (hAX : d.A α i ⊆ X) :
      let u := greenDifference X (d.A α i) (d.z i)
      (∀ y, 0 ≤ u y) ∧ HasFiniteDirichletEnergy u ∧
      dirichletEnergy u = greenRegularPart X (d.z i) -
        Real.log (Real.tan (α * CoverdefsSpec.coveringRadius (d.Y i) (d.z i))) ∧
      (∀ v : S → ℝ, HasFiniteDirichletEnergy v →
        dirichletPairing u v =
          (∫ y, v y ∂harmonicMeasure (d.A α i) (d.z i)) -
            ∫ y, v y ∂harmonicMeasure X (d.z i)) ∧
      (∀ᵐ y ∂harmonicMeasure (d.A α i) (d.z i), y ∈ frontier (d.A α i)) := by
    have hz := hAX (hApos i hi)
    have hG := thick_boundaryVanishingGreen hthick hX hz
    have hH := hyperbolic_of_triple hG.1.1 hσ (htrip X hX)
    exact innerBall_pair hG hH (mul_pos hα (hYpos i hi))
      (ball_radius_lt_half_pi hσ (htrip X hX) hAX) hAX
      (hparts X hX _ hz).2.2.1
  have hD (i : ℤ) (hi : i ∈ d.indices) :=
    hpair i hi (d.D i) (hdomains.2.2 i hi).1 ((hAi i hi).trans (hYsub i))
  have hY (i : ℤ) (hi : i ∈ d.indices) :=
    hpair i hi (d.Y i) (hdomains.2.2 i hi).2 (hAi i hi)
  refine ⟨?_, ?_⟩
  · intro i hi
    obtain ⟨_, heD, hED, _, _⟩ := hD i hi
    obtain ⟨_, heY, hEY, _, _⟩ := hY i hi
    have hzD := hYsub i (hzi i hi)
    have hDpos := hradius (hdomains.2.2 i hi).1 hzD
    let r := CoverdefsSpec.coveringRadius (d.Y i) (d.z i)
    have hr : 0 < α * r := mul_pos hα (hYpos i hi)
    have hr' : α * r < Real.pi / 2 :=
      ball_radius_lt_half_pi hσ (htrip (d.Y i) (hdomains.2.2 i hi).2) (hAi i hi)
    have htan := Real.le_tan hr.le hr'
    have hlog := Real.log_le_log hr htan
    refine ⟨heD, heY, ?_, ?_⟩
    · change dirichletEnergy (greenDifference (d.D i) (d.A α i) (d.z i)) ≤ C
      rw [hED]
      have hp := (abs_le.mp (hparts (d.D i) (hdomains.2.2 i hi).1 _ hzD).2.2.2).2
      have hbr : 0 < (α * b) * d.r i := mul_pos (mul_pos hα hb) hDpos
      have hl : (α * b) * d.r i ≤ Real.tan (α * r) := by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left (hrat.2.2 i hi).1 hα.le).trans htan
      have hh := Real.log_le_log hbr hl
      rw [Real.log_mul (mul_pos hα hb).ne' (show d.r i ≠ 0 from hDpos.ne')] at hh
      have hC : K - Real.log (α * b) ≤ C :=
        (le_max_left _ _).trans (le_max_right _ _)
      change _ - Real.log (Real.tan (α * r)) ≤ C
      change _ - Real.log (d.r i) ≤ K at hp
      linarith
    · change dirichletEnergy (greenDifference (d.Y i) (d.A α i) (d.z i)) ≤ C
      rw [hEY]
      have hp := (abs_le.mp (hparts (d.Y i) (hdomains.2.2 i hi).2 _ (hzi i hi)).2.2.2).2
      have hC : K - Real.log α ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      change _ - Real.log r ≤ K at hp
      change _ - Real.log (Real.tan (α * r)) ≤ C
      rw [Real.log_mul hα.ne' (hYpos i hi).ne'] at hlog
      linarith
  · intro i hi j hj hpos
    rcases hpos with hpos | hpos
    · obtain ⟨hni, hei, _, hti, hfi⟩ := hD i hi
      obtain ⟨hnj, hej, _, htj, hfj⟩ := hD j hj
      have hij := positive_pair_hits_inner_frontier ((hAi j hj).trans (hYsub j))
        (hApos j hj) hnj hej hti hfi hpos
      rw [dirichletPairing_comm (d.hD α i) (d.hD α j)] at hpos
      exact ⟨hij, positive_pair_hits_inner_frontier ((hAi i hi).trans (hYsub i))
        (hApos i hi) hni hei htj hfj hpos⟩
    · obtain ⟨hni, hei, _, hti, hfi⟩ := hY i hi
      obtain ⟨hnj, hej, _, htj, hfj⟩ := hY j hj
      have hij := positive_pair_hits_inner_frontier (hAi j hj) (hApos j hj) hnj hej hti hfi hpos
      rw [dirichletPairing_comm (d.hY α i) (d.hY α j)] at hpos
      have hji := positive_pair_hits_inner_frontier (hAi i hi) (hApos i hi) hni hei htj hfj hpos
      exact ⟨hij.mono (inter_subset_inter_right _ (hYsub j)),
        hji.mono (inter_subset_inter_right _ (hYsub i))⟩

open scoped ContDiff
open Metric
open DiskSpec (planeArea)
local instance : planeArea.IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℂ).IsAddHaarMeasure)
open private coordinate_inv_continuous coordinate_homeomorph partial_smooth iterPartial_support from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify
open private exists_smooth_submean_approximation from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.ChargeRegular
open private planeLaplacian planeLaplacian_eq plane_ibp
  laplacian_smooth laplacian_compact chartRegion_univ charge_infty_singleton
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnergyTest

/-- Pasting a nonnegative harmonic function to zero across its boundary
gives the circle submean property. -/
private theorem circleSubmean_of_harmonic_on_open_piece {W E : Set ℂ} {g : ℂ → ℝ}
    (hW : IsOpen W) (hg : Continuous g) (hn : ∀ z, 0 ≤ g z)
    (hh : D12Complex.HarmonicOn E g) (hz : ∀ z ∈ W, z ∉ E → g z = 0) :
    D12Complex.CircleSubmeanOn W g := by
  apply SubharmonicDefinition.subharmonicOn_circleSubmeanOn
  apply SubharmonicDefinition.harmonicComparisonOn_subharmonicOn
  refine ⟨hW, hg.continuousOn, ?_⟩
  intro a R hR hsub f hf hfh hbd z hzB
  have hcl : closure (ball a R) = closedBall a R := closure_ball _ hR.ne'
  have hb : frontier (ball a R) = sphere a R := frontier_ball _ hR.ne'
  have hf0 : ∀ w ∈ closedBall a R, 0 ≤ f w := by
    rw [← hcl]
    exact RegularDirichlet.solution_comparison isBounded_ball
      (⟨((HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ isOpen_ball).mpr
        (InnerProductSpace.harmonicOnNhd_const 0)), continuousOn_const, fun _ _ => rfl⟩ :
        IsDirichletSolution (ball a R) 0 0)
      ⟨hfh, hcl ▸ hf, fun _ _ => rfl⟩
      (fun w hw => (hn w).trans (hbd w (hb ▸ hw)))
  by_cases hzi : z ∈ ball a R ∩ E
  · let B := ball a R ∩ E
    have hBo : IsOpen B := isOpen_ball.inter hh.1
    have hclB : closure B ⊆ closedBall a R :=
      (closure_mono inter_subset_left).trans hcl.le
    have hgB : D12Complex.HarmonicOn B g := HarmonicRemovable.harmonicOn_mono hh hBo inter_subset_right
    have hfB : D12Complex.HarmonicOn B f := HarmonicRemovable.harmonicOn_mono hfh hBo inter_subset_left
    apply RegularDirichlet.solution_comparison
      (φ := g) (ψ := f) (isBounded_ball.subset inter_subset_left)
      ⟨hgB, hg.continuousOn, fun _ _ => rfl⟩
      ⟨hfB, hf.mono hclB, fun _ _ => rfl⟩ _ z (subset_closure hzi)
    intro w hw
    have hwB := hclB (frontier_subset_closure hw)
    by_cases hwb : w ∈ ball a R
    · have hwE : w ∉ E := fun he => ((hBo.frontier_eq ▸ hw).2 ⟨hwb, he⟩)
      rw [hz w (hsub hwB) hwE]
      exact hf0 w hwB
    · exact hbd w (le_antisymm hwB (le_of_not_gt hwb))
  · by_cases hzi' : z ∈ ball a R
    · rw [hz z (hsub hzB) (fun h => hzi ⟨hzi', h⟩)]
      exact hf0 z hzB
    · exact hbd z (le_antisymm hzB (le_of_not_gt hzi'))

private theorem laplacian_swap {f φ : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ z, f z * coordinateLaplacian φ z ∂planeArea) =
      ∫ z, coordinateLaplacian f z * φ z ∂planeArea := by
  rw [← planeLaplacian_eq hf, ← planeLaplacian_eq hφ]
  have hp (e : ℂ) : HasCompactSupport (QcSpec.planePartial e φ) :=
    hk.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ e)
  have hswap (e : ℂ) :
      (∫ z, f z * QcSpec.planePartial e (QcSpec.planePartial e φ) z ∂planeArea) =
      ∫ z, QcSpec.planePartial e (QcSpec.planePartial e f) z * φ z ∂planeArea := by
    rw [plane_ibp hf (partial_smooth hφ e) (hp e), plane_ibp (partial_smooth hf e) hφ hk, neg_neg]
  unfold planeLaplacian
  simp only [MollifySpec.iterPartial, Pi.add_apply, mul_add, add_mul]
  have hint₁ (e : ℂ) : Integrable
      (fun z => f z * QcSpec.planePartial e (QcSpec.planePartial e φ) z) planeArea := by
    have hs : HasCompactSupport (QcSpec.planePartial e (QcSpec.planePartial e φ)) :=
      hk.of_isClosed_subset (isClosed_tsupport _) (iterPartial_support φ [e, e])
    exact (hf.continuous.mul (partial_smooth (partial_smooth hφ e) e).continuous).integrable_of_hasCompactSupport hs.mul_left
  have hint₂ (e : ℂ) : Integrable
      (fun z => QcSpec.planePartial e (QcSpec.planePartial e f) z * φ z) planeArea :=
    ((partial_smooth (partial_smooth hf e) e).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hk.mul_left
  rw [integral_add (hint₁ 1) (hint₁ Complex.I), integral_add (hint₂ 1) (hint₂ Complex.I),
    hswap 1, hswap Complex.I]

private theorem integral_mul_laplacian_nonneg {W : Set ℂ} {g φ : ℂ → ℝ}
    (hg : D12Complex.CircleSubmeanOn W g)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ W) (hn : ∀ q, 0 ≤ φ q) :
    0 ≤ ∫ q, g q * coordinateLaplacian φ q ∂planeArea := by
  let K := tsupport φ
  have hΔc : Continuous (coordinateLaplacian φ) :=
    (planeLaplacian_eq hφ) ▸ (laplacian_smooth hφ).continuous
  have hΔsupp : tsupport (coordinateLaplacian φ) ⊆ K := by
    rw [← planeLaplacian_eq hφ]
    unfold planeLaplacian
    exact (tsupport_add _ _).trans (union_subset
      (iterPartial_support φ [1, 1]) (iterPartial_support φ [Complex.I, Complex.I]))
  have hΔk : HasCompactSupport (coordinateLaplacian φ) :=
    hk.of_isClosed_subset (isClosed_tsupport _) hΔsupp
  let L := ∫ q, |coordinateLaplacian φ q| ∂planeArea
  have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (L + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨H, hH, _, hΔH, happ⟩ :=
    exists_smooth_submean_approximation hg hk hsub hδ
  have hnonneg : 0 ≤ ∫ q, H q * coordinateLaplacian φ q ∂planeArea := by
    rw [laplacian_swap hH hφ hk]
    apply integral_nonneg
    intro q
    by_cases hq : q ∈ K
    · exact mul_nonneg (hΔH q hq) (hn q)
    · simp [image_eq_zero_of_notMem_tsupport hq]
  have hdiff : (∫ q, H q * coordinateLaplacian φ q ∂planeArea) -
      (∫ q, g q * coordinateLaplacian φ q ∂planeArea) ≤ δ * L := by
    have hHi : Integrable (fun q => H q * coordinateLaplacian φ q) planeArea := (hH.continuous.mul hΔc).integrable_of_hasCompactSupport
      (μ := planeArea) hΔk.mul_left
    have hgi : Integrable (fun q => g q * coordinateLaplacian φ q) planeArea := by
      have hgc := hg.2.1
      have hcont : Continuous (fun q => g q * coordinateLaplacian φ q) := by
        rw [continuous_iff_continuousAt]
        intro q
        by_cases hq : q ∈ K
        · exact (hgc.continuousAt (hg.1.mem_nhds (hsub hq))).mul hΔc.continuousAt
        · apply continuousAt_const.congr_of_eventuallyEq
          filter_upwards [isClosed_tsupport φ |>.isOpen_compl.mem_nhds hq] with w hw
          rw [image_eq_zero_of_notMem_tsupport (fun h => hw (hΔsupp h)), mul_zero]
      exact hcont.integrable_of_hasCompactSupport hΔk.mul_left
    rw [← integral_sub hHi hgi, ← integral_const_mul]
    apply integral_mono (hHi.sub hgi)
      ((hΔc.abs.integrable_of_hasCompactSupport (hΔk.comp_left abs_zero)).const_mul δ)
    intro q
    by_cases hq : q ∈ K
    · change H q * coordinateLaplacian φ q - g q * coordinateLaplacian φ q ≤ _
      rw [← sub_mul]
      calc
        _ ≤ |(H q - g q) * coordinateLaplacian φ q| := le_abs_self _
        _ ≤ _ := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (happ q hq) (abs_nonneg _)
    · have hzero := image_eq_zero_of_notMem_tsupport (fun h => hq (hΔsupp h))
      simp [hzero]
  have hδL : δ * L ≤ ε := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < L + 1)]
    nlinarith
  linarith

private theorem charge_chart_test_nonpos {u : S → ℝ} {ν : SignedMeasure S} {V : Set S}
    (hν : HasSphereCharge u ν) (c : SphereCoordinate)
    (hu : D12Complex.CircleSubmeanOn (sphereChartRegion c V)
      (u ∘ (sphereCoordinate c).symm))
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ sphereChartRegion c V) (hn : ∀ z, 0 ≤ φ z) :
    (∫ᵛ p, sphereChartTest c φ p ∂<•ν) ≤ 0 := by
  have h := (hν.2 c).2 φ hφ hk (by rw [chartRegion_univ]; exact subset_univ _)
  rw [chartRegion_univ, Measure.restrict_univ] at h
  rw [← h]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (integral_mul_laplacian_nonneg hu hφ hk hs hn)) (by positivity)

open private smooth_global smooth_eq_convolution kernel_support kernel_compact eventually_small
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify
open private smooth_uniform chart_measurable
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnergyTest

private theorem approximate_nonnegative_plane_test {W : Set ℂ} {φ : ℂ → ℝ}
    (hW : IsOpen W) (hφ : Continuous φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ W) (hn : ∀ q, 0 ≤ φ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ W ∧ (∀ q, 0 ≤ ψ q) ∧ ∀ q, ‖ψ q - φ q‖ ≤ ε := by
  obtain ⟨δ, hδ, hpad⟩ := hk.exists_cthickening_subset_open hW hs
  let rn : ℕ → MollifySpec.radius := fun n => ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hrt : Tendsto rn atTop MollifySpec.SmallRadii :=
    tendsto_comap_iff.mpr tendsto_one_div_add_atTop_nhds_zero_nat
  have hu := Metric.tendstoUniformly_iff.mp (smooth_uniform (hk.uniformContinuous_of_continuous hφ))
    ε hε
  obtain ⟨n, hnδ, happrox⟩ := (hrt.eventually ((eventually_small hδ).and hu)).exists
  let r := rn n
  let ψ := MollifySpec.smooth r φ
  refine ⟨ψ, smooth_global hφ.locallyIntegrable r, ?_, ?_, ?_, ?_⟩
  · change HasCompactSupport (MollifySpec.smooth r φ)
    rw [smooth_eq_convolution]
    exact (kernel_compact r).convolution _ hk
  · apply Subset.trans _ hpad
    apply closure_minimal _ isClosed_cthickening
    intro z hz
    by_contra hout
    apply hz
    change (∫ q, MollifySpec.kernel r (z - q) • φ q ∂planeArea) = 0
    apply integral_eq_zero_of_ae
    filter_upwards with q
    by_cases hq : q ∈ tsupport φ
    · have hd : ¬ dist (z - q) 0 < r.1 := by
        intro hh
        exact hout (mem_cthickening_of_dist_le z q δ _ hq
          ((show dist z q < r.1 by simpa [dist_eq_norm] using hh).trans hnδ).le)
      have hzero : MollifySpec.kernel r (z - q) = 0 :=
        Function.notMem_support.mp (fun h => hd (kernel_support r h))
      simp [hzero]
    · simp [image_eq_zero_of_notMem_tsupport hq]
  · intro q
    change 0 ≤ ∫ p, MollifySpec.kernel r (q - p) • φ p ∂planeArea
    apply integral_nonneg
    intro p
    exact mul_nonneg ((Mollify.kernel_properties r).2.1 _) (hn p)
  · intro q
    exact le_of_lt (by simpa [ψ, r, Real.dist_eq, abs_sub_comm] using happrox q)

set_option maxHeartbeats 500000 in
private theorem charge_nonpos_of_submean {u v : S → ℝ} {ν : SignedMeasure S}
    {V : Set S} (hu : Continuous u) (hν : HasSphereCharge u ν)
    (hsub : D12Complex.CircleSubmeanOn (sphereChartRegion .finite V)
      (u ∘ (sphereCoordinate .finite).symm))
    (hv : Continuous v) (hv0 : ∀ p, 0 ≤ v p) (hvanish : ∀ p ∉ V, v p = 0) :
    (∫ᵛ p, v p ∂<•ν) ≤ 0 := by
  classical
  let c : SphereCoordinate := .finite
  let f := v ∘ (sphereCoordinate c).symm
  let W := sphereChartRegion c V
  have hf := hv.comp (coordinate_inv_continuous c)
  have hf0 (w : ℂ) : 0 ≤ f w := hv0 _
  have hfc (w : ℂ) (hw : 0 < f w) : w ∈ W := by
    refine ⟨(by change w ∈ (univ : Set ℂ); exact mem_univ _), ?_⟩
    by_contra hn
    exact hw.ne' (hvanish _ hn)
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε n : 0 < ε n := by dsimp [ε]; positivity
  let χ (n : ℕ) (w : ℂ) : ℝ := max 0 (min 1 ((n : ℝ) + 1 - ‖w‖))
  have hχ (n : ℕ) : Continuous (χ n) :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hχ0 n w : 0 ≤ χ n w := le_max_left _ _
  have hχ1 n w : χ n w ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  let φ (n : ℕ) (w : ℂ) := χ n w * max (f w - ε n) 0
  have hφ n : Continuous (φ n) := (hχ n).mul ((hf.sub continuous_const).max continuous_const)
  have hφ0 n w : 0 ≤ φ n w := mul_nonneg (hχ0 n w) (le_max_right _ _)
  have hφle n w : φ n w ≤ f w :=
    (mul_le_mul_of_nonneg_left (max_le (sub_le_self _ (hε n).le) (hf0 w)) (hχ0 n w)).trans
      ((mul_le_mul_of_nonneg_right (hχ1 n w) (hf0 w)).trans_eq (one_mul _))
  have hk n : HasCompactSupport (φ n) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ((n : ℝ) + 1))
    intro w hw
    by_contra hw'
    have hh : (n : ℝ) + 1 ≤ ‖w‖ := by
      rw [mem_closedBall, dist_zero_right] at hw'
      exact (lt_of_not_ge hw').le
    exact hw (by simp [φ, χ, max_eq_left
      (show min 1 ((n : ℝ) + 1 - ‖w‖) ≤ 0 from
        (min_le_right _ _).trans (sub_nonpos.mpr hh))])
  have hs n : tsupport (φ n) ⊆ W := by
    apply Subset.trans (closure_minimal (t := {w | ε n ≤ f w}) ?_
      (isClosed_le continuous_const hf)) _
    · intro w hw
      by_contra h
      change ¬ ε n ≤ f w at h
      exact hw (by simp [φ, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))])
    · exact fun w hw => hfc w ((hε n).trans_le hw)
  choose ψ hψ hψk hψs hψ0 hclose using fun n =>
    approximate_nonnegative_plane_test hsub.1 (hφ n) (hk n) (hs n) (hφ0 n) (hε n)
  let F (n : ℕ) := sphereChartTest c (ψ n)
  have hF n : Measurable (F n) :=
    ((hψ n).continuous.measurable.comp (chart_measurable c)).indicator
      (coordinate_homeomorph c).1.measurableSet
  have hsign n : (∫ᵛ p, F n p ∂<•ν) ≤ 0 :=
    charge_chart_test_nonpos hν c hsub (hψ n) (hψk n) (hψs n) (hψ0 n)
  have htε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hψlim w : Tendsto (fun n => ψ n w) atTop (𝓝 (f w)) := by
    have hχlim : ∀ᶠ n in atTop, χ n w = 1 := by
      obtain ⟨N, hN⟩ := exists_nat_ge ‖w‖
      filter_upwards [eventually_ge_atTop N] with n hn
      have hle : ‖w‖ ≤ n := hN.trans (Nat.cast_le.mpr hn)
      simp [χ, min_eq_left (show 1 ≤ (n : ℝ) + 1 - ‖w‖ by linarith)]
    have hφlim : Tendsto (fun n => φ n w) atTop (𝓝 (f w)) := by
      have h := ((tendsto_const_nhds.sub htε).max tendsto_const_nhds :
        Tendsto (fun n => max (f w - ε n) 0) atTop (𝓝 (max (f w - 0) 0)))
      rw [sub_zero, max_eq_left (hf0 w)] at h
      exact h.congr' (hχlim.mono fun n hn => by simp [φ, hn])
    have he : Tendsto (fun n => ψ n w - φ n w) atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun n => hclose n w) htε
    simpa using he.add hφlim
  have hfinite : ∀ᵐ p ∂ν.variation, p ∈ (sphereCoordinate c).source := by
    have hsrc : (sphereCoordinate c).source = {D12Complex.sphereInfty}ᶜ := by
      rfl
    rw [hsrc, ae_iff]
    change ν.variation ({D12Complex.sphereInfty}ᶜᶜ) = 0
    rw [compl_compl, VectorMeasure.variation_apply_singleton,
      charge_infty_singleton hu hν, enorm_zero]
  have hlim : ∀ᵐ p ∂ν.variation, Tendsto (fun n => F n p) atTop (𝓝 (v p)) := by
    filter_upwards [hfinite] with p hp
    simpa only [F, sphereChartTest, EnergySpec.sphereChartTest, indicator_of_mem hp,
      Function.comp_apply, f, (sphereCoordinate c).left_inv hp] using
      hψlim (sphereCoordinate c p)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hεle (n : ℕ) : ε n ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  have hb n p : ‖F n p‖ ≤ B + 1 := by
    by_cases hp : p ∈ (sphereCoordinate c).source
    · change ‖(sphereCoordinate c).source.indicator (ψ n ∘ sphereCoordinate c) p‖ ≤ _
      rw [indicator_of_mem hp, Function.comp_apply, Real.norm_of_nonneg (hψ0 n _)]
      have h := (abs_le.mp (show |ψ n (sphereCoordinate c p) - φ n (sphereCoordinate c p)| ≤ ε n
        from hclose n _)).2
      have hh := hφle n (sphereCoordinate c p)
      have hbp := hB p (mem_univ p)
      change φ n (sphereCoordinate c p) ≤ v ((sphereCoordinate c).symm (sphereCoordinate c p)) at hh
      rw [(sphereCoordinate c).left_inv hp] at hh
      rw [Real.norm_of_nonneg (hv0 p)] at hbp
      linarith [hεle n]
    · change ‖(sphereCoordinate c).source.indicator (ψ n ∘ sphereCoordinate c) p‖ ≤ _
      rw [indicator_of_notMem hp, norm_zero]
      linarith [(norm_nonneg (v p)).trans (hB p (mem_univ p))]
  let : IsFiniteMeasure ν.variation := ν.totalVariation_eq_variation ▸ inferInstanceAs
    (IsFiniteMeasure ν.totalVariation)
  have hconv := VectorMeasure.tendsto_integral_of_dominated_convergence
    (μ := ν) (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip) (fun _ => B + 1)
    (fun n => (hF n).aestronglyMeasurable) (integrable_const _) (fun n => .of_forall (hb n)) hlim
  exact le_of_tendsto hconv (.of_forall hsign)

open private open_component_compl from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic

theorem markedGreenDifference_pair_nonpos : markedGreenDifference_pair_nonpos_type := by
  intro d 𝒰 hmarked hdomains i hi j hj hji
  let : LocallyConnectedSpace S := sphere_locallyConnected
  have hmark (k : ℤ) (hk : k ∈ d.indices) : d.z k ∈ d.Y k :=
    mem_connectedComponentIn (hmarked.2 k hk).2.2.2
  have hYsub (k : ℤ) : d.Y k ⊆ d.D k := fun _ h =>
    (connectedComponentIn_subset _ _ h).1
  have hpair (k : ℤ) (hk : k ∈ d.indices) :=
    greenDifference_pair hdomains.1 (hdomains.2.2 k hk).1 (hdomains.2.2 k hk).2
      (hYsub k) (hmark k hk)
  obtain ⟨hpi, hpi0, hharm, _, hcharge, _⟩ := hpair i hi
  obtain ⟨hpj, hpj0, _, hpjE, _⟩ := hpair j hj
  have hvanish (p : S) (hp : p ∉ d.V i) : d.p j p = 0 :=
    greenDifference_eq_zero_off (hYsub j) (hmark j hj) (fun h => hp (hji h))
  have hiD := (hmarked.2 i hi).1
  have hiV := (hmarked.2 i hi).2.2.1
  let E := d.D i ∩ d.V i
  have hE : IsOpen E := hiD.1.inter hiV
  have hY : IsOpen (d.Y i) := hE.connectedComponentIn
  have hYY : connectedComponentIn (d.Y i) (d.z i) = d.Y i :=
    (isPreconnected_connectedComponentIn : IsPreconnected (d.Y i)).connectedComponentIn (hmark i hi)
  rw [hYY] at hharm
  have hDker := (thick_boundaryVanishingGreen hdomains.1 (hdomains.2.2 i hi).1
    (hYsub i (hmark i hi))).1
  have hDh := (sphereGreen_isLeast hDker).1.2.2.1
  rw [hiD.2.1.isPreconnected.connectedComponentIn (hYsub i (hmark i hi))] at hDh
  let c : SphereCoordinate := .finite
  let g := d.p i ∘ (sphereCoordinate c).symm
  let W := sphereChartRegion c (d.V i)
  let B := sphereChartRegion c E
  have hBo := Harmonic.chartRegionOpen E hE c
  have hBh : D12Complex.HarmonicOn B g := by
    apply (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hBo).mpr
    intro w hw
    let p := (sphereCoordinate c).symm w
    by_cases hp : p ∈ d.Y i
    · exact (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _
        (Harmonic.chartRegionOpen _ hY c)).mp (hharm.2 c) w ⟨hw.1, hp⟩
    · have hO : IsOpen (E \ d.Y i) := open_component_compl hE
      have hwO : w ∈ sphereChartRegion c (E \ d.Y i) := ⟨hw.1, hw.2, hp⟩
      have hloc := (Harmonic.chartRegionOpen _ hO c).mem_nhds hwO
      have hne (q : S) (hq : q ∉ d.Y i) : q ≠ d.z i :=
        fun h => hq (h ▸ hmark i hi)
      apply (InnerProductSpace.harmonicAt_congr_nhds
        (f₁ := sphereGreen (d.D i) (d.z i) ∘ (sphereCoordinate c).symm)
        (f₂ := g) ?_).mp
      · exact (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _
          (Harmonic.chartRegionOpen _ hDh.1 c)).mp (hDh.2 c) w
          ⟨hw.1, hw.2.1, hne _ hp⟩
      · filter_upwards [hloc] with q hq
        change sphereGreen (d.D i) (d.z i) ((sphereCoordinate c).symm q) =
          greenDifference (d.D i) (d.Y i) (d.z i) ((sphereCoordinate c).symm q)
        rw [greenDifference_of_ne _ _ (hne _ hq.2.2),
          sphereGreen_eq_zero (fun h => hq.2.2 (connectedComponentIn_subset _ _ h.1)), sub_zero]
  have hsub : D12Complex.CircleSubmeanOn W g :=
    circleSubmean_of_harmonic_on_open_piece (Harmonic.chartRegionOpen _ hiV c)
      (hpi.comp (coordinate_inv_continuous c))
      (fun _ => hpi0 _) hBh (fun w hw hnot =>
        greenDifference_eq_zero_off (hYsub i) (hmark i hi)
          (fun hd => hnot ⟨hw.1, hd, hw.2⟩))
  calc
    dirichletPairing (d.p i) (d.p j) =
        ∫ᵛ p, d.p j p ∂<•(RbPairSpec.signedHarmonicMeasure (d.Y i) (d.z i) -
          RbPairSpec.signedHarmonicMeasure (d.D i) (d.z i)) :=
      dirichletPairing_charge hpi hcharge hpjE
    _ ≤ 0 := charge_nonpos_of_submean hpi hcharge hsub hpj hpj0 hvanish

end YeChenII
