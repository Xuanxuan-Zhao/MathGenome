import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnergyDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Green
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch14.SubharmonicOperations
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Measure.Regular

open Set MeasureTheory
open scoped ENNReal ContDiff
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII

abbrev sphereChartTest : YeChenII.EnergySpec.sphereChartTest_type :=
  YeChenII.EnergySpec.sphereChartTest

abbrev HasSphereChargeOn : YeChenII.EnergySpec.HasSphereChargeOn_type :=
  YeChenII.EnergySpec.HasSphereChargeOn

abbrev HasSphereCharge : YeChenII.EnergySpec.HasSphereCharge_type :=
  YeChenII.EnergySpec.HasSphereCharge

abbrev SphereWeakGradient : YeChenII.EnergySpec.SphereWeakGradient_type :=
  YeChenII.EnergySpec.SphereWeakGradient

abbrev HasFiniteDirichletEnergy : YeChenII.EnergySpec.HasFiniteDirichletEnergy_type :=
  YeChenII.EnergySpec.HasFiniteDirichletEnergy

abbrev dirichletPairingFrom : YeChenII.EnergySpec.dirichletPairingFrom_type :=
  YeChenII.EnergySpec.dirichletPairingFrom

abbrev dirichletPairing : YeChenII.EnergySpec.dirichletPairing_type :=
  YeChenII.EnergySpec.dirichletPairing

abbrev HasBoundaryVanishingGreen : YeChenII.EnergySpec.HasBoundaryVanishingGreen_type :=
  YeChenII.EnergySpec.HasBoundaryVanishingGreen

abbrev greenSuperlevel : YeChenII.EnergySpec.greenSuperlevel_type :=
  YeChenII.EnergySpec.greenSuperlevel

abbrev greenAboveHeight : YeChenII.EnergySpec.greenAboveHeight_type :=
  YeChenII.EnergySpec.greenAboveHeight

abbrev IsGreenHarmonicMeasure : YeChenII.EnergySpec.IsGreenHarmonicMeasure_type :=
  YeChenII.EnergySpec.IsGreenHarmonicMeasure

abbrev greenHarmonicMeasure : YeChenII.EnergySpec.greenHarmonicMeasure_type :=
  YeChenII.EnergySpec.greenHarmonicMeasure

abbrev harmonicMeasure : YeChenII.EnergySpec.harmonicMeasure_type :=
  YeChenII.EnergySpec.harmonicMeasure

theorem greenSuperlevel_zero : EnergySpec.greenSuperlevel_zero_type := by
  intro U x h
  ext y
  by_cases hy : y = x
  · subst y
    have hx : x ∈ connectedComponentIn U x := mem_connectedComponentIn h.2.1
    simpa [EnergySpec.greenSuperlevel, sphereGreenExtended_pole h] using hx
  · change ENNReal.ofReal 0 < sphereGreenExtended U x y ↔ y ∈ connectedComponentIn U x
    rw [sphereGreenExtended_of_ne hy, ENNReal.ofReal_zero, ENNReal.ofReal_pos]
    constructor
    · intro hp
      by_contra hm
      have hz := sphereGreen_eq_zero (U := U) (x := x) (y := y) (fun hz => hm hz.1)
      linarith
    · intro hm
      exact (sphereGreen_isLeast h).1.2.2.2.2 y ⟨hm, hy⟩

theorem greenAboveHeight_zero : EnergySpec.greenAboveHeight_zero_type := by
  intro U x h y hy
  have hne : y ≠ x := hy
  have hnonneg : 0 ≤ sphereGreen U x y := by
    by_cases hm : y ∈ connectedComponentIn U x
    · exact ((sphereGreen_isLeast h).1.2.2.2.2 y ⟨hm, hne⟩).le
    · rw [sphereGreen_eq_zero (fun hp => hm hp.1)]
  simp [EnergySpec.greenAboveHeight, max_eq_left hnonneg]

theorem harmonicMeasure_poleComponent : EnergySpec.harmonicMeasure_poleComponent_type := by
  classical
  intro U x hU
  let V := connectedComponentIn U x
  have hx : x ∈ V := mem_connectedComponentIn hU.2.1
  have hVV : connectedComponentIn V x = V :=
    isPreconnected_connectedComponentIn.connectedComponentIn hx
  have hopen : IsOpen V := (sphereGreen_isLeast hU).1.1
  have hV : HasSphereGreen V x := by
    refine ⟨hopen, hx, ?_⟩
    rw [hVV]
    exact hU.2.2
  have hG : GreenSpec.sphereGreen U x = GreenSpec.sphereGreen V x := by
    funext y
    simp only [GreenSpec.sphereGreen, ite_eq_left hU.1, ite_eq_left hopen, hVV]
    rfl
  have hD : EnergySpec.greenSuperlevel U x 0 = EnergySpec.greenSuperlevel V x 0 := by
    rw [greenSuperlevel_zero U x hU, greenSuperlevel_zero V x hV, hVV]
  have hcut : EnergySpec.greenAboveHeight U x 0 = EnergySpec.greenAboveHeight V x 0 := by
    exact congrArg (fun G : S → ℝ => fun y => max (G y - 0) 0) hG
  have hpred : EnergySpec.IsGreenHarmonicMeasure U x 0 =
      EnergySpec.IsGreenHarmonicMeasure V x 0 := by
    funext μ
    simp only [EnergySpec.IsGreenHarmonicMeasure, hD, hcut]
  exact congrArg (fun P : Measure S → Prop =>
    if h : ∃ μ, P μ then Classical.choose h else 0) hpred

private theorem planeMeasure_ext_smooth {μ ν : Measure ℂ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (h : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ z, f z ∂μ) = ∫ z, f z ∂ν) : μ = ν := by
  have open_le (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (h : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        (∫ z, f z ∂μ) = ∫ z, f z ∂ν) (V : Set ℂ) (hV : IsOpen V) : μ V ≤ ν V := by
    rw [hV.measure_eq_iSup_isCompact μ]
    refine iSup_le fun K => iSup_le fun hKV => iSup_le fun hK => ?_
    obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : ℂ)
    let W := V ∩ Metric.ball 0 r
    have hW : IsOpen W := hV.inter Metric.isOpen_ball
    obtain ⟨f, hfs, hfr, hfw, hf1⟩ :=
      exists_contDiff_support_eq_eq_one_iff (n := ⊤) hW hK.isClosed (subset_inter hKV hr)
    have hc : HasCompactSupport f := by
      change IsCompact (closure (Function.support f))
      rw [hfw]
      exact (isCompact_closedBall 0 r).of_isClosed_subset isClosed_closure
        (closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall)
          Metric.isClosed_closedBall)
    have hlo (z : ℂ) : (K.indicator fun _ => (1 : ℝ)) z ≤ f z := by
      by_cases hz : z ∈ K
      · simp [hz, (hf1 z).mp hz]
      · simpa [hz] using (hfr (mem_range_self z)).1
    have hhi (z : ℂ) : f z ≤ (V.indicator fun _ => (1 : ℝ)) z := by
      by_cases hz : z ∈ V
      · simpa [hz] using (hfr (mem_range_self z)).2
      · have hzero : f z = 0 := by
          by_contra hn
          exact hz ((show z ∈ W by rw [← hfw]; exact hn).1)
        simp [hz, hzero]
    have hlow : μ.real K ≤ ∫ z, f z ∂μ := by
      rw [← integral_indicator_one hK.measurableSet]
      exact integral_mono ((integrable_const (1 : ℝ)).indicator hK.measurableSet)
        (hfs.continuous.integrable_of_hasCompactSupport hc) hlo
    have hhigh : (∫ z, f z ∂ν) ≤ ν.real V := by
      rw [← integral_indicator_one hV.measurableSet]
      exact integral_mono (hfs.continuous.integrable_of_hasCompactSupport hc)
        ((integrable_const (1 : ℝ)).indicator hV.measurableSet) hhi
    rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν)]
    exact ENNReal.ofReal_le_ofReal (hlow.trans ((h f hfs hc).le.trans hhigh))
  ext A hA
  rw [A.measure_eq_iInf_isOpen μ, A.measure_eq_iInf_isOpen ν]
  congr 1
  ext V
  congr 1
  ext hAV
  exact iInf_congr fun hV => le_antisymm (open_le μ ν h V hV)
    (open_le ν μ (fun f hf hc => (h f hf hc).symm) V hV)

private theorem finiteChart_measure_ext {μ ν : Measure S} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ p, sphereChartTest .finite f p ∂μ) = ∫ p, sphereChartTest .finite f p ∂ν) :
    μ = ν := by
  let C := (sphereCoordinate .finite).source
  have hC : MeasurableSet C := D12Complex.finiteChart_homeomorph.1.measurableSet
  have hchart : Measurable D12Complex.finiteCoordinate := by
    apply ContinuousOn.measurable_of_countable_compl D12Complex.continuousOn_finiteCoordinate
    simp [D12Complex.finiteChart]
  have hmap (ρ : Measure S) (f : ℂ → ℝ) (hf : Continuous f) :
      (∫ z, f z ∂(ρ.restrict C).map D12Complex.finiteCoordinate) =
        ∫ p, sphereChartTest .finite f p ∂ρ := by
    rw [integral_map hchart.aemeasurable hf.aestronglyMeasurable]
    exact (integral_indicator hC).symm
  have hm : (μ.restrict C).map D12Complex.finiteCoordinate =
      (ν.restrict C).map D12Complex.finiteCoordinate := by
    apply planeMeasure_ext_smooth
    intro f hf hc
    rw [hmap μ f hf.continuous, hmap ν f hf.continuous]
    exact h f hf hc
  have hback (ρ : Measure S) :
      ((ρ.restrict C).map D12Complex.finiteCoordinate).map D12Complex.sphereFinite =
        ρ.restrict C := by
    rw [Measure.map_map D12Complex.continuous_sphereFinite.measurable hchart]
    conv_rhs => rw [← Measure.map_id (μ := ρ.restrict C)]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem hC (μ := ρ)] with p hp
    exact D12Complex.finiteChart.left_inv hp
  have hr : μ.restrict C = ν.restrict C := by
    rw [← hback μ, ← hback ν, hm]
  have hsame (A : Set S) (hA : MeasurableSet A) : μ (A ∩ C) = ν (A ∩ C) := by
    simpa [Measure.restrict_apply hA] using congrArg (fun m : Measure S => m A) hr
  have hcomp : μ Cᶜ = ν Cᶜ := by
    rw [measure_compl hC (measure_ne_top μ _), measure_compl hC (measure_ne_top ν _),
      measure_univ, measure_univ]
    exact congrArg (1 - ·) (by simpa using hsame univ MeasurableSet.univ)
  ext A hA
  rw [← measure_inter_add_sdiff A hC, ← measure_inter_add_sdiff A hC, hsame A hA]
  have hc : Cᶜ = {D12Complex.sphereInfty} := by
    change ({D12Complex.sphereInfty}ᶜ : Set S)ᶜ = _
    exact compl_compl _
  change ν (A ∩ C) + μ (A ∩ Cᶜ) = ν (A ∩ C) + ν (A ∩ Cᶜ)
  rw [hc]
  by_cases ha : D12Complex.sphereInfty ∈ A
  · simp only [inter_singleton_of_mem ha]
    simpa only [hc] using congrArg (ν (A ∩ C) + ·) hcomp
  · simp [inter_singleton_of_notMem ha]

private theorem sphereChartTest_integrable_finite (ρ : Measure S) [IsFiniteMeasure ρ]
    {f : ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (sphereChartTest .finite f) ρ := by
  classical
  let C := (sphereCoordinate .finite).source
  have hC : MeasurableSet C := D12Complex.finiteChart_homeomorph.1.measurableSet
  have hcont : ContinuousOn (f ∘ D12Complex.finiteCoordinate) C :=
    hf.comp_continuousOn D12Complex.continuousOn_finiteCoordinate
  have hmeas : Measurable (sphereChartTest .finite f) :=
    hcont.measurable_piecewise continuousOn_const hC
  obtain ⟨b, hb⟩ := hf.norm.bddAbove_range_of_hasCompactSupport
    (hc.comp_left norm_zero)
  refine (integrable_const b).mono' hmeas.aestronglyMeasurable (.of_forall fun p => ?_)
  by_cases hp : p ∈ C
  · exact (congrArg norm (indicator_of_mem hp _)).le.trans (hb (mem_range_self _))
  · change ‖C.indicator (f ∘ D12Complex.finiteCoordinate) p‖ ≤ b
    rw [indicator_of_notMem hp, norm_zero]
    exact (norm_nonneg (f 0)).trans (hb (mem_range_self 0))

theorem isGreenHarmonicMeasure_unique : EnergySpec.isGreenHarmonicMeasure_unique_type := by
  intro U x M μ ν hμ hν
  obtain ⟨hμprob, _, hcμ⟩ := hμ
  obtain ⟨hνprob, _, hcν⟩ := hν
  let := hμprob
  let := hνprob
  apply finiteChart_measure_ext
  intro f hf hc
  have ht : tsupport f ⊆ sphereChartRegion .finite (univ : Set S) :=
    by simp [sphereChartRegion, GreenSpec.sphereChartRegion, sphereCoordinate,
      D12Complex.finiteChart]
  have hμtest := (hcμ.2 .finite).2 f hf hc ht
  have hνtest := (hcν.2 .finite).2 f hf hc ht
  have heq := hμtest.symm.trans hνtest
  have jint (ρ : Measure S) [IsFiniteMeasure ρ] :
      ρ.toSignedMeasure.Integrable (sphereChartTest .finite f) := by
    change Integrable _ ρ.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact sphereChartTest_integrable_finite ρ hf.continuous hc
  rw [VectorMeasure.integral_sub_vectorMeasure (jint (Measure.dirac x)) (jint μ),
      VectorMeasure.integral_sub_vectorMeasure (jint (Measure.dirac x)) (jint ν)] at heq
  simpa only [VectorMeasure.integral_toSignedMeasure, sub_right_inj] using heq

theorem greenHarmonicMeasure_of_exists : EnergySpec.greenHarmonicMeasure_of_exists_type := by
  intro U x M h
  unfold EnergySpec.greenHarmonicMeasure
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem existsUnique_isGreenHarmonicMeasure {U : Set S} {x : S} {M : ℝ}
    (h : ∃ μ, IsGreenHarmonicMeasure U x M μ) :
    ∃! μ, IsGreenHarmonicMeasure U x M μ := by
  obtain ⟨μ, hμ⟩ := h
  exact ⟨μ, hμ, fun ν hν => isGreenHarmonicMeasure_unique U x M ν μ hν hμ⟩

theorem greenHarmonicMeasure_average_of_submean {U : Set S} {x : S} {M : ℝ}
    (hsub : ∀ f : S → ℝ, ContinuousOn f (closure (greenSuperlevel U x M)) →
      (∀ c : SphereCoordinate,
        D12Complex.SubharmonicOn (sphereChartRegion c (greenSuperlevel U x M))
          (f ∘ (sphereCoordinate c).symm)) →
      f x ≤ ∫ y, f y ∂greenHarmonicMeasure U x M)
    {h : S → ℝ} (hh : ContinuousOn h (closure (greenSuperlevel U x M)))
    (hharm : SphereHarmonicOn (greenSuperlevel U x M) h) :
    (∫ y, h y ∂greenHarmonicMeasure U x M) = h x := by
  have hle := hsub h hh (fun c =>
    D12Complex.SubharmonicOperations.harmonicOn_subharmonicOn _ _ (hharm.2 c))
  have hnegative (c : SphereCoordinate) :
      D12Complex.HarmonicOn (sphereChartRegion c (greenSuperlevel U x M))
        ((fun y => -h y) ∘ (sphereCoordinate c).symm) := by
    have hc := hharm.2 c
    apply (D12Complex.HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hc.1).2
    exact ((D12Complex.HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hc.1).1 hc).neg
  have hge := hsub (fun y => -h y) hh.neg (fun c =>
    D12Complex.SubharmonicOperations.harmonicOn_subharmonicOn _ _ (hnegative c))
  rw [integral_neg] at hge
  exact le_antisymm (neg_le_neg_iff.mp hge) hle

private theorem finiteChartRegion_univ :
    GreenSpec.sphereChartRegion .finite (univ : Set S) = univ := by
  simp [GreenSpec.sphereChartRegion, sphereCoordinate, D12Complex.finiteChart]

private theorem weakPartial_ae_eq {e : ℂ} {u a b : ℂ → ℝ}
    (ha : QcSpec.HasWeakPartial univ e u a) (hb : QcSpec.HasWeakPartial univ e u b) :
    a =ᵐ[DiskSpec.planeArea] b := by
  apply ae_eq_of_integral_contDiff_smul_eq (locallyIntegrableOn_univ.mp ha.2.2.1)
    (locallyIntegrableOn_univ.mp hb.2.2.1)
  intro φ hd hc
  let test : QcSpec.PlaneTest (⊤ : TopologicalSpace.Opens ℂ) ℝ :=
    ⟨φ, hd, hc, by simp⟩
  have htest : tsupport (test : ℂ → ℝ) ⊆ (univ : Set ℂ) := subset_univ _
  have heq := (ha.2.2.2 test htest).trans (hb.2.2.2 test htest).symm
  simpa [QcSpec.planeTestPairing, test, smul_eq_mul, mul_comm] using heq

open private finiteChartGradient from MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnergyDefs

private theorem finiteChartGradient_eq_ae {u : S → ℝ}
    {dx dy : SphereCoordinate → ℂ → ℝ} (hu : HasFiniteDirichletEnergy u)
    (h : SphereWeakGradient u dx dy) :
    (finiteChartGradient u).1 =ᵐ[DiskSpec.planeArea] dx .finite ∧
      (finiteChartGradient u).2 =ᵐ[DiskSpec.planeArea] dy .finite := by
  have hv := h .finite
  have hw := (Classical.choose_spec (Classical.choose_spec hu.2)).1 .finite
  rw [finiteChartRegion_univ] at hv hw
  unfold finiteChartGradient
  rw [dite_eq_left hu]
  exact ⟨weakPartial_ae_eq hw.2.2.2.1 hv.2.2.2.1,
    weakPartial_ae_eq hw.2.2.2.2 hv.2.2.2.2⟩

theorem dirichletPairing_eq_of_gradients : EnergySpec.dirichletPairing_eq_of_gradients_type := by
  intro u v ux uy vx vy hu hv hgu hgv
  obtain ⟨hux, huy⟩ := finiteChartGradient_eq_ae hu hgu
  obtain ⟨hvx, hvy⟩ := finiteChartGradient_eq_ae hv hgv
  unfold EnergySpec.dirichletPairing EnergySpec.dirichletPairingFrom
  congr 1
  apply integral_congr_ae
  filter_upwards [hux, huy, hvx, hvy] with p h1 h2 h3 h4
  rw [h1, h2, h3, h4]

end YeChenII
