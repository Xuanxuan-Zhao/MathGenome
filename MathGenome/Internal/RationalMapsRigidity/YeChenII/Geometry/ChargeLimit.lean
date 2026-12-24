import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.ChargeLimit
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.ChargeRegular
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.TietzeExtension

noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff ENNReal Topology
open D12Complex (SphereCoordinate sphereCoordinate coordinateLaplacian)
open YeChenII.ChargeRegularSpec

namespace YeChenII

local instance : IsFiniteMeasureOnCompacts planeArea :=
  inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure ℂ))

open private coordinate_inverse_continuous coordinate_continuousAt coordinate_open from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic
open private mem_superlevel_off_pole pole_mem_superlevel from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Superlevels
open private reciprocal_finite from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Disk
open private integrable_mul_laplacian from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.ChargeRegular
open private laplacian_zero_off_support laplacian_directional directional_smooth from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic

private theorem greenAboveHeight_dist (U : Set S) (x : S) (s t : ℝ) (y : S) :
    ‖EnergySpec.greenAboveHeight U x s y - EnergySpec.greenAboveHeight U x t y‖ ≤ ‖s - t‖ := by
  change |max (GreenSpec.sphereGreen U x y - s) 0 - max (GreenSpec.sphereGreen U x y - t) 0| ≤ |s - t|
  apply abs_le.mpr
  have hst := le_abs_self (s - t)
  have hts := neg_abs_le (s - t)
  constructor
  · rw [neg_le_sub_iff_le_add]
    apply max_le
    · have := le_max_left (GreenSpec.sphereGreen U x y - s) (0 : ℝ)
      linarith
    · have := le_max_right (GreenSpec.sphereGreen U x y - s) (0 : ℝ)
      linarith [abs_nonneg (s - t)]
  · rw [sub_le_iff_le_add]
    apply max_le
    · have := le_max_left (GreenSpec.sphereGreen U x y - t) (0 : ℝ)
      linarith
    · have := le_max_right (GreenSpec.sphereGreen U x y - t) (0 : ℝ)
      linarith [abs_nonneg (s - t)]

private theorem measurable_above {U : Set S} {x : S}
    (hU : EnergySpec.HasBoundaryVanishingGreen U x) (t : ℝ) :
    Measurable (EnergySpec.greenAboveHeight U x t) := by
  classical
  have hg : Measurable (GreenSpec.sphereGreen U x) := by
    have hs : ContinuousOn (GreenSpec.sphereGreen U x) ({x} : Set S) :=
      continuousOn_singleton _ _
    have hm := hU.2.measurable_piecewise (show ContinuousOn (GreenSpec.sphereGreen U x) {x}ᶜᶜ by
      simpa only [compl_compl] using hs) (measurableSet_singleton x).compl
    convert hm using 1
    ext y
    simp
  exact (hg.sub_const t).max measurable_const

private theorem locallyIntegrable_above {U : Set S} {x : S}
    (hU : EnergySpec.HasBoundaryVanishingGreen U x) (t : ℝ) (c : SphereCoordinate) :
    LocallyIntegrableOn (EnergySpec.greenAboveHeight U x t ∘ (sphereCoordinate c).symm)
      (GreenSpec.sphereChartRegion c univ) planeArea := by
  have h := greenAboveHeight_locallyIntegrable hU (show (0 : ℝ) < 1 by norm_num) c
  have hd : LocallyIntegrableOn
      ((EnergySpec.greenAboveHeight U x t ∘ (sphereCoordinate c).symm) -
        (EnergySpec.greenAboveHeight U x 1 ∘ (sphereCoordinate c).symm))
        (GreenSpec.sphereChartRegion c univ) planeArea := by
    refine (locallyIntegrableOn_const (μ := planeArea) ‖t - 1‖).mono ?_ ?_
    · exact (((measurable_above hU t).sub (measurable_above hU 1)).comp
        (coordinate_inverse_continuous c).measurable).aestronglyMeasurable
    · exact Eventually.of_forall fun z => by
        simpa using greenAboveHeight_dist U x t 1 ((sphereCoordinate c).symm z)
  convert hd.add h using 1
  ext z
  exact (sub_add_cancel _ _).symm

private theorem continuous_chartTest (c : SphereCoordinate) {φ : ℂ → ℝ}
    (hφ : Continuous φ) (hk : HasCompactSupport φ) :
    Continuous (sphereChartTest c φ) := by
  let e := sphereCoordinate c
  let K := e.symm '' tsupport φ
  have hc : IsClosed K := (hk.image (coordinate_inverse_continuous c)).isClosed
  have hkS : K ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (by cases c <;> simp [e, sphereCoordinate, D12Complex.finiteChart,
      D12Complex.infinityChart])
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ e.source
  · apply (hφ.continuousAt.comp (coordinate_continuousAt c p hp)).congr
    filter_upwards [(coordinate_open c).mem_nhds hp] with q hq
    exact (indicator_of_mem hq (φ ∘ e)).symm
  · apply (continuousAt_const (y := (0 : ℝ)) (x := p)).congr
    filter_upwards [hc.isOpen_compl.mem_nhds (show p ∉ K from fun h => hp (hkS h))] with q hq
    by_cases hq' : q ∈ e.source
    · change (0 : ℝ) = e.source.indicator (φ ∘ e) q
      rw [indicator_of_mem hq']
      exact (image_eq_zero_of_notMem_tsupport (fun hw => hq ⟨e q, hw, e.left_inv hq'⟩)).symm
    · exact (indicator_of_notMem hq' (φ ∘ e)).symm

private theorem above_pairing_tendsto {U : Set S} {x : S} (hU : EnergySpec.HasBoundaryVanishingGreen U x)
    (M : ℝ) (c : SphereCoordinate) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ GreenSpec.sphereChartRegion c univ) :
    Tendsto (fun t => -(∫ z in GreenSpec.sphereChartRegion c univ,
        EnergySpec.greenAboveHeight U x t ((sphereCoordinate c).symm z) *
          coordinateLaplacian φ z ∂planeArea) / (2 * Real.pi)) (𝓝 M)
      (𝓝 (-(∫ z in GreenSpec.sphereChartRegion c univ,
        EnergySpec.greenAboveHeight U x M ((sphereCoordinate c).symm z) *
          coordinateLaplacian φ z ∂planeArea) / (2 * Real.pi))) := by
  let V := GreenSpec.sphereChartRegion c (univ : Set S)
  let μ := planeArea.restrict V
  let L := coordinateLaplacian φ
  have hL : Continuous L := by
    dsimp [L]
    rw [laplacian_directional hφ]
    exact (directional_smooth (directional_smooth hφ)).continuous.add
      (directional_smooth (directional_smooth hφ)).continuous
  have hLs : tsupport L ⊆ tsupport φ := by
    refine closure_minimal ?_ isClosed_closure
    intro z hz
    by_contra hn
    exact hz (laplacian_zero_off_support hφ hn)
  have hLK : HasCompactSupport L := hk.of_isClosed_subset (isClosed_tsupport _) hLs
  have hLI : Integrable L μ := (hL.integrable_of_hasCompactSupport hLK).restrict
  have hI (t : ℝ) : Integrable
      (fun z => EnergySpec.greenAboveHeight U x t ((sphereCoordinate c).symm z) * L z) μ := by
    have hloc := locallyIntegrable_above hU t c
    have hv : V = univ := by
      cases c <;> simp [V, GreenSpec.sphereChartRegion, sphereCoordinate, D12Complex.finiteChart,
        D12Complex.infinityChart]
    rw [show μ = planeArea by simp [μ, hv]]
    rw [show GreenSpec.sphereChartRegion c (univ : Set S) = univ from hv, locallyIntegrableOn_univ] at hloc
    exact integrable_mul_laplacian hloc hφ hk
  apply Tendsto.div_const
  apply Filter.Tendsto.neg
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hh : Tendsto (fun t : ℝ => ‖t - M‖ * ∫ z, ‖L z‖ ∂μ) (𝓝 M) (𝓝 0) := by
    simpa using (((continuous_id.sub (continuous_const (y := M))).norm.mul_const
      (∫ z, ‖L z‖ ∂μ)).tendsto' M 0 (by simp))
  apply squeeze_zero (fun _ => dist_nonneg) _ hh
  intro t
  rw [dist_eq_norm, ← integral_sub (hI t) (hI M)]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hLI.norm.const_mul _)
  filter_upwards with z
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (greenAboveHeight_dist U x t M _) (norm_nonneg _)

private theorem superlevel_open {U : Set S} {x : S} {M : ℝ}
    (hU : EnergySpec.HasBoundaryVanishingGreen U x) (hM : 0 ≤ M) :
    IsOpen (EnergySpec.greenSuperlevel U x M) := by
  rcases hM.eq_or_lt with rfl | hM
  · rw [greenSuperlevel_zero U x hU.1]
    exact (sphereGreen_isLeast hU.1).1.1
  · exact (greenSuperlevel_domain U x M hU hM).2.1

/-- A convergent family of regular boundary measures carries its charge equation
to the limiting height. The two open parts of the frontier complement have
zero mass by Portmanteau and exhaustion by higher superlevels. -/
private theorem greenCharge_weakLimit {ι : Type*} {l : Filter ι} [l.NeBot]
    {U : Set S} {x : S} {M : ℝ} (hU : EnergySpec.HasBoundaryVanishingGreen U x) (hM : 0 ≤ M)
    {t : ι → ℝ} {muAt : ι → ProbabilityMeasure S} {ν : ProbabilityMeasure S}
    (ht : Tendsto t l (𝓝 M)) (hgt : ∀ᶠ i in l, M < t i)
    (hc : ∀ᶠ i in l, EnergySpec.IsGreenHarmonicMeasure U x (t i) (muAt i : Measure S))
    (hν : Tendsto muAt l (𝓝 ν)) : EnergySpec.IsGreenHarmonicMeasure U x M (ν : Measure S) := by
  let _ : TopologicalSpace.PseudoMetrizableSpace S := by
    obtain ⟨m, hm, _, _⟩ := sphericalMetric
    let _ : MetricSpace S := m
    exact ⟨⟨m.toUniformSpace, hm, inferInstance⟩⟩
  have open_null {O : Set S} (hO : IsOpen O)
      (hn : ∀ᶠ i in l, (muAt i : Measure S) O = 0) : (ν : Measure S) O = 0 := by
    apply le_antisymm _ bot_le
    simpa [Filter.liminf_congr hn] using
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hO
  have h_outer : (ν : Measure S) (closure (EnergySpec.greenSuperlevel U x M))ᶜ = 0 := by
    apply open_null isClosed_closure.isOpen_compl
    filter_upwards [hgt, hc] with i hi hci
    exact measure_mono_null (compl_subset_compl.mpr (frontier_subset_closure.trans
      ((closure_greenSuperlevel_subset hU hM hi).trans subset_closure))) hci.2.1
  obtain ⟨s, _, hs, hsreg⟩ := greenRegularHeights_approach U x M hU hM
  have h_inner (n : ℕ) : (ν : Measure S) (EnergySpec.greenSuperlevel U x (s n)) = 0 := by
    have hspos := hM.trans_lt (hsreg n).1
    apply open_null (superlevel_open hU hspos.le)
    filter_upwards [ht (gt_mem_nhds (hsreg n).1), hgt, hc] with i hi hti hci
    have hi' : t i < s n := hi
    have hsub := (subset_closure : EnergySpec.greenSuperlevel U x (s n) ⊆ closure (EnergySpec.greenSuperlevel U x (s n))).trans
      (closure_greenSuperlevel_subset hU (hM.trans hti.le) hi')
    refine measure_mono_null ?_ hci.2.1
    intro p hp hf
    exact hf.2 ((superlevel_open hU (hM.trans hti.le)).interior_eq.symm ▸ hsub hp)
  have hcover : EnergySpec.greenSuperlevel U x M ⊆ ⋃ n, EnergySpec.greenSuperlevel U x (s n) := by
    intro p hp
    by_cases he : p = x
    · exact mem_iUnion.mpr ⟨0, he ▸ pole_mem_superlevel hU.1 (s 0)⟩
    · have hlt := (mem_superlevel_off_pole hM he).mp hp
      have hev : ∀ᶠ n in atTop, s n < GreenSpec.sphereGreen U x p := hs (gt_mem_nhds hlt)
      obtain ⟨n, hn⟩ := hev.exists
      exact mem_iUnion.mpr ⟨n, (mem_superlevel_off_pole (hM.trans (hsreg n).1.le) he).mpr hn⟩
  have hzero := measure_mono_null hcover (measure_iUnion_null h_inner)
  refine ⟨inferInstance, ?_, isOpen_univ, fun c => ⟨locallyIntegrable_above hU M c, ?_⟩⟩
  · rw [frontier, (superlevel_open hU hM).interior_eq, Set.compl_sdiff]
    exact measure_union_null hzero h_outer
  · intro φ hφ hk hsupp
    let F : C(S, ℝ) := ⟨sphereChartTest c φ, continuous_chartTest c hφ.continuous hk⟩
    have jint (ρ : Measure S) [IsFiniteMeasure ρ] :
        ρ.toSignedMeasure.Integrable (sphereChartTest c φ) := by
      change Integrable _ ρ.toSignedMeasure.variation
      rw [Measure.variation_toSignedMeasure]
      exact F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have eq_signed (ρ : Measure S) [IsFiniteMeasure ρ] :
        (∫ᵛ p, sphereChartTest c φ p ∂<•((Measure.dirac x).toSignedMeasure - ρ.toSignedMeasure)) =
          F x - ∫ p, F p ∂ρ := by
      rw [VectorMeasure.integral_sub_vectorMeasure (jint (Measure.dirac x)) (jint ρ),
        VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure,
        integral_dirac]
      rfl
    rw [eq_signed]
    apply tendsto_nhds_unique ((above_pairing_tendsto hU M c hφ hk hsupp).comp ht)
    apply ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν (BoundedContinuousFunction.mkOfCompact F)).const_sub
      (F x)).congr'
    filter_upwards [hc] with i hi
    change F x - (∫ p, F p ∂(muAt i : Measure S)) =
      -(∫ z in GreenSpec.sphereChartRegion c univ,
        (EnergySpec.greenAboveHeight U x (t i) ∘ (sphereCoordinate c).symm) z *
          coordinateLaplacian φ z ∂DiskSpec.planeArea) / (2 * Real.pi)
    rw [← eq_signed]
    exact ((hi.2.2.2 c).2 φ hφ hk hsupp).symm

/-- Compactness supplies a cluster point along the regular heights. The charge
equation and uniqueness then give convergence along the entire filter. -/
private theorem greenCharge_exists_and_converges {U : Set S} {x : S} {M : ℝ}
    (hU : EnergySpec.HasBoundaryVanishingGreen U x) (hM : 0 ≤ M) :
    EnergySpec.IsGreenHarmonicMeasure U x M (EnergySpec.greenHarmonicMeasure U x M) ∧
      ∀ h : C(S, ℝ),
        Tendsto (fun t : ℝ => ∫ y, h y ∂EnergySpec.greenHarmonicMeasure U x t)
          (𝓝[Set.Ioi M \ SuperlevelsSpec.greenCriticalHeights U x] M)
          (𝓝 (∫ y, h y ∂EnergySpec.greenHarmonicMeasure U x M)) := by
  classical
  let A := Set.Ioi M \ SuperlevelsSpec.greenCriticalHeights U x
  let l := 𝓝[A] M
  obtain ⟨s, _, hs, hsreg⟩ := greenRegularHeights_approach U x M hU hM
  have hs' : Tendsto s atTop l := tendsto_nhdsWithin_iff.mpr
    ⟨hs, Eventually.of_forall hsreg⟩
  let _ : l.NeBot := hs'.neBot
  have hprob (t : ℝ) (ht : t ∈ A) :
      EnergySpec.IsGreenHarmonicMeasure U x t (EnergySpec.greenHarmonicMeasure U x t) := by
    obtain ⟨μ, n, γ, _, _, _, _, hμ⟩ :=
      greenRegularCharge U x t hU (hM.trans_lt ht.1) ht.2
    exact greenHarmonicMeasure_of_exists ⟨μ, hμ⟩
  let muAt (t : ℝ) : ProbabilityMeasure S :=
    if ht : t ∈ A then ⟨EnergySpec.greenHarmonicMeasure U x t, (hprob t ht).choose⟩
    else ⟨Measure.dirac x, inferInstance⟩
  have hA : ∀ᶠ t in l, t ∈ A := self_mem_nhdsWithin
  have hmuAt : ∀ᶠ t in l, (muAt t : Measure S) = EnergySpec.greenHarmonicMeasure U x t := by
    filter_upwards [self_mem_nhdsWithin (a := M) (s := A)] with t ht
    simp [muAt, ht]
  have horig : ∀ ν : ProbabilityMeasure S, MapClusterPt ν l muAt →
      EnergySpec.IsGreenHarmonicMeasure U x M (ν : Measure S) := by
    intro ν hν
    let k := l ⊓ comap muAt (𝓝 ν)
    have _ : k.NeBot := neBot_inf_comap_iff_map.mpr (by
      rw [inf_comm]
      exact hν)
    have hkl : k ≤ l := inf_le_left
    apply greenCharge_weakLimit hU hM (t := id) (muAt := muAt)
      ((tendsto_id'.mpr nhdsWithin_le_nhds).mono_left hkl)
      ((hA.mono fun _ ht => ht.1).filter_mono hkl)
    · filter_upwards [hA.filter_mono hkl,
        hmuAt.filter_mono hkl] with t ht he
      simpa only [id_eq, he] using hprob t ht
    · exact map_le_iff_le_comap.mpr inf_le_right
  have _ : NeBot (map muAt l) := inferInstance
  obtain ⟨ν, hν⟩ := exists_clusterPt_of_compactSpace (map muAt l)
  have hvalid := horig ν hν
  have hcanon := greenHarmonicMeasure_of_exists ⟨(ν : Measure S), hvalid⟩
  refine ⟨hcanon, fun h => ?_⟩
  have hlim : Tendsto muAt l (𝓝 ν) := by
    apply tendsto_nhds_of_unique_mapClusterPt
    intro ν' hν'
    exact Subtype.ext (isGreenHarmonicMeasure_unique U x M _ _ (horig ν' hν') hvalid)
  have he := isGreenHarmonicMeasure_unique U x M _ _ hvalid hcanon
  rw [← he]
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim (BoundedContinuousFunction.mkOfCompact h)).congr'
  exact hmuAt.mono fun t ht => by
    change (∫ y, h y ∂(muAt t : Measure S)) = _
    rw [ht]


theorem greenHarmonicMeasure_limit : ChargeLimitSpec.greenHarmonicMeasure_limit_type := by
  intro U x M hU hM
  obtain ⟨hμ, hlim⟩ := greenCharge_exists_and_converges hU hM
  refine ⟨hμ, existsUnique_isGreenHarmonicMeasure ⟨_, hμ⟩, ?_, hlim⟩
  rcases hM.eq_or_lt with rfl | hM'
  · rw [greenSuperlevel_zero U x hU.1]
    exact harmonicMeasure_poleComponent U x hU.1
  · obtain ⟨hD, hG, _⟩ := greenSuperlevel_kernel U x M hU hM'
    have hlevels : EnergySpec.greenSuperlevel (EnergySpec.greenSuperlevel U x M) x 0 = EnergySpec.greenSuperlevel U x M := by
      rw [greenSuperlevel_zero _ _ hD.1]
      exact (greenSuperlevel_domain U x M hU hM').2.2.1.isPreconnected.connectedComponentIn
        (greenSuperlevel_domain U x M hU hM').1
    have hcut : EnergySpec.greenAboveHeight (EnergySpec.greenSuperlevel U x M) x 0 = EnergySpec.greenAboveHeight U x M := by
      funext p
      change max (GreenSpec.sphereGreen (EnergySpec.greenSuperlevel U x M) x p - 0) 0 = _
      rw [hG, sub_zero, max_eq_left]
      exact le_max_right _ _
    have hp : EnergySpec.IsGreenHarmonicMeasure (EnergySpec.greenSuperlevel U x M) x 0
        (EnergySpec.greenHarmonicMeasure U x M) := by
      unfold EnergySpec.IsGreenHarmonicMeasure at hμ ⊢
      rwa [hlevels, hcut]
    exact isGreenHarmonicMeasure_unique _ _ _ _ _ hp
      (greenHarmonicMeasure_of_exists ⟨_, hp⟩)

private theorem integral_eq_of_frontier {U : Set S} {x : S} {M t : ℝ} {μ : Measure S}
    {g h : S → ℝ} (hμ : EnergySpec.IsGreenHarmonicMeasure U x t μ)
    (hsub : closure (EnergySpec.greenSuperlevel U x t) ⊆ closure (EnergySpec.greenSuperlevel U x M))
    (he : EqOn g h (closure (EnergySpec.greenSuperlevel U x M))) :
    (∫ p, g p ∂μ) = ∫ p, h p ∂μ := by
  apply integral_congr_ae
  have hf : ∀ᵐ p ∂μ, p ∈ frontier (EnergySpec.greenSuperlevel U x t) := by
    rw [ae_iff]
    exact hμ.2.1
  exact hf.mono fun _ hp => he (hsub (frontier_subset_closure hp))

theorem greenHarmonicMeasure_submean : ChargeLimitSpec.greenHarmonicMeasure_submean_type := by
  intro U x M hU hM h hh hsub
  let A := Ioi M \ SuperlevelsSpec.greenCriticalHeights U x
  let l := 𝓝[A] M
  obtain ⟨s, _, hs, hsreg⟩ := greenRegularHeights_approach U x M hU hM
  have hs' : Tendsto s atTop l := tendsto_nhdsWithin_iff.mpr
    ⟨hs, Eventually.of_forall hsreg⟩
  let _ : l.NeBot := hs'.neBot
  let K := closure (EnergySpec.greenSuperlevel U x M)
  let f : C(K, ℝ) := ⟨fun y => h y, continuousOn_iff_continuous_domRestrict.mp hh⟩
  obtain ⟨g, hg⟩ := f.exists_extension' (isClosed_closure (s := EnergySpec.greenSuperlevel U x M)).isClosedEmbedding_subtypeVal
  have he : EqOn g h K := fun p hp => congrFun hg ⟨p, hp⟩
  obtain ⟨hμ, hlim⟩ := greenCharge_exists_and_converges hU hM
  rw [← integral_eq_of_frontier hμ Subset.rfl he]
  apply ge_of_tendsto (hlim g)
  filter_upwards [self_mem_nhdsWithin (a := M) (s := A)] with t ht
  have ht' := hM.trans_lt ht.1
  obtain ⟨μ, n, γ, _, _, _, _, hμt⟩ := greenRegularCharge U x t hU ht' ht.2
  have hc := greenHarmonicMeasure_of_exists ⟨_, hμt⟩
  have hnest := closure_greenSuperlevel_subset hU hM ht.1
  rw [integral_eq_of_frontier hc (hnest.trans subset_closure) he]
  exact greenRegularSubmean U x t hU ht' ht.2 _ hc _ h hnest hsub

theorem greenHarmonicMeasure_average : ChargeLimitSpec.greenHarmonicMeasure_average_type := by
  intro U x M hU hM h hh hharm
  apply greenHarmonicMeasure_average_of_submean _ hh hharm
  intro f hf hs
  exact greenHarmonicMeasure_submean U x M hU hM f hf
    ⟨hharm.1, hf.mono subset_closure,
      fun c => D12Complex.SubharmonicDefinition.subharmonicOn_circleSubmeanOn (hs c)⟩

private theorem standardChart_area (c : SphereCoordinate) (B : Set ℂ) (hB : MeasurableSet B)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y in (sphereCoordinate c).symm '' B, f y ∂sphericalArea) =
      ∫⁻ z in B, f ((sphereCoordinate c).symm z) *
        ENNReal.ofReal (1 / (1 + ‖z‖ ^ 2) ^ 2) ∂planeArea := by
  let u : UnitPhase := ⟨1, norm_one⟩
  have hrot (z : ℂ) :
      D12Complex.Chordal.chartRotation 0 (sphereFinite z) = sphereFinite z := by
    change D12Complex.Mobius.spherePair (1 * z + -0) (star (0 : ℂ) * z + 1) = _
    simp [D12Complex.Mobius.spherePair]
  cases c with
  | finite =>
    have he : A .finite u (sphereFinite 0) 1 = (sphereCoordinate .finite).symm := by
      funext z
      change D12Complex.Chordal.chartRotation (-(0 : ℂ))
        (sphereFinite (1 * (↑(1 : ℝ) * z))) = sphereFinite z
      simpa using hrot z
    simpa only [he, one_pow, one_mul] using physicalChart_lintegral .finite u
      (sphereFinite 0) (OnePoint.coe_ne_infty 0) 1 zero_lt_one B hB f hf
  | reciprocal =>
    have he : A .reciprocal u sphereInfty 1 = (sphereCoordinate .reciprocal).symm := by
      funext z
      change D12Complex.Chordal.reciprocal (D12Complex.Chordal.chartRotation (-(0 : ℂ))
        (sphereFinite (1 * (↑(1 : ℝ) * z)))) = D12Complex.infinityParametrization z
      rw [Complex.ofReal_one, one_mul, one_mul, neg_zero, hrot]
      exact reciprocal_finite z
    have hsrc : sphereInfty ∈ (sphereCoordinate .reciprocal).source :=
      Ne.symm (OnePoint.coe_ne_infty 0)
    simpa only [he, one_pow, one_mul] using physicalChart_lintegral .reciprocal u
      sphereInfty hsrc 1 zero_lt_one B hB f hf

private theorem integrable_above {U : Set S} {x : S}
    (hU : EnergySpec.HasBoundaryVanishingGreen U x) (t : ℝ) :
    Integrable (EnergySpec.greenAboveHeight U x t) sphericalArea := by
  let B := Metric.closedBall (0 : ℂ) 1
  let g := EnergySpec.greenAboveHeight U x t
  have hg := measurable_above hU t
  have hchart (c : SphereCoordinate) :
      IntegrableOn g ((sphereCoordinate c).symm '' B) sphericalArea := by
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, standardChart_area c B Metric.isClosed_closedBall.measurableSet
      hg.enorm]
    have hi := (locallyIntegrable_above hU t c).integrableOn_compact_subset
      (t := B) (by cases c <;> simp [GreenSpec.sphereChartRegion, sphereCoordinate,
        D12Complex.finiteChart, D12Complex.infinityChart]) (isCompact_closedBall _ _)
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hi.hasFiniteIntegral
    refine mul_le_of_le_one_right' ?_
    apply ENNReal.ofReal_le_one.mpr
    have h : 1 ≤ (1 + ‖z‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖z‖, sq_nonneg (‖z‖ ^ 2)]
    exact (div_le_one (lt_of_lt_of_le zero_lt_one h)).mpr h
  have hcover : (sphereCoordinate .finite).symm '' B ∪
      (sphereCoordinate .reciprocal).symm '' B = univ := by
    apply eq_univ_of_forall
    intro p
    induction p using OnePoint.rec with
    | infty =>
      refine Or.inr ⟨0, by simp [B], ?_⟩
      change D12Complex.infinityParametrization 0 = OnePoint.infty
      simp [D12Complex.infinityParametrization, D12Complex.sphereInfty]
    | coe z =>
      by_cases hz : ‖z‖ ≤ 1
      · exact Or.inl ⟨z, by simpa [B, Metric.mem_closedBall, dist_zero_right], rfl⟩
      · have hpos : 0 < ‖z‖ := zero_lt_one.trans (lt_of_not_ge hz)
        have hz0 : z ≠ 0 := norm_pos_iff.mp hpos
        refine Or.inr ⟨z⁻¹, ?_, ?_⟩
        · simpa [B, Metric.mem_closedBall, dist_zero_right, norm_inv] using
            (inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hz)))
        · simp [sphereCoordinate, D12Complex.infinityChart, D12Complex.infinityParametrization,
            inv_ne_zero hz0, D12Complex.sphereFinite]
  rw [← integrableOn_univ, ← hcover]
  exact integrableOn_union.mpr ⟨hchart .finite, hchart .reciprocal⟩

theorem greenAboveHeight_L1 : ChargeLimitSpec.greenAboveHeight_L1_type := by
  intro U x M hU _
  let _ : IsFiniteMeasure sphericalArea := ⟨by rw [sphericalArea_total]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨integrable_above hU M, ?_⟩
  have ht : Tendsto (fun t : ℝ => ‖t - M‖ * (sphericalArea univ).toReal)
      (𝓝[Set.Ioi M] M) (𝓝 0) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa using (((continuous_id.sub (continuous_const (y := M))).norm.mul_const
      (sphericalArea univ).toReal).tendsto' M 0 (by simp))
  apply squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) _ ht
  intro t
  have hb := integral_mono_of_nonneg (μ := sphericalArea)
    (Eventually.of_forall fun y => norm_nonneg (EnergySpec.greenAboveHeight U x t y -
      EnergySpec.greenAboveHeight U x M y)) (integrable_const ‖t - M‖)
    (Eventually.of_forall fun y => greenAboveHeight_dist U x t M y)
  simpa [integral_const, measureReal_def, mul_comm] using hb

end YeChenII
