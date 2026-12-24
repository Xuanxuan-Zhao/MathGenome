import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnFlux
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.ChargeLimit
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Jensen
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnGreen
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Potential
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.BoundaryExtension
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.MeasureLaplacian
import Batteries.Tactic.OpenPrivate

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal ContDiff

noncomputable section

namespace YeChenII

open D12Complex (SphereCoordinate sphereCoordinate)
open GermSpec (Holomorphic degree)
open MeasureLaplacianSpec (HasSpherePositiveLaplacianOn IsCountingPullback)
open private continuous_chartTest from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.ChargeLimit
open private green_nonnegative from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Potential
open private coordinateLaplacian_eq_zero_off_support from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.MeasureLaplacian

/-- Away from the pole, the extended Green function has the boundary probability
as its positive Laplacian divided by `2π`. -/
private theorem boundary_measure_laplacian {W : Set S} {c : S}
    (hW : HasBoundaryVanishingGreen W c) :
    ∃ ν : Measure S, IsProbabilityMeasure ν ∧
      HasSpherePositiveLaplacianOn ({c}ᶜ) (sphereGreen W c) ν := by
  let ν := greenHarmonicMeasure W c 0
  obtain ⟨hprob, _, hcharge⟩ :=
    (greenHarmonicMeasure_limit W c 0 hW le_rfl).1
  have : IsProbabilityMeasure ν := hprob
  refine ⟨ν, hprob, isClosed_singleton.isOpen_compl, fun K _ _ => measure_lt_top ν K, ?_⟩
  intro d ψ hψ hk hs
  have hF := continuous_chartTest d hψ.continuous hk
  have jint (μ : Measure S) [IsFiniteMeasure μ] :
      μ.toSignedMeasure.Integrable (sphereChartTest d ψ) := by
    change Integrable _ μ.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero : sphereChartTest d ψ c = 0 := by
    by_cases hc : c ∈ (sphereCoordinate d).source
    · change (sphereCoordinate d).source.indicator (ψ ∘ sphereCoordinate d) c = 0
      rw [indicator_of_mem hc, Function.comp_apply]
      apply image_eq_zero_of_notMem_tsupport
      intro h
      have hmem := (hs h).2
      change (sphereCoordinate d).symm (sphereCoordinate d c) ∈ ({c}ᶜ : Set S) at hmem
      rw [(sphereCoordinate d).left_inv hc] at hmem
      exact hmem (mem_singleton c)
    · exact indicator_of_notMem hc _
  have h := (hcharge.2 d).2 ψ hψ hk
    (hs.trans (fun _ hz => ⟨hz.1, mem_univ _⟩))
  rw [VectorMeasure.integral_sub_vectorMeasure (jint (Measure.dirac c)) (jint ν),
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure,
    integral_dirac, hzero, zero_sub, neg_div] at h
  have he := neg_inj.mp h
  rw [← he]
  congr 1
  rw [← integral_indicator (Harmonic.chartRegionOpen _ isClosed_singleton.isOpen_compl _).measurableSet,
    ← integral_indicator (Harmonic.chartRegionOpen _ isOpen_univ _).measurableSet]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ sphereChartRegion d ({c}ᶜ)
  · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ sphereChartRegion d univ from
      ⟨hz.1, mem_univ _⟩)]
    simp only [Function.comp_apply, greenAboveHeight_zero W c hW.1 hz.2]
  · rw [indicator_of_notMem hz]
    by_cases hzu : z ∈ sphereChartRegion d univ
    · rw [indicator_of_mem hzu]
      have hnot : z ∉ tsupport ψ := fun hmem => hz (hs hmem)
      rw [coordinateLaplacian_eq_zero_off_support hnot, mul_zero]
    · rw [indicator_of_notMem hzu]

private theorem green_sum_of_boundary_vanishing {ι : Type} [Fintype ι]
    (W : Set S) (c : S) (y : ι → S) (φ : ι → ℂ → S) (M : ℝ≥0) (ρ r : ℝ)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hr : 0 < r) (hr₁ : r < 1)
    (hW : HasBoundaryVanishingGreen W c)
    (hφ : ∀ i, Holomorphic (M := .plane) (N := .sphere) unitDisk (φ i))
    (havoid : ∀ i, MapsTo (φ i) unitDisk ({c}ᶜ))
    (hdeg : ∀ i, ∀ z ∈ unitDisk, degree (M := .plane) (N := .sphere) (φ i) z = 1)
    (hmult : ∀ p : S, ∑ i, ChangeSpec.fiberMultiplicity unitDisk (φ i) p ≤ (M : ℝ≥0∞))
    (hy : ∀ i, y i ∈ φ i '' disk 0 r)
    (hdisj : ∀ i, Disjoint (φ i '' disk 0 ρ) W) :
    let t := (1 + r) / 2
    ∑ i, sphereGreen W c (y i) ≤
      ((t + r) / (t - r) * Real.log (1 / ρ)) * (M : ℝ) := by
  classical
  obtain ⟨ν, hν, hΔ⟩ := boundary_measure_laplacian hW
  have : IsProbabilityMeasure ν := hν
  choose μ hcount hplane hsub using fun i => pullback_positiveLaplacian
    _ _ ν (φ i) hW.2 hΔ (hφ i) (havoid i) (hdeg i)
  have hDisk : IsOpen unitDisk := isOpen_ball
  have hmass (i : ι) : μ i unitDisk = ∫⁻ p, ChangeSpec.fiberMultiplicity unitDisk (φ i) p ∂ν := by
    simpa only [inter_self] using (hcount i unitDisk hDisk.measurableSet).2
  have hmeas (i : ι) : Measurable (ChangeSpec.fiberMultiplicity unitDisk (φ i)) := by
    simpa only [inter_self] using (hcount i unitDisk hDisk.measurableSet).1
  have htotal : ∑ i, μ i unitDisk ≤ (M : ℝ≥0∞) := by
    simp_rw [hmass]
    rw [← lintegral_finsetSum _ (fun i _ => hmeas i)]
    simpa using (lintegral_mono (μ := ν) hmult)
  have hfin (i : ι) : μ i unitDisk ≠ ⊤ := ne_of_lt
    ((Finset.single_le_sum (f := fun i => μ i unitDisk) (fun _ _ => bot_le)
      (Finset.mem_univ i)).trans_lt (htotal.trans_lt ENNReal.coe_lt_top))
  have hJ (i : ι) : JensenSpec.HasDiskLaplacian (sphereGreen W c ∘ φ i) (μ i) := by
    intro ψ hψ hk hs
    have h := (hplane i).2.2 ψ hψ hk hs
    have hψeq : (DiskSpec.unitDisk.indicator ψ) = ψ := indicator_eq_self.mpr
      ((subset_tsupport ψ).trans hs)
    have hIntegral : (∫ z in DiskSpec.unitDisk, ψ z ∂μ i) = ∫ z, ψ z ∂μ i := by
      rw [← integral_indicator hDisk.measurableSet, hψeq]
    rw [hIntegral]
    exact (div_eq_iff (by positivity : (2 * Real.pi) ≠ 0)).mp h |>.trans (mul_comm _ _)
  let t := (1 + r) / 2
  let C := (t + r) / (t - r) * Real.log (1 / ρ)
  have hC : 0 ≤ C := by
    have ht : 0 < t - r := by dsimp [t]; linarith
    exact mul_nonneg (div_nonneg (by dsimp [t]; linarith) ht.le)
      (Real.log_nonneg ((le_div_iff₀ hρ).mpr (by linarith)))
  have hi (i : ι) : sphereGreen W c (y i) ≤ C * (μ i unitDisk).toReal := by
    have : IsFiniteMeasure ((μ i).restrict unitDisk) :=
      ⟨by simpa using lt_top_iff_ne_top.mpr (hfin i)⟩
    obtain ⟨z, hz, he⟩ := hy i
    rw [← he]
    apply diskJensenBound _ (μ i) ρ r hρ hρ₁ hr hr₁ (hsub i)
      (fun z _ => green_nonnegative _ _ _) _ (hJ i) z hz
    intro w hw
    change sphereGreen W c (φ i w) = 0
    exact sphereGreen_eq_zero (fun hp =>
      disjoint_left.mp (hdisj i) (mem_image_of_mem _ hw)
        (connectedComponentIn_subset _ _ hp.1))
  change ∑ i, sphereGreen W c (y i) ≤ C * (M : ℝ)
  calc
    _ ≤ ∑ i, C * (μ i unitDisk).toReal := Finset.sum_le_sum fun i _ => hi i
    _ = C * (∑ i, μ i unitDisk).toReal := by
      rw [ENNReal.toReal_sum (fun i _ => hfin i), Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      simpa using ENNReal.toReal_mono ENNReal.coe_ne_top htotal) hC


open private exists_rotation_center dist_zero_infty from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private sphere_locallyConnected open_component_compl from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic

private theorem antipodal_center (a : S) :
    ∃ b : S, DiskSpec.sphericalDist a b = Real.pi / 2 ∧
      ∀ x : S, x ≠ a → DiskSpec.sphericalDist b x < Real.pi / 2 := by
  obtain ⟨d, u, _, hb⟩ := exists_rotation_center a
  let R := DiskSpec.rotationAt d u a
  have hR := rotationAt_isometry d u a
  refine ⟨R DiskSpec.sphereInfty, ?_, ?_⟩
  · calc
      _ = DiskSpec.sphericalDist (R (DiskSpec.sphereFinite 0)) (R DiskSpec.sphereInfty) :=
        congrArg (fun x => DiskSpec.sphericalDist x (R DiskSpec.sphereInfty)) hb.symm
      _ = Real.pi / 2 := (hR.2 _ _).trans dist_zero_infty
  · intro x hx
    obtain ⟨z, rfl⟩ := hR.1.surjective x
    dsimp [R]
    rw [hR.2]
    rcases D12Complex.sphere_eq_infty_or_finite z with rfl | ⟨w, rfl⟩
    · change Real.arcsin (D12Complex.Chordal.chordal DiskSpec.sphereInfty DiskSpec.sphereInfty) < _
      rw [D12Complex.Chordal.chordal_infty.1, Real.arcsin_zero]
      positivity
    · have hw : w ≠ 0 := fun h => hx (h ▸ hb)
      change Real.arcsin (D12Complex.Chordal.chordal DiskSpec.sphereInfty (DiskSpec.sphereFinite w)) < _
      rw [Real.arcsin_lt_pi_div_two, (D12Complex.Chordal.chordal_infty.2 w).2]
      apply (div_lt_one (by positivity)).mpr
      have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      rw [Real.lt_sqrt (by norm_num)]
      nlinarith

private theorem point_on_spherical_segment {a b : S} {r : ℝ}
    (hr : 0 ≤ r) (hrb : r ≤ DiskSpec.sphericalDist a b) :
    ∃ x : S, DiskSpec.sphericalDist a x = r ∧ DiskSpec.sphericalDist x b = DiskSpec.sphericalDist a b - r := by
  obtain ⟨γ, h₀, h₁, hγ⟩ := sphericalGeodesic a b
  have hd := hr.trans hrb
  refine ⟨γ r, ?_, ?_⟩
  · rw [← h₀, hγ 0 ⟨le_rfl, hd⟩ r ⟨hr, hrb⟩, zero_sub, abs_neg, abs_of_nonneg hr]
  · nth_rw 1 [← h₁]
    rw [hγ r ⟨hr, hrb⟩ _ ⟨hd, le_rfl⟩, abs_of_nonpos (sub_nonpos.mpr hrb), neg_sub]

/-- The closed distance neighborhood of a nonempty closed set is uniformly
perfect at scales below the cutoff radius and the spherical diameter. -/
private theorem spherical_cutoff_perfect
    (m : MetricSpace S) (ht : m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace S))
    (hd : ∀ x y, @dist S m.toDist x y = DiskSpec.sphericalDist x y)
    (hc : @CompactSpace S m.toUniformSpace.toTopologicalSpace)
    {K : Set S} (hK : IsClosed K) (hne : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    CoverdefsSpec.IsUniformlyPerfect {{x : S | @infDist S m.toPseudoMetricSpace x K ≤ ε}} := by
  let : MetricSpace S := m.replaceTopology ht.symm
  have : CompactSpace S := Eq.mp (congrArg (@CompactSpace S) ht) hc
  refine ⟨1 / 4, min ε (Real.pi / 2), by norm_num, lt_min hε (by positivity),
    ?_⟩
  intro E hE
  obtain rfl := mem_singleton_iff.mp hE
  refine ⟨?_, ?_⟩
  · exact (isClosed_le (continuous_infDist_pt K) continuous_const).isCompact
  intro a ha r hr hr'
  change infDist a K ≤ ε at ha
  obtain ⟨k, hk, hdk⟩ := hK.isCompact.exists_infDist_eq_dist hne a
  rw [hd] at hdk
  have hrε := (lt_min_iff.mp hr').1
  by_cases hfar : r / 4 ≤ DiskSpec.sphericalDist a k
  · obtain ⟨b, hab, hbk⟩ := point_on_spherical_segment (by positivity) hfar
    refine ⟨b, ?_, by linarith, by linarith⟩
    change infDist b K ≤ ε
    have hb := infDist_le_dist_of_mem hk (x := b)
    rw [hd, hbk, ← hdk] at hb
    linarith
  · obtain ⟨k', hk', _⟩ := antipodal_center k
    obtain ⟨b, hkb, _⟩ := point_on_spherical_segment (a := k) (b := k')
      (show 0 ≤ r / 2 by positivity) (by rw [hk']; linarith [(lt_min_iff.mp hr').2])
    refine ⟨b, ?_, ?_, ?_⟩
    · change infDist b K ≤ ε
      have hb := infDist_le_dist_of_mem hk (x := b)
      rw [dist_comm, hd, hkb] at hb
      linarith
    · have ht := dist_triangle k a b
      simp only [hd, hkb] at ht
      rw [← hd, dist_comm a k, hd] at hfar
      linarith
    · have ht := dist_triangle a k b
      simp only [hd, hkb] at ht
      linarith

private theorem cutoff_boundary_vanishing {W : Set S} {c : S}
    (hthick : CoverdefsSpec.IsUniformlyThick {W}) (hc : c ∈ W) :
    HasBoundaryVanishingGreen W c := by
  have h := uniformlyThick_green hthick
  obtain ⟨_, _, _, _, _, _, hgreen⟩ := h.1
  have hW := (hgreen W rfl c hc).1
  have : LocallyConnectedSpace S := sphere_locallyConnected
  apply hasBoundaryVanishingGreen_of_tendsto_zero W c hW
  intro b hb
  have hb' : b ∈ frontier W := by
    have hba := (frontier_subset_closure hb)
    refine ⟨closure_mono (connectedComponentIn_subset _ _) hba, ?_⟩
    rw [hW.1.interior_eq]
    intro hbW
    have hbC : b ∈ connectedComponentIn W c := by
      by_contra hnot
      have ho := open_component_compl hW.1 (a := c)
      have hm := mem_closure_iff.mp hba _ ho ⟨hbW, hnot⟩
      obtain ⟨x, hx, hx'⟩ := hm
      exact hx.2 hx'
    exact hb.2 (hW.1.connectedComponentIn.interior_eq.symm ▸ hbC)
  exact (h.2.2.2.1 W rfl c hc b hb').mono_left nhdsWithin_le_nhds

/-- The common-pole Green sum of Section 4.3: the total multiplicity of the parameter maps bounds the Green
sum at their marked points for a common pole. -/
theorem commonPoleGreenSum : EnFluxSpec.commonPoleGreenSum_type := by
  classical
  intro ι inst V c y φ M ρ r hρ hρ₁ hr hr₁ hdom hc hy hφ havoid hdeg hmult him hdisj
  let t := (1 + r) / 2
  let C := (t + r) / (t - r) * Real.log (1 / ρ)
  by_cases hι : Nonempty ι
  swap
  · letI : IsEmpty ι := not_nonempty_iff.mp hι
    refine ⟨isEmptyElim, ?_⟩
    change ∑ i, sphereGreen (V i) c (y i) ≤ C * (M : ℝ)
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    have ht : 0 < t - r := by dsimp [t]; linarith
    exact mul_nonneg (mul_nonneg (div_nonneg (by dsimp [t]; linarith) ht.le)
      (Real.log_nonneg ((le_div_iff₀ hρ).mpr (by linarith)))) M.coe_nonneg
  have : Nonempty ι := hι
  let i₀ := Classical.choice hι
  let U : Set S := ⋃ i, V i
  have hU : IsOpen U := isOpen_iUnion fun i => (hdom i).1
  have hcU : c ∈ U := mem_iUnion.mpr ⟨i₀, hc i₀⟩
  have hconn : IsPreconnected U := isPreconnected_iUnion
    ⟨c, mem_iInter.mpr hc⟩ fun i => (hdom i).2.2
  have hyU (i : ι) : y i ∈ U := mem_iUnion.mpr ⟨i, hy i⟩
  have hyc (i : ι) : y i ≠ c := by
    obtain ⟨z, hz, he⟩ := him i
    rw [← he]
    exact havoid i (show z ∈ unitDisk from (ball_subset_ball hr₁.le) hz)
  have h₀ : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  obtain ⟨W₀, O₀, g, h₀W, h₀O, _, _, hgO, _, hg, hleft, hright⟩ :=
    Germs.local_inverse (hφ i₀) h₀ (hdeg i₀ 0 h₀)
  let O : Set S := O₀ ∩ g ⁻¹' (disk 0 ρ)
  have hg' := (Germs.holomorphic_iff (M := .sphere) (N := .plane) O₀ g).mp hgO
  have hgc : ContinuousOn g O₀ := fun z hz => (hg'.2 z hz).1.continuousWithinAt
  have hO : IsOpen O := hgc.isOpen_inter_preimage hg'.1 isOpen_ball
  have hOsub : O ⊆ Uᶜ := by
    intro p hp hpu
    exact disjoint_left.mp (hdisj i₀) ⟨g p, hp.2, hright hp.1⟩ hpu
  have hpO : φ i₀ 0 ∈ O := by
    refine ⟨h₀O, ?_⟩
    change g (φ i₀ 0) ∈ disk 0 ρ
    rw [hleft h₀W]
    exact mem_ball_self hρ
  obtain ⟨m, ht, hd, hcompact⟩ := sphericalMetric
  let : MetricSpace S := m.replaceTopology ht.symm
  have : CompactSpace S := Eq.mp (congrArg (@CompactSpace S) ht) hcompact
  let a := φ i₀ 0
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hO a hpO
  obtain ⟨b, hb, hfar⟩ := antipodal_center a
  let η := min (δ / 2) (Real.pi / 4)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηδ : η < δ := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨p, hap, _⟩ := point_on_spherical_segment (a := a) (b := b)
    (show 0 ≤ η / 2 by positivity) (by rw [hb]; dsimp [η]; linarith [min_le_right (δ / 2) (Real.pi / 4)])
  obtain ⟨q, haq, _⟩ := point_on_spherical_segment (a := a) (b := b)
    hη.le (by rw [hb]; dsimp [η]; linarith [min_le_right (δ / 2) (Real.pi / 4)])
  have inCompl {x : S} (hx : DiskSpec.sphericalDist a x < δ) : x ∈ Uᶜ :=
    hOsub (hball (by rw [mem_ball, dist_comm, hd]; exact hx))
  have haU : a ∈ Uᶜ := hOsub hpO
  have hpU : p ∈ Uᶜ := inCompl (by linarith)
  have hqU : q ∈ Uᶜ := inCompl (by linarith)
  have hap' : a ≠ p := by
    intro h
    rw [← hd, ← h, dist_self] at hap
    linarith
  have haq' : a ≠ q := by
    intro h
    rw [← hd, ← h, dist_self] at haq
    linarith
  have hpq' : p ≠ q := by
    intro h
    rw [h, haq] at hap
    linarith
  have hhyper : IsHyperbolic U :=
    isHyperbolic_of_omitsThree U hU ⟨a, haU, p, hpU, q, hqU, hap', haq', hpq'⟩
  have hballU : U ⊆ (ball a δ)ᶜ := fun z hz hz' => hOsub (hball hz') hz
  have hcompactBall : IsCompact ((ball a δ)ᶜ) := isOpen_ball.isClosed_compl.isCompact
  obtain ⟨x, hx, hxmax⟩ := hcompactBall.exists_isMaxOn ⟨c, hballU hcU⟩
    (continuous_id.dist (continuous_const (y := b))).continuousOn
  have hxa : x ≠ a := fun he => hx (he ▸ mem_ball_self hδ)
  have hxlt : dist x b < Real.pi / 2 := by
    rw [dist_comm, hd]
    exact hfar x hxa
  let R := (dist x b + Real.pi / 2) / 2
  have hGU : HasSphereGreen U c := by
    apply sphereGreenInDisk hU (a := b) (r := R)
    · dsimp [R]; linarith [dist_nonneg (x := x) (y := b), Real.pi_pos]
    · dsimp [R]; linarith
    · intro z hz
      change DiskSpec.sphericalDist b z < R
      rw [← hd, dist_comm]
      have hle : dist z b ≤ dist x b := hxmax (hballU hz)
      dsimp [R]
      linarith
    · exact hcU
  have hmono (i : ι) := sphereGreenMonotoneOfAmbient (hdom i).1 hhyper
    (fun z hz => mem_iUnion.mpr ⟨i, hz⟩) (hc i) hGU
  refine ⟨fun i => (hmono i).1, ?_⟩
  change ∑ i, sphereGreen (V i) c (y i) ≤ C * (M : ℝ)
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεanti : Antitone ε := fun i j hij => by
    dsimp [ε]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let W (n : ℕ) : Set S := {z | ε n < infDist z Uᶜ}
  have hWo (n : ℕ) : IsOpen (W n) := isOpen_lt continuous_const (continuous_infDist_pt _)
  have hWU (n : ℕ) : W n ⊆ U := by
    intro z hz
    by_contra hz'
    have hzero := infDist_zero_of_mem (show z ∈ Uᶜ from hz')
    exact (not_lt_of_ge (hε n).le) (hzero ▸ hz)
  have hWmono : Monotone W := fun i j hij z hz => (hεanti hij).trans_lt hz
  have hClosed : IsClosed Uᶜ := hU.isClosed_compl
  have hδpos (z : S) (hz : z ∈ U) : 0 < infDist z Uᶜ :=
    (hClosed.notMem_iff_infDist_pos ⟨a, haU⟩).mp (by simpa using hz)
  have hWex : (⋃ n, W n) = U := by
    refine subset_antisymm (iUnion_subset hWU) ?_
    intro z hz
    have hev : ∀ᶠ n in atTop, ε n < infDist z Uᶜ := hεlim (gt_mem_nhds (hδpos z hz))
    obtain ⟨n, hn⟩ := hev.exists
    exact mem_iUnion.mpr ⟨n, hn⟩
  have hthick (n : ℕ) : CoverdefsSpec.IsUniformlyThick {W n} := by
    apply (uniformlyThick_iff_uniformlyPerfect_complements
      (fun Z hZ => (mem_singleton_iff.mp hZ).symm ▸ hWo n) ?_).mpr
    · rw [image_singleton, show (W n)ᶜ = {z | infDist z Uᶜ ≤ ε n} from
        Set.ext fun z => by
          change (¬ ε n < infDist z Uᶜ) ↔ infDist z Uᶜ ≤ ε n
          exact not_lt]
      exact spherical_cutoff_perfect (m.replaceTopology ht.symm) rfl hd
        (Eq.mp (congrArg (@CompactSpace S) ht) hcompact) hU.isClosed_compl ⟨a, haU⟩ (hε n)
    · refine ⟨min (DiskSpec.sphericalDist a p) (min (DiskSpec.sphericalDist a q) (DiskSpec.sphericalDist p q)), ?_, ?_⟩
      · simp only [lt_min_iff, ← hd, dist_pos]
        exact ⟨hap', haq', hpq'⟩
      · intro Z hZ
        subst Z
        exact ⟨a, fun h => haU (hWU n h), p, fun h => hpU (hWU n h), q,
          fun h => hqU (hWU n h), min_le_left _ _,
          (min_le_right _ _).trans (min_le_left _ _),
          (min_le_right _ _).trans (min_le_right _ _)⟩
  have hex := (sphereGreenExhaustion (U := W) c hWmono hWo
    (hWex.symm ▸ hhyper) (hWex.symm ▸ hGU)).2.2
  rw [hWex, hconn.connectedComponentIn hcU] at hex
  have hsum := tendsto_finsetSum Finset.univ (fun i (_ : i ∈ Finset.univ) =>
    hex.tendsto_at (show y i ∈ U \ {c} from ⟨hyU i, hyc i⟩))
  have hbound : ∀ᶠ n in atTop, ∑ i, sphereGreen (W n) c (y i) ≤ C * (M : ℝ) := by
    filter_upwards [hεlim (gt_mem_nhds (hδpos c hcU))] with n hn
    exact green_sum_of_boundary_vanishing (W n) c y φ M ρ r hρ hρ₁ hr hr₁
      (cutoff_boundary_vanishing (hthick n) hn) hφ havoid hdeg hmult him
      (fun i => (hdisj i).mono_right (hWU n))
  exact (Finset.sum_le_sum fun i _ => (hmono i).2 (y i)).trans (le_of_tendsto hsum hbound)

end YeChenII
