import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.ChargeRegular
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Superlevels
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.GreenFormula
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex
import Mathlib.Analysis.Calculus.DerivativeTest
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch14.SubharmonicDefinition

noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff ENNReal Topology
open D12Complex (SphereCoordinate sphereCoordinate coordinateLaplacian)
open P202Specs.PlanarRegionTopology (ParameterCircle)

namespace YeChenII

open ChargeRegularSpec

open private coordinate_inverse_continuous coordinate_continuousAt coordinate_open from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic

private theorem flux_loop_measurable (γ : C(ParameterCircle, S)) :
    Measurable (fun s : ℝ => γ (s : ParameterCircle)) :=
  (γ.continuous.comp (AddCircle.continuous_mk' (1 : ℝ))).measurable

private theorem flux_supported {n : ℕ} (G : S → ℝ)
    (γ : Fin n → C(ParameterCircle, S)) {K : Set S} (hK : IsClosed K)
    (hγ : ∀ i, range (γ i) ⊆ K) : boundaryFluxMeasure G γ Kᶜ = 0 := by
  classical
  rw [boundaryFluxMeasure, Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [Measure.map_apply (flux_loop_measurable (γ i)) hK.isOpen_compl.measurableSet]
  have hempty : (fun s : ℝ => γ i (s : ParameterCircle)) ⁻¹' Kᶜ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro s hs
    exact hs (hγ i ⟨(s : ParameterCircle), rfl⟩)
  rw [hempty, measure_empty]

private theorem fluxDensity_nonneg (G : S → ℝ) (γ : C(ParameterCircle, S)) (s : ℝ) :
    0 ≤ fluxDensity G γ s := by
  unfold fluxDensity
  positivity

private theorem regular_fluxDensity_pos {U : Set S} {x : S} {t : ℝ}
    (hU : HasBoundaryVanishingGreen U x) (ht : 0 < t)
    (hreg : t ∉ greenCriticalHeights U x) {γ : C(ParameterCircle, S)}
    (hγ : SuperlevelsSpec.SmoothRegularSphereLoop γ)
    (hγK : range γ ⊆ frontier (greenSuperlevel U x t)) (s : ℝ) :
    0 < fluxDensity (sphereGreen U x) γ s := by
  classical
  let p := γ (s : ParameterCircle)
  let c : SphereCoordinate := if p = sphereInfty then .reciprocal else .finite
  have hp : p ∈ (sphereCoordinate c).source := by
    dsimp only [c]
    split
    · rename_i he
      change p ≠ sphereFinite 0
      rw [he]
      exact OnePoint.infty_ne_coe 0
    · assumption
  have hlevel := hγK (show p ∈ range γ from ⟨_, rfl⟩)
  rw [greenRegularSuperlevel_frontier_eq hU ht hreg] at hlevel
  have hD : fderiv ℝ (sphereGreen U x ∘ (sphereCoordinate c).symm)
      (sphereCoordinate c p) ≠ 0 :=
    fun hzero => hreg ⟨p, hlevel.1, hlevel.2, c, hp, hzero⟩
  have hspeed := (hγ.2 c s hp).2
  change 0 < ‖fderiv ℝ (sphereGreen U x ∘ (sphereCoordinate c).symm)
      (sphereCoordinate c p)‖ *
      ‖deriv (fun r : ℝ => sphereCoordinate c (γ (r : ParameterCircle))) s‖ / (2 * Real.pi)
  exact div_pos (mul_pos (norm_pos_iff.mpr hD) (norm_pos_iff.mpr hspeed))
    (mul_pos (by norm_num) Real.pi_pos)

/-- The global local-integrability condition in `HasSphereCharge` follows
from the interior logarithmic normalization and continuity away from the pole. -/
theorem greenAboveHeight_locallyIntegrable {U : Set S} {x : S} {t : ℝ}
    (hU : HasBoundaryVanishingGreen U x) (ht : 0 < t) (c : SphereCoordinate) :
    LocallyIntegrableOn (greenAboveHeight U x t ∘ (sphereCoordinate c).symm)
      (sphereChartRegion c univ) planeArea := by
  classical
  obtain ⟨hV, heq, _⟩ := greenSuperlevel_kernel U x t hU ht
  let e := sphereCoordinate c
  let v := greenAboveHeight U x t ∘ e.symm
  let A := sphereChartRegion c (greenSuperlevel U x t)
  let B := sphereChartRegion c ({x}ᶜ)
  have hAl : LocallyIntegrableOn v A planeArea := by
    have hL := Harmonic.sphereGreenLaplacian _ _ hV.1 c
    rw [heq] at hL
    by_cases hcs : x ∈ e.source
    · rw [ite_eq_left hcs] at hL
      exact hL.1
    · rw [ite_eq_right hcs] at hL
      exact hL.1
  have hBl : LocallyIntegrableOn v B planeArea := by
    change LocallyIntegrableOn v B (volume : Measure ℂ)
    apply ContinuousOn.locallyIntegrableOn _ (Harmonic.chartRegionOpen _
      isClosed_singleton.isOpen_compl c).measurableSet
    have hh := hV.2
    change ContinuousOn (GreenSpec.sphereGreen (EnergySpec.greenSuperlevel U x t) x) ({x}ᶜ) at hh
    rw [heq] at hh
    exact hh.comp (coordinate_inverse_continuous c).continuousOn (fun _ hz => hz.2)
  intro z hz
  by_cases hzx : e.symm z = x
  · have hzA : z ∈ A := ⟨hz.1, hzx ▸ (greenSuperlevel_domain U x t hU ht).1⟩
    have hAo : IsOpen A := Harmonic.chartRegionOpen _ hV.1.1 c
    exact (hAl z hzA).filter_mono (by rw [hAo.nhdsWithin_eq hzA]; exact nhdsWithin_le_nhds)
  · have hzB : z ∈ B := ⟨hz.1, hzx⟩
    have hBo : IsOpen B := Harmonic.chartRegionOpen _ isClosed_singleton.isOpen_compl c
    exact (hBl z hzB).filter_mono (by rw [hBo.nhdsWithin_eq hzB]; exact nhdsWithin_le_nhds)

open private laplacian_zero_off_support from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic
open private mem_superlevel_off_pole from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Superlevels

private theorem greenAboveHeight_eq_zero_of_not_mem {U : Set S} {x p : S} {t : ℝ}
    (hU : HasBoundaryVanishingGreen U x) (ht : 0 < t)
    (hp : p ∉ greenSuperlevel U x t) : greenAboveHeight U x t p = 0 := by
  have hne : p ≠ x := fun he => hp (he.symm ▸ (greenSuperlevel_domain U x t hU ht).1)
  have hle := le_of_not_gt (hp ∘ (mem_superlevel_off_pole ht.le hne).mpr)
  exact max_eq_right (sub_nonpos.mpr hle)

/-- For tests supported in the open superlevel, the entire weak charge is
the pole term. The new contribution can only be on the frontier. -/
theorem greenAboveHeight_interior_charge {U : Set S} {x : S} {t : ℝ}
    (hU : HasBoundaryVanishingGreen U x) (ht : 0 < t) (c : SphereCoordinate)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ sphereChartRegion c (greenSuperlevel U x t)) :
    -(∫ z, greenAboveHeight U x t ((sphereCoordinate c).symm z) *
      coordinateLaplacian φ z ∂planeArea) / (2 * Real.pi) = sphereChartTest c φ x := by
  classical
  obtain ⟨hV, heq, _⟩ := greenSuperlevel_kernel U x t hU ht
  let A := sphereChartRegion c (greenSuperlevel U x t)
  have hL := Harmonic.sphereGreenLaplacian _ _ hV.1 c
  rw [heq] at hL
  have hrestrict : (∫ z in A, greenAboveHeight U x t ((sphereCoordinate c).symm z) *
      coordinateLaplacian φ z ∂planeArea) =
      ∫ z, greenAboveHeight U x t ((sphereCoordinate c).symm z) *
      coordinateLaplacian φ z ∂planeArea := by
    rw [← integral_indicator (Harmonic.chartRegionOpen _ hV.1.1 c).measurableSet]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ A
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz _, laplacian_zero_off_support hφ (fun hw => hz (hs hw)),
        mul_zero]
  by_cases hcx : x ∈ (sphereCoordinate c).source
  · rw [ite_eq_left hcx] at hL
    have htest := hL.2 φ hφ hk hs
    change -(∫ z in A, greenAboveHeight U x t ((sphereCoordinate c).symm z) *
      coordinateLaplacian φ z ∂planeArea) =
      (if (sphereCoordinate c) x ∈ A then 2 * Real.pi * φ ((sphereCoordinate c) x) else 0) at htest
    rw [hrestrict, ite_eq_left (show (sphereCoordinate c) x ∈ A from
      ⟨(sphereCoordinate c).map_source hcx, by
        change (sphereCoordinate c).symm (sphereCoordinate c x) ∈ greenSuperlevel U x t
        rw [(sphereCoordinate c).left_inv hcx]
        exact (greenSuperlevel_domain U x t hU ht).1⟩)] at htest
    change _ = (sphereCoordinate c).source.indicator (φ ∘ sphereCoordinate c) x
    rw [htest, indicator_of_mem hcx _, Function.comp_apply]
    field_simp [Real.pi_ne_zero]
  · rw [ite_eq_right hcx] at hL
    have htest := hL.2 φ hφ hk hs
    change -(∫ z in A, greenAboveHeight U x t ((sphereCoordinate c).symm z) *
      coordinateLaplacian φ z ∂planeArea) = 0 at htest
    rw [hrestrict] at htest
    change _ = (sphereCoordinate c).source.indicator (φ ∘ sphereCoordinate c) x
    rw [htest, indicator_of_notMem hcx _, zero_div]

private theorem integrable_sphereChartTest (c : SphereCoordinate) (μ : Measure S)
    [IsFiniteMeasure μ] {φ : ℂ → ℝ} (hφ : Continuous φ) (hk : HasCompactSupport φ) :
    Integrable (sphereChartTest c φ) μ := by
  classical
  let e := sphereCoordinate c
  have hcont : ContinuousOn (φ ∘ e) e.source :=
    hφ.comp_continuousOn (fun _ hp => (coordinate_continuousAt c _ hp).continuousWithinAt)
  have hm : Measurable (sphereChartTest c φ) :=
    hcont.measurable_piecewise continuousOn_const (coordinate_open c).measurableSet
  obtain ⟨b, hb⟩ := hφ.norm.bddAbove_range_of_hasCompactSupport (hk.comp_left norm_zero)
  apply (integrable_const b).mono' hm.aestronglyMeasurable
  filter_upwards with p
  change ‖e.source.indicator (φ ∘ e) p‖ ≤ b
  by_cases hp : p ∈ e.source
  · rw [indicator_of_mem hp]
    exact hb (mem_range_self _)
  · rw [indicator_of_notMem hp, norm_zero]
    exact (norm_nonneg (φ 0)).trans (hb (mem_range_self 0))

/-- Smooth chart tests whose Laplacian is nonnegative on the superlevel
satisfy the submean comparison as a consequence of the charge equation. -/
theorem greenSubmean_smoothTest {U : Set S} {x : S} {t : ℝ} {μ : Measure S}
    (hU : HasBoundaryVanishingGreen U x) (ht : 0 < t)
    (hμ : IsGreenHarmonicMeasure U x t μ) (c : SphereCoordinate)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hΔ : ∀ z ∈ sphereChartRegion c (greenSuperlevel U x t),
      0 ≤ coordinateLaplacian φ z) :
    sphereChartTest c φ x ≤ ∫ p, sphereChartTest c φ p ∂μ := by
  obtain ⟨hprob, _, hcharge⟩ := hμ
  let := hprob
  have hs : tsupport φ ⊆ sphereChartRegion c (univ : Set S) := by
    cases c <;> simp [GreenSpec.sphereChartRegion, sphereCoordinate, D12Complex.finiteChart,
      D12Complex.infinityChart]
  have hid := (hcharge.2 c).2 φ hφ hk hs
  have jint (ρ : Measure S) [IsFiniteMeasure ρ] :
      ρ.toSignedMeasure.Integrable (sphereChartTest c φ) := by
    change Integrable _ ρ.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact integrable_sphereChartTest c ρ hφ.continuous hk
  rw [VectorMeasure.integral_sub_vectorMeasure (jint (Measure.dirac x)) (jint μ),
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure,
    integral_dirac] at hid
  have hpos : 0 ≤ ∫ z in sphereChartRegion c (univ : Set S),
      greenAboveHeight U x t ((sphereCoordinate c).symm z) * coordinateLaplacian φ z ∂planeArea := by
    apply setIntegral_nonneg (Harmonic.chartRegionOpen _ isOpen_univ c).measurableSet
    intro z hz
    by_cases hp : (sphereCoordinate c).symm z ∈ greenSuperlevel U x t
    · exact mul_nonneg (le_max_right _ _) (hΔ z ⟨hz.1, hp⟩)
    · simp [greenAboveHeight_eq_zero_of_not_mem hU ht hp]
  have hle : -(∫ z in sphereChartRegion c (univ : Set S),
      greenAboveHeight U x t ((sphereCoordinate c).symm z) * coordinateLaplacian φ z ∂planeArea) /
        (2 * Real.pi) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos) (by positivity)
  exact sub_nonpos.mp (hid ▸ hle)

/-- The boundary loops determine a flux measure carried by the regular level,
with strictly positive density on every loop. -/
theorem greenRegularBoundaryFlux {U : Set S} {x : S} {t : ℝ}
    (hU : HasBoundaryVanishingGreen U x) (ht : 0 < t)
    (hreg : t ∉ greenCriticalHeights U x) :
    ∃ (n : ℕ) (γ : Fin n → C(ParameterCircle, S)),
      (∀ i, SuperlevelsSpec.SmoothRegularSphereLoop (γ i)) ∧
      Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
      frontier (greenSuperlevel U x t) = ⋃ i, range (γ i) ∧
      boundaryFluxMeasure (sphereGreen U x) γ (frontier (greenSuperlevel U x t))ᶜ = 0 ∧
      ∀ i s, 0 < fluxDensity (sphereGreen U x) (γ i) s := by
  obtain ⟨_, n, γ, hγ, hdisj, heq⟩ := greenRegularSuperlevel_frontier U x t hU ht hreg
  have hsub (i : Fin n) : range (γ i) ⊆ frontier (greenSuperlevel U x t) :=
    fun _ hp => heq.symm ▸ mem_iUnion_of_mem i hp
  exact ⟨n, γ, hγ, hdisj, heq, flux_supported _ _ isClosed_frontier hsub,
    fun i => regular_fluxDensity_pos hU ht hreg (hγ i) (hsub i)⟩

/-- Tests with support in the exterior give zero charge. -/
theorem greenAboveHeight_exterior_charge {U : Set S} {x : S} {t : ℝ}
    (hU : HasBoundaryVanishingGreen U x) (ht : 0 < t) (c : SphereCoordinate)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ sphereChartRegion c (closure (greenSuperlevel U x t))ᶜ) :
    ∫ z, greenAboveHeight U x t ((sphereCoordinate c).symm z) *
      coordinateLaplacian φ z ∂planeArea = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with z
  change greenAboveHeight U x t ((sphereCoordinate c).symm z) * coordinateLaplacian φ z = 0
  by_cases hz : z ∈ tsupport φ
  · rw [greenAboveHeight_eq_zero_of_not_mem hU ht (fun hp => (hs hz).2 (subset_closure hp)),
      zero_mul]
  · rw [laplacian_zero_off_support hφ hz, mul_zero]

open private superlevel_closure_bound pole_mem_superlevel from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Superlevels

/-- A strictly higher positive closed superlevel lies in the lower open
superlevel, even at a critical lower height or at height zero. -/
theorem closure_greenSuperlevel_subset {U : Set S} {x : S} {s t : ℝ}
    (hU : HasBoundaryVanishingGreen U x) (hs : 0 ≤ s) (hst : s < t) :
    closure (greenSuperlevel U x t) ⊆ greenSuperlevel U x s := by
  intro p hp
  by_cases hpx : p = x
  · subst p
    exact pole_mem_superlevel hU.1 s
  · exact (mem_superlevel_off_pole hs hpx).mpr
      (hst.trans_le (superlevel_closure_bound hU (hs.trans hst.le) hp hpx))

section PlanarGreen

open P202Specs.PlanarRegionTopology P202Specs.ChartRegionStokes
open GreenFormulaSpec (GreenRegionData coordinates divergence outwardFlux)

open private frame_decompose coordinates_frame_zero coordinates_frame_one from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.GreenFormula
open private laplacian_directional directional directional_smooth from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic

private def coordinateGradient (u : Plane → ℝ) (x : Plane) : Plane :=
  fderiv ℝ u x (coordinateFrame 0) • coordinateFrame 0 +
    fderiv ℝ u x (coordinateFrame 1) • coordinateFrame 1

private theorem coordinateGradient_component (u : Plane → ℝ) (x : Plane) (i : Fin 2) :
    coordinateGradient u x i = fderiv ℝ u x (coordinateFrame i) := by
  fin_cases i <;> simp [coordinateGradient, coordinateFrame]

private theorem coordinateGradient_regular {u : Plane → ℝ} {O : Set Plane}
    (hO : IsOpen O) (hu : ContDiffOn ℝ 2 u O) :
    ContDiffOn ℝ 1 (coordinateGradient u) O := by
  have hf : ContDiffOn ℝ 1 (fderiv ℝ u) O :=
    hu.fderiv_of_isOpen hO (by norm_num)
  exact ((hf.clm_apply contDiffOn_const).smul contDiffOn_const).add
    ((hf.clm_apply contDiffOn_const).smul contDiffOn_const)

private theorem gradient_cross (u v : Plane → ℝ) (x : Plane) :
    fderiv ℝ u x (coordinateGradient v x) =
      fderiv ℝ v x (coordinateGradient u x) := by
  simp only [coordinateGradient, map_add, map_smul, smul_eq_mul]
  ring

private theorem divergence_coordinateGradient {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : Plane) :
    divergence (coordinateGradient (f ∘ coordinates)) x =
      coordinateLaplacian f (coordinates x) := by
  let u : Plane → ℝ := f ∘ coordinates
  have hregular : ContDiffOn ℝ 1 (coordinateGradient u) univ :=
    coordinateGradient_regular isOpen_univ
      (((hf.comp coordinates.contDiff).of_le (by simp)).contDiffOn)
  have hD : DifferentiableAt ℝ (coordinateGradient u) x :=
    (hregular.contDiffAt (univ_mem)).differentiableAt one_ne_zero
  have hproj (i : Fin 2) : fderiv ℝ (fun y => coordinateGradient u y i) x =
      (PiLp.proj 2 (𝕜 := ℝ) (β := fun _ : Fin 2 => ℝ) i).comp
        (fderiv ℝ (coordinateGradient u) x) :=
    ((PiLp.proj 2 (𝕜 := ℝ) (β := fun _ : Fin 2 => ℝ) i).hasFDerivAt.comp x
      hD.hasFDerivAt).fderiv
  have he (y : Plane) : fderiv ℝ (coordinates : Plane → ℂ) y =
      coordinates.toContinuousLinearMap :=
    coordinates.toContinuousLinearMap.hasFDerivAt.fderiv
  have hcomp (v : Plane) (y : Plane) :
      fderiv ℝ u y v = fderiv ℝ f (coordinates y) (coordinates v) := by
    change fderiv ℝ (f ∘ coordinates) y v = _
    rw [fderiv_comp y ((hf.differentiable (by simp)) _) coordinates.differentiableAt,
      he]
    rfl
  have hstep (i : Fin 2) :
      fderiv ℝ (coordinateGradient u) x (coordinateFrame i) i =
      fderiv ℝ (directional (coordinates (coordinateFrame i)) f) (coordinates x)
        (coordinates (coordinateFrame i)) := by
    have hpoint := congrArg (fun L : Plane →L[ℝ] ℝ => L (coordinateFrame i)) (hproj i)
    change _ = (fderiv ℝ (coordinateGradient u) x (coordinateFrame i)) i at hpoint
    rw [← hpoint]
    simp_rw [coordinateGradient_component, hcomp]
    change fderiv ℝ ((directional (coordinates (coordinateFrame i)) f) ∘ coordinates)
      x (coordinateFrame i) = _
    rw [fderiv_comp x ((directional_smooth hf).differentiable (by simp) _)
      coordinates.differentiableAt, he]
    rfl
  change fderiv ℝ (coordinateGradient u) x (coordinateFrame 0) 0 +
    fderiv ℝ (coordinateGradient u) x (coordinateFrame 1) 1 = _
  rw [hstep 0, hstep 1, coordinates_frame_zero, coordinates_frame_one,
    laplacian_directional hf]
  rfl

/-- Green's second identity on the regular Jordan region interface, with
the Euclidean coordinate Laplacian and the induced boundary signs. -/
theorem greenSecondIdentity_regularRegion (D : GreenRegionData) :
    ∃ (h : P202Specs.PlanarRegionTopology.LocallyOneSided D.domain)
      (s : Fin D.boundaryCount → ℝ),
      IsInducedBoundaryOrientation (D.toPlanarRegion h) s ∧
      ∀ (u v : ℂ → ℝ), ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
        (∫ x in D.domain, u (coordinates x) * coordinateLaplacian v (coordinates x) -
          v (coordinates x) * coordinateLaplacian u (coordinates x)) =
        ∑ j, s j * ((∫ t in (0 : ℝ)..1,
          u (coordinates (realLift (D.curve j).parametrization t)) *
            outwardFlux (coordinateGradient (v ∘ coordinates)) (D.curve j) t) -
          (∫ t in (0 : ℝ)..1,
          v (coordinates (realLift (D.curve j).parametrization t)) *
            outwardFlux (coordinateGradient (u ∘ coordinates)) (D.curve j) t)) := by
  obtain ⟨h, s, hs, _, hGreen, _⟩ := greenRegularBoundary D
  refine ⟨h, s, hs, ?_⟩
  intro u v hu hv
  let f : Plane → ℝ := u ∘ coordinates
  let g : Plane → ℝ := v ∘ coordinates
  have hf : ContDiffOn ℝ 1 f univ := ((hu.comp coordinates.contDiff).of_le (by simp)).contDiffOn
  have hg : ContDiffOn ℝ 1 g univ := ((hv.comp coordinates.contDiff).of_le (by simp)).contDiffOn
  have hF := coordinateGradient_regular isOpen_univ
    (((hu.comp coordinates.contDiff).of_le (by simp)).contDiffOn)
  have hG := coordinateGradient_regular isOpen_univ
    (((hv.comp coordinates.contDiff).of_le (by simp)).contDiffOn)
  have h₁ := hGreen univ f (coordinateGradient g) isOpen_univ (subset_univ _) hf hG
  have h₂ := hGreen univ g (coordinateGradient f) isOpen_univ (subset_univ _) hg hF
  have hi {a b : Plane → ℝ} (ha : ContDiffOn ℝ 1 a univ)
      (hb : ContDiffOn ℝ 1 (coordinateGradient b) univ) :
      IntegrableOn (fun x => a x * divergence (coordinateGradient b) x +
        fderiv ℝ a x (coordinateGradient b x)) D.domain := by
    have hca := ha.continuousOn_fderiv_of_isOpen isOpen_univ (by simp)
    have hcb := hb.continuousOn_fderiv_of_isOpen isOpen_univ (by simp)
    have hcontinuous : ContinuousOn (fun x => divergence (coordinateGradient b) x) univ :=
      ((PiLp.proj 2 (𝕜 := ℝ) (β := fun _ : Fin 2 => ℝ) 0).continuous.comp_continuousOn
        (hcb.clm_apply continuousOn_const)).add
      ((PiLp.proj 2 (𝕜 := ℝ) (β := fun _ : Fin 2 => ℝ) 1).continuous.comp_continuousOn
        (hcb.clm_apply continuousOn_const))
    exact (((ha.continuousOn.mul hcontinuous).add (hca.clm_apply hb.continuousOn)).mono
      (subset_univ _)).integrableOn_compact D.bounded_domain.isCompact_closure |>.mono_set
        subset_closure
  calc
    _ = ∫ x in D.domain, (f x * divergence (coordinateGradient g) x +
        fderiv ℝ f x (coordinateGradient g x)) -
      (g x * divergence (coordinateGradient f) x +
        fderiv ℝ g x (coordinateGradient f x)) := by
      apply setIntegral_congr_fun D.open_domain.measurableSet
      intro x _
      dsimp only [f, g]
      rw [divergence_coordinateGradient hv, divergence_coordinateGradient hu, gradient_cross]
      simp only [Function.comp_apply]
      ring
    _ = _ := by
      rw [integral_sub (hi hf hG) (hi hg hF), h₁, h₂, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_sub]
      rfl

private theorem fderiv_frame_sum (u : Plane → ℝ) (x v : Plane) :
    fderiv ℝ u x v = coordinateGradient u x 0 * v 0 + coordinateGradient u x 1 * v 1 := by
  have he := congrArg (fderiv ℝ u x) (frame_decompose v)
  simp only [map_add, map_smul, smul_eq_mul] at he
  rw [he, coordinateGradient_component, coordinateGradient_component]
  ring

private theorem coordinateGradient_norm (u : Plane → ℝ) (x : Plane) :
    ‖coordinateGradient u x‖ = ‖fderiv ℝ u x‖ := by
  have he : (InnerProductSpace.toDual ℝ Plane) (coordinateGradient u x) = fderiv ℝ u x := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply, fderiv_frame_sum, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp [mul_comm]
  rw [← he, LinearIsometryEquiv.norm_map]

/-- At a regular boundary with the region to the left, the outward flux
of an inward-increasing defining function is minus gradient norm times speed. -/
theorem outwardFlux_eq_neg_norm_mul_speed (A : Set Plane) (c : RegularJordanCurve)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (hleft : HasSideOnLeft A c s)
    (u : Plane → ℝ) (b t : ℝ) (ht : (t : ParameterCircle) ∉ c.joins)
    (hu : DifferentiableAt ℝ u (realLift c.parametrization t))
    (hboundary : ∀ r : ℝ, u (realLift c.parametrization r) = b)
    (hbulk : ∀ q ∈ A, b ≤ u q) :
    s * outwardFlux (coordinateGradient u) c t =
      -(‖fderiv ℝ u (realLift c.parametrization t)‖ *
        ‖deriv (realLift c.parametrization) t‖) := by
  let p := realLift c.parametrization t
  let v := deriv (realLift c.parametrization) t
  let g := coordinateGradient u p
  let w := s • quarterTurn v
  have hc := ((c.smooth_off_joins t ht).differentiableAt (by simp)).hasDerivAt
  have hv : fderiv ℝ u p v = 0 := by
    have h := hu.hasFDerivAt.comp_hasDerivAt t hc
    rw [show u ∘ realLift c.parametrization = fun _ => b from funext hboundary] at h
    exact h.unique (hasDerivAt_const t b)
  have hw : 0 ≤ fderiv ℝ u p w := by
    let k : ℝ → Plane := fun r => p + r • w
    have hd : HasDerivAt k w 0 := by
      simpa [k] using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p)
    have hh : HasDerivAt (u ∘ k) (fderiv ℝ u p w) 0 := by
      have hd' : HasFDerivAt u (fderiv ℝ u p) (k 0) := by simpa [k] using hu.hasFDerivAt
      exact hd'.comp_hasDerivAt 0 hd
    obtain ⟨ε, hε, hinside⟩ := hleft t ht
    apply ge_of_tendsto hh.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds hε).filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)] with r hr hrε
    have hm : k r ∈ A := hinside r hr hrε
    have hp : (u ∘ k) 0 = b := by simpa [k, p] using hboundary t
    simpa only [zero_add, hp, smul_eq_mul, Function.comp_apply] using
      mul_nonneg (inv_nonneg.mpr hr.le) (sub_nonneg.mpr (hbulk _ hm))
  have hw' : fderiv ℝ u p w = s * (-(g 0 * v 1) + g 1 * v 0) := by
    rw [fderiv_frame_sum]
    simp [w, quarterTurn, mul_add]
    ring
  have htangent : g 0 * v 0 + g 1 * v 1 = 0 := (fderiv_frame_sum u p v).symm.trans hv
  have hgsq : ‖g‖ ^ 2 = (g 0) ^ 2 + (g 1) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  have hvsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  have habs : (fderiv ℝ u p w) ^ 2 = (‖g‖ * ‖v‖) ^ 2 := by
    rw [hw', mul_pow, mul_pow, hgsq, hvsq,
      show s ^ 2 = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul]
    nlinarith [congrArg (fun r : ℝ => r ^ 2) htangent]
  have heq : fderiv ℝ u p w = ‖g‖ * ‖v‖ :=
    (sq_eq_sq₀ hw (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp habs
  change s * (g 0 * v 1 - g 1 * v 0) = -(‖fderiv ℝ u p‖ * ‖v‖)
  rw [← coordinateGradient_norm, ← show ‖g‖ = ‖coordinateGradient u p‖ from rfl,
    ← heq, hw']
  ring

/-- The zero-boundary case of Green's second identity gives the unsigned
normal density for any nonnegative smooth defining function. -/
theorem greenIdentity_boundaryDensity (D : GreenRegionData)
    (hjoins : ∀ j, (D.curve j).joins = ∅)
    {u φ : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ)
    (hboundary : ∀ z ∈ frontier D.domain, u (coordinates z) = 0)
    (hpos : ∀ z ∈ D.domain, 0 ≤ u (coordinates z)) :
    (∫ z in D.domain, u (coordinates z) * coordinateLaplacian φ (coordinates z) -
      φ (coordinates z) * coordinateLaplacian u (coordinates z)) =
    ∑ j, ∫ t in (0 : ℝ)..1,
      φ (coordinates (realLift (D.curve j).parametrization t)) *
        (‖fderiv ℝ (u ∘ coordinates) (realLift (D.curve j).parametrization t)‖ *
          ‖deriv (realLift (D.curve j).parametrization) t‖) := by
  obtain ⟨_, s, hs, hG⟩ := greenSecondIdentity_regularRegion D
  rw [hG u φ hu hφ]
  apply Finset.sum_congr rfl
  intro j _
  have hbd (t : ℝ) : u (coordinates (realLift (D.curve j).parametrization t)) = 0 := by
    apply hboundary
    rw [D.frontier_eq]
    exact mem_iUnion_of_mem j ⟨(t : ParameterCircle), rfl⟩
  have hf : ContDiff ℝ ∞ (u ∘ coordinates) := hu.comp coordinates.contDiff
  simp_rw [hbd, zero_mul, intervalIntegral.integral_zero, zero_sub, mul_neg,
    ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  have hflux := outwardFlux_eq_neg_norm_mul_speed D.domain (D.curve j) (s j)
    (hs j).1 (hs j).2 (u ∘ coordinates) 0 t (by rw [hjoins]; simp)
    (hf.differentiable (by simp) _) hbd hpos
  change -(s j * (φ (coordinates (realLift (D.curve j).parametrization t)) *
      outwardFlux (coordinateGradient (u ∘ coordinates)) (D.curve j) t)) = _
  rw [show -(s j * (φ (coordinates (realLift (D.curve j).parametrization t)) *
      outwardFlux (coordinateGradient (u ∘ coordinates)) (D.curve j) t)) =
      -(φ (coordinates (realLift (D.curve j).parametrization t)) *
        (s j * outwardFlux (coordinateGradient (u ∘ coordinates)) (D.curve j) t)) by ring,
    hflux, mul_neg, neg_neg]

end PlanarGreen

/-- Uniform approximation on the closed superlevel transfers the smooth
comparison to the boundary data. -/
theorem greenSubmean_of_uniformSmoothTests {U : Set S} {x : S} {t : ℝ} {μ : Measure S}
    (hU : HasBoundaryVanishingGreen U x) (ht : 0 < t)
    (hμ : IsGreenHarmonicMeasure U x t μ)
    {h : S → ℝ} (hh : Integrable h μ)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (c : SphereCoordinate) (φ : ℂ → ℝ),
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ z ∈ sphereChartRegion c (greenSuperlevel U x t), 0 ≤ coordinateLaplacian φ z) ∧
      ∀ p ∈ closure (greenSuperlevel U x t), |sphereChartTest c φ p - h p| ≤ ε) :
    h x ≤ ∫ p, h p ∂μ := by
  obtain ⟨hprob, hsupport, hcharge⟩ := hμ
  let := hprob
  have ha : ∀ᵐ p ∂μ, p ∈ frontier (greenSuperlevel U x t) := by
    rw [ae_iff]
    exact hsupport
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨c, φ, hφ, hk, hΔ, he⟩ := happrox (ε / 2) (half_pos hε)
  have h₁ : h x ≤ sphereChartTest c φ x + ε / 2 := by
    have hm := he x (subset_closure (greenSuperlevel_domain U x t hU ht).1)
    linarith [(abs_le.mp hm).1]
  have h₂ := greenSubmean_smoothTest hU ht ⟨hprob, hsupport, hcharge⟩ c hφ hk hΔ
  have h₃ : (∫ p, sphereChartTest c φ p ∂μ) ≤ ∫ p, (h p + ε / 2) ∂μ := by
    apply integral_mono_ae (integrable_sphereChartTest c μ hφ.continuous hk)
      (hh.add (integrable_const (ε / 2)))
    filter_upwards [ha] with p hp
    have hm := he p (frontier_subset_closure hp)
    change sphereChartTest c φ p ≤ h p + ε / 2
    linarith [(abs_le.mp hm).2]
  rw [integral_add hh (integrable_const (ε / 2)), integral_const, probReal_univ, one_smul] at h₃
  linarith

section PlanarLocalization

open P202Specs.PlanarRegionTopology P202Specs.ChartRegionStokes
open GreenFormulaSpec (GreenRegionData coordinates)

open private coordinates_preserve_volume from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.GreenFormula
open private laplacian_congr_nhds laplacian_directional directional directional_smooth from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic

private theorem smooth_near_compact {O K A : Set ℂ} {u : ℂ → ℝ}
    (hO : IsOpen O) (hK : IsCompact K) (hsub : K ⊆ O) (hu : ContDiffOn ℝ ∞ u O)
    (hpos : ∀ z ∈ A ∩ O, 0 ≤ u z) :
    ∃ v : ℂ → ℝ, ContDiff ℝ ∞ v ∧
      (∀ z ∈ K, v =ᶠ[𝓝 z] u) ∧ ∀ z ∈ A, 0 ≤ v z := by
  obtain ⟨χ, hχ, _, hs, h01, V, hV, hKV, he⟩ := Mollify.exists_cutoff hK hO hsub
  refine ⟨fun z => χ z * u z, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport χ
    · exact hχ.contDiffAt.mul (hu.contDiffAt (hO.mem_nhds (hs hz)))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  · intro z hz
    filter_upwards [hV.mem_nhds (hKV hz)] with y hy
    rw [he hy, Pi.one_apply, one_mul]
  · intro z hz
    by_cases hzO : z ∈ O
    · exact mul_nonneg (h01 z).1 (hpos z ⟨hz, hzO⟩)
    · simp [image_eq_zero_of_notMem_tsupport (fun h => hzO (hs h))]

/-- Green's identity for a test vanishing near the pole. The defining
function only needs to be smooth where the test reaches the closed region
and along the boundary. -/
theorem greenIdentity_awayFromPole (D : GreenRegionData)
    (hjoins : ∀ j, (D.curve j).joins = ∅) {O : Set ℂ} {u φ : ℂ → ℝ}
    (hO : IsOpen O) (hu : ContDiffOn ℝ ∞ u O) (hφ : ContDiff ℝ ∞ φ)
    (hfront : coordinates '' frontier D.domain ⊆ O)
    (htest : (coordinates '' closure D.domain) ∩ tsupport φ ⊆ O)
    (hΔ : ∀ z ∈ (coordinates '' D.domain) ∩ O, coordinateLaplacian u z = 0)
    (hzero : EqOn u 0 (coordinates '' frontier D.domain))
    (hpos : ∀ z ∈ (coordinates '' D.domain) ∩ O, 0 ≤ u z) :
    (∫ z in coordinates '' D.domain, u z * coordinateLaplacian φ z ∂planeArea) =
    ∑ j, ∫ t in (0 : ℝ)..1,
      φ (coordinates (realLift (D.curve j).parametrization t)) *
        (‖fderiv ℝ (u ∘ coordinates) (realLift (D.curve j).parametrization t)‖ *
          ‖deriv (realLift (D.curve j).parametrization) t‖) := by
  let K : Set ℂ := (coordinates '' closure D.domain) ∩ tsupport φ ∪
    coordinates '' frontier D.domain
  have hcl := D.bounded_domain.isCompact_closure
  have hcompact : IsCompact K :=
    ((hcl.image coordinates.continuous).inter_right (isClosed_tsupport φ)).union
      ((hcl.of_isClosed_subset isClosed_frontier frontier_subset_closure).image coordinates.continuous)
  obtain ⟨v, hv, huv, hvpos⟩ :=
    smooth_near_compact hO hcompact (union_subset htest hfront) hu hpos
  have hbd (p : Plane) (hp : p ∈ frontier D.domain) :
      v (coordinates p) = 0 :=
    ((huv _ (Or.inr ⟨p, hp, rfl⟩)).eq_of_nhds).trans (hzero ⟨p, hp, rfl⟩)
  have hpos' (p : Plane) (hp : p ∈ D.domain) : 0 ≤ v (coordinates p) :=
    hvpos _ ⟨p, hp, rfl⟩
  have hG := greenIdentity_boundaryDensity D hjoins hv hφ hbd hpos'
  have hm : MeasurableEmbedding (coordinates : Plane → ℂ) := coordinates.toHomeomorph.measurableEmbedding
  have hbulk :
      (∫ z in coordinates '' D.domain, u z * coordinateLaplacian φ z ∂planeArea) =
      (∫ p in D.domain, v (coordinates p) * coordinateLaplacian φ (coordinates p) -
        φ (coordinates p) * coordinateLaplacian v (coordinates p)) := by
    change (∫ z in coordinates '' D.domain, u z * coordinateLaplacian φ z ∂volume) = _
    rw [coordinates_preserve_volume.setIntegral_image_emb hm]
    apply setIntegral_congr_fun D.open_domain.measurableSet
    intro p hp
    dsimp only [Function.comp_apply]
    by_cases hz : coordinates p ∈ tsupport φ
    · have hK : coordinates p ∈ K := Or.inl ⟨⟨p, subset_closure hp, rfl⟩, hz⟩
      have he := huv _ hK
      have hL : coordinateLaplacian v (coordinates p) = 0 :=
        (laplacian_congr_nhds ((hv.of_le (by norm_num)).contDiffAt) he).trans
          (hΔ _ ⟨⟨p, hp, rfl⟩, htest ⟨⟨p, subset_closure hp, rfl⟩, hz⟩⟩)
      rw [he.eq_of_nhds, hL, mul_zero, sub_zero]
    · rw [laplacian_zero_off_support hφ hz, image_eq_zero_of_notMem_tsupport hz]
      ring
  rw [hbulk, hG]
  apply Finset.sum_congr rfl
  intro j _
  apply intervalIntegral.integral_congr
  intro t _
  let p := realLift (D.curve j).parametrization t
  have hp : p ∈ frontier D.domain :=
    D.frontier_eq.symm ▸ mem_iUnion_of_mem j ⟨(t : ParameterCircle), rfl⟩
  have he : v ∘ coordinates =ᶠ[𝓝 p] u ∘ coordinates :=
    coordinates.continuous.continuousAt.eventually (huv (coordinates p) (Or.inr ⟨p, hp, rfl⟩))
  dsimp only
  rw [show fderiv ℝ (v ∘ coordinates) (realLift (D.curve j).parametrization t) =
    fderiv ℝ (u ∘ coordinates) (realLift (D.curve j).parametrization t) from he.fderiv_eq]

private theorem laplacian_add_smooth {f g : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : ℂ) :
    coordinateLaplacian (f + g) z = coordinateLaplacian f z + coordinateLaplacian g z := by
  have h₁ (v : ℂ) : directional v (f + g) = directional v f + directional v g := by
    funext w
    unfold directional
    rw [fderiv_add (hf.differentiable (by simp) _) (hg.differentiable (by simp) _)]
    rfl
  have h₂ (v : ℂ) : directional v (directional v (f + g)) z =
      directional v (directional v f) z + directional v (directional v g) z := by
    rw [h₁]
    change fderiv ℝ (directional v f + directional v g) z v =
      fderiv ℝ (directional v f) z v + fderiv ℝ (directional v g) z v
    rw [fderiv_add ((directional_smooth hf).differentiable (by simp) _)
      ((directional_smooth hg).differentiable (by simp) _)]
    rfl
  have hadd : ContDiff ℝ ∞ (f + g) := hf.add hg
  rw [laplacian_directional hadd, laplacian_directional hf, laplacian_directional hg]
  change directional 1 (directional 1 (f + g)) z + directional Complex.I
    (directional Complex.I (f + g)) z = _
  rw [h₂, h₂]
  ring

private theorem integrable_mul_laplacian {u φ : ℂ → ℝ}
    (hu : LocallyIntegrable u planeArea) (hφ : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) : Integrable (fun z => u z * coordinateLaplacian φ z) planeArea := by
  have hc : Continuous (coordinateLaplacian φ) := by
    rw [laplacian_directional hφ]
    exact (directional_smooth (directional_smooth hφ)).continuous.add
      (directional_smooth (directional_smooth hφ)).continuous
  have hs : HasCompactSupport (coordinateLaplacian φ) :=
    hk.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun z hz => by by_contra hn; exact hz (laplacian_zero_off_support hφ hn)) (isClosed_tsupport _))
  exact hu.integrable_smul_right_of_hasCompactSupport hc hs

/-- The planar charge identity with a pole of mass one. The cutoff
splits off the pole test, so the boundary calculation only involves
smooth data. -/
theorem greenIdentity_withPole (D : GreenRegionData)
    (hjoins : ∀ j, (D.curve j).joins = ∅) {O : Set ℂ} {a : ℂ} {u φ : ℂ → ℝ}
    (ha : a ∈ coordinates '' D.domain)
    (hO : IsOpen O) (hOa : coordinates '' closure D.domain \ {a} ⊆ O)
    (hu : ContDiffOn ℝ ∞ u O) (hul : LocallyIntegrable u planeArea)
    (hpole : HasPlaneGreenLaplacian (coordinates '' D.domain) a u)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hΔ : ∀ z ∈ (coordinates '' D.domain) ∩ O, coordinateLaplacian u z = 0)
    (hzero : EqOn u 0 (coordinates '' frontier D.domain))
    (hpos : ∀ z ∈ (coordinates '' D.domain) ∩ O, 0 ≤ u z) :
    (∫ z in coordinates '' D.domain, u z * coordinateLaplacian φ z ∂planeArea) =
    ∑ j, (∫ t in (0 : ℝ)..1,
      φ (coordinates (realLift (D.curve j).parametrization t)) *
        (‖fderiv ℝ (u ∘ coordinates) (realLift (D.curve j).parametrization t)‖ *
          ‖deriv (realLift (D.curve j).parametrization) t‖)) - 2 * Real.pi * φ a := by
  classical
  let A := coordinates '' D.domain
  have hA : IsOpen A := coordinates.toHomeomorph.isOpenMap _ D.open_domain
  obtain ⟨χ, hχ, hχk, hχs, _, W, hW, haW, hχW⟩ :=
    Mollify.exists_cutoff (isCompact_singleton (x := a)) hA (singleton_subset_iff.mpr ha)
  let ξ : ℂ → ℝ := fun z => χ z * φ z
  let ψ : ℂ → ℝ := φ - ξ
  have hξ : ContDiff ℝ ∞ ξ := hχ.mul hφ
  have hψ : ContDiff ℝ ∞ ψ := hφ.sub hξ
  have hξs : tsupport ξ ⊆ tsupport χ := tsupport_mul_subset_left
  have hξk : HasCompactSupport ξ := hχk.of_isClosed_subset (isClosed_tsupport _) hξs
  have hψk : HasCompactSupport ψ := hk.sub hξk
  have hχa : χ a = 1 := hχW (haW (mem_singleton a))
  have haψ : a ∉ tsupport ψ := by
    have hzeroW : ∀ᶠ z in 𝓝 a, ψ z = 0 := by
      filter_upwards [hW.mem_nhds (haW (mem_singleton a))] with z hz
      change φ z - χ z * φ z = 0
      rw [hχW hz, Pi.one_apply, one_mul, sub_self]
    exact (notMem_tsupport_iff_eventuallyEq.mpr hzeroW)
  have hint := hpole.2 ξ hξ hξk (hξs.trans hχs)
  rw [ite_eq_left ha] at hint
  have hint' : (∫ z in A, u z * coordinateLaplacian ξ z ∂planeArea) =
      -(2 * Real.pi * φ a) := by
    rw [show ξ a = φ a by simp [ξ, hχa]] at hint
    linarith
  have hout : Disjoint (coordinates '' frontier D.domain) A := by
    apply Set.disjoint_left.mpr
    rintro z ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    exact hp.2 (D.open_domain.interior_eq.symm ▸ (coordinates.injective hqp ▸ hq))
  have hfsub : coordinates '' frontier D.domain ⊆ O := by
    intro z hz
    exact hOa ⟨image_mono frontier_subset_closure hz, fun hz' =>
      (Set.disjoint_left.mp hout hz) (show z ∈ A from hz'.symm ▸ ha)⟩
  have htst : (coordinates '' closure D.domain) ∩ tsupport ψ ⊆ O := by
    intro z hz
    exact hOa ⟨hz.1, fun he => haψ (he ▸ hz.2)⟩
  have hb := greenIdentity_awayFromPole D hjoins hO hu hψ hfsub htst hΔ hzero hpos
  have hs : φ = ψ + ξ := by
    dsimp only [ψ]
    exact (sub_add_cancel φ ξ).symm
  have hsplit :
      (∫ z in A, u z * coordinateLaplacian φ z ∂planeArea) =
      ∫ z in A, u z * coordinateLaplacian ψ z + u z * coordinateLaplacian ξ z ∂planeArea := by
    apply integral_congr_ae
    filter_upwards with z
    have hL : coordinateLaplacian φ z =
        coordinateLaplacian ψ z + coordinateLaplacian ξ z :=
      (congrArg (fun f => coordinateLaplacian f z) hs).trans (laplacian_add_smooth hψ hξ z)
    rw [hL, mul_add]
  change (∫ z in A, u z * coordinateLaplacian φ z ∂planeArea) = _
  rw [hsplit]
  rw [integral_add (integrable_mul_laplacian hul hψ hψk).integrableOn
    (integrable_mul_laplacian hul hξ hξk).integrableOn, hb, hint', ← sub_eq_add_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply intervalIntegral.integral_congr
  intro r _
  let z := coordinates (realLift (D.curve j).parametrization r)
  have hz : z ∈ coordinates '' frontier D.domain :=
    ⟨_, D.frontier_eq.symm ▸ mem_iUnion_of_mem j ⟨(r : ParameterCircle), rfl⟩, rfl⟩
  have hξz : ξ z = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (Set.disjoint_left.mp hout hz) (hχs (hξs h)))
  have hψz : ψ z = φ z := by simp [ψ, hξz]
  dsimp only
  rw [show ψ z = φ z from hψz]

/-- The unnormalized inward flux of a unit Green pole is `2π`. -/
theorem greenBoundaryFlux_total (D : GreenRegionData)
    (hjoins : ∀ j, (D.curve j).joins = ∅) {O : Set ℂ} {a : ℂ} {u : ℂ → ℝ}
    (ha : a ∈ coordinates '' D.domain)
    (hO : IsOpen O) (hOa : coordinates '' closure D.domain \ {a} ⊆ O)
    (hu : ContDiffOn ℝ ∞ u O) (hul : LocallyIntegrable u planeArea)
    (hpole : HasPlaneGreenLaplacian (coordinates '' D.domain) a u)
    (hΔ : ∀ z ∈ (coordinates '' D.domain) ∩ O, coordinateLaplacian u z = 0)
    (hzero : EqOn u 0 (coordinates '' frontier D.domain))
    (hpos : ∀ z ∈ (coordinates '' D.domain) ∩ O, 0 ≤ u z) :
    (∑ j, ∫ t in (0 : ℝ)..1,
      ‖fderiv ℝ (u ∘ coordinates) (realLift (D.curve j).parametrization t)‖ *
        ‖deriv (realLift (D.curve j).parametrization) t‖) = 2 * Real.pi := by
  let K : Set ℂ := coordinates '' closure D.domain
  have hk : IsCompact K := D.bounded_domain.isCompact_closure.image coordinates.continuous
  obtain ⟨φ, hφ, hφk, _, _, V, hV, hKV, hφV⟩ :=
    Mollify.exists_cutoff hk isOpen_univ (subset_univ _)
  have hL (z : ℂ) (hz : z ∈ K) : coordinateLaplacian φ z = 0 := by
    have he : φ =ᶠ[𝓝 z] (fun _ => 1) := by
      filter_upwards [hV.mem_nhds (hKV hz)] with w hw using hφV hw
    rw [laplacian_congr_nhds ((hφ.of_le (by norm_num)).contDiffAt) he]
    simp [coordinateLaplacian, D12Complex.partialX, D12Complex.partialY]
  have hintegral : (∫ z in coordinates '' D.domain,
      u z * coordinateLaplacian φ z ∂planeArea) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun z hz => by
      rw [hL z (image_mono subset_closure hz), mul_zero])
  have hφa : φ a = 1 := hφV (hKV (image_mono subset_closure ha))
  have h := greenIdentity_withPole D hjoins ha hO hOa hu hul hpole hφ hφk hΔ hzero hpos
  rw [hintegral, hφa, mul_one] at h
  have he := sub_eq_zero.mp h.symm
  rw [← he]
  apply Finset.sum_congr rfl
  intro j _
  apply intervalIntegral.integral_congr
  intro t _
  have hp : realLift (D.curve j).parametrization t ∈ frontier D.domain :=
    D.frontier_eq.symm ▸ mem_iUnion_of_mem j ⟨(t : ParameterCircle), rfl⟩
  have hφp : φ (coordinates (realLift (D.curve j).parametrization t)) = 1 :=
    hφV (hKV ⟨_, frontier_subset_closure hp, rfl⟩)
  dsimp only
  rw [hφp, one_mul]

end PlanarLocalization

section PlanarCharts

open P202Specs.PlanarRegionTopology
open GreenFormulaSpec (GreenRegionData)

private def smoothJordanCurve (γ : C(ParameterCircle, Plane))
    (hγ : Function.Injective γ)
    (hs : ∀ t, ContDiffAt ℝ ∞ (realLift γ) t)
    (hv : ∀ t, deriv (realLift γ) t ≠ 0) : RegularJordanCurve where
  parametrization := γ
  injective := hγ
  joins := ∅
  smooth_off_joins := fun t _ => hs t
  regular_joins := by
    intro t
    have hglob := contDiff_iff_contDiffAt.mpr hs
    refine ⟨1, realLift γ, realLift γ, zero_lt_one, hglob.contDiffOn, hglob.contDiffOn,
      fun _ _ => rfl, fun _ _ => rfl, hv t, hv t, ?_⟩
    have hn : ‖NormedSpace.normalize (deriv (realLift γ) t)‖ = 1 :=
      NormedSpace.norm_normalize (hv t)
    intro he
    have hz : NormedSpace.normalize (deriv (realLift γ) t) = 0 := by
      ext j
      have hj := congrArg (fun p : Plane => p j) he
      change NormedSpace.normalize (deriv (realLift γ) t) j =
        -(NormedSpace.normalize (deriv (realLift γ) t) j) at hj
      change NormedSpace.normalize (deriv (realLift γ) t) j = 0
      linarith
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn

/-- A chart containing the closed superlevel gives a bounded planar
Green region from the projected regular boundary curves. -/
theorem greenRegion_in_chart {A : Set S} (hA : IsOpen A) (hconn : IsConnected A)
    (hproper : A ≠ univ) {e : Plane → S} (he : Topology.IsOpenEmbedding e)
    (hcover : closure A ⊆ range e) {n : ℕ} (γ : Fin n → C(ParameterCircle, S))
    (hγ : ∀ i, Function.Injective (γ i))
    (hd : Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))))
    (hf : frontier A = ⋃ i, range (γ i))
    (β : Fin n → C(ParameterCircle, Plane)) (hβ : ∀ i q, e (β i q) = γ i q)
    (hs : ∀ i t, ContDiffAt ℝ ∞ (realLift (β i)) t)
    (hv : ∀ i t, deriv (realLift (β i)) t ≠ 0) :
    ∃ D : GreenRegionData, D.domain = e ⁻¹' A ∧ ∃ h : D.boundaryCount = n,
      ∀ i, (D.curve i).parametrization = β (Fin.cast h i) ∧ (D.curve i).joins = ∅ := by
  have hclosed : closure (e ⁻¹' A) = e ⁻¹' closure A :=
    (he.isOpenMap.preimage_closure_eq_closure_preimage he.continuous A).symm
  have hb : Bornology.IsBounded (e ⁻¹' A) := by
    have hc : IsCompact (closure (e ⁻¹' A)) := by
      rw [hclosed, he.isInducing.isCompact_preimage_iff hcover]
      exact isClosed_closure.isCompact
    exact hc.isBounded.subset subset_closure
  have hn : 1 ≤ n := by
    have hnonemp := nonempty_frontier_iff.mpr ⟨hconn.nonempty, hproper⟩
    obtain ⟨p, hp⟩ := hnonemp
    rw [hf] at hp
    have hi := (mem_iUnion.mp hp).choose.isLt
    omega
  let curve (i : Fin n) := smoothJordanCurve (β i)
    (fun a b h => hγ i (by rw [← hβ, ← hβ, h])) (hs i) (hv i)
  have htrace (i : Fin n) : (curve i).trace = e ⁻¹' range (γ i) := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q, (hβ i q).symm⟩
    · rintro ⟨q, hq⟩
      exact ⟨q, he.injective ((hβ i q).trans hq)⟩
  let D : GreenRegionData :=
    { domain := e ⁻¹' A
      open_domain := hA.preimage he.continuous
      connected_domain := hconn.preimage_of_isOpenMap he.injective he.isOpenMap
        (subset_closure.trans hcover)
      bounded_domain := hb
      boundaryCount := n
      boundaryCount_pos := hn
      curve := curve
      disjoint_curves := fun i j hij => by
        change Disjoint (curve i).trace (curve j).trace
        rw [htrace, htrace]
        exact (hd hij).preimage e
      frontier_eq := by
        rw [← he.isOpenMap.preimage_frontier_eq_frontier_preimage he.continuous,
          hf, preimage_iUnion]
        simp_rw [htrace] }
  exact ⟨D, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

end PlanarCharts

section ConformalChanges

open ContinuousLinearMap

private theorem norm_comp_complex_mul (L : ℂ →L[ℝ] ℝ) (a : ℂ) :
    ‖L.comp (ContinuousLinearMap.mul ℝ ℂ a)‖ = ‖L‖ * ‖a‖ := by
  apply le_antisymm
  · exact (opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (opNorm_mul_apply_le ℝ ℂ a) (norm_nonneg _))
  by_cases ha : a = 0
  · simp [ha]
  let T := L.comp (ContinuousLinearMap.mul ℝ ℂ a)
  have hEq : T.comp (ContinuousLinearMap.mul ℝ ℂ a⁻¹) = L := by
    ext z
    change L (a * (a⁻¹ * z)) = L z
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have hle := (opNorm_comp_le T (ContinuousLinearMap.mul ℝ ℂ a⁻¹)).trans
    (mul_le_mul_of_nonneg_left (opNorm_mul_apply_le ℝ ℂ a⁻¹) (norm_nonneg T))
  rw [hEq, norm_inv, ← div_eq_mul_inv] at hle
  exact (le_div_iff₀ (norm_pos_iff.mpr ha)).mp hle

private theorem real_fderiv_of_complex {F : ℂ → ℂ} {z a : ℂ}
    (hF : HasDerivAt F a z) :
    HasFDerivAt F (ContinuousLinearMap.mul ℝ ℂ a) z := by
  have h := hF.hasFDerivAt.restrictScalars ℝ
  convert h using 1
  ext w
  change a * w = w * a
  exact mul_comm _ _

/-- The normal flux times arc length is unchanged under holomorphic
changes of coordinates. -/
theorem conformal_flux_density {F : ℂ → ℂ} {g : ℂ → ℝ} {γ : ℝ → ℂ}
    {t : ℝ} {a : ℂ} (hF : HasDerivAt F a (γ t))
    (hg : DifferentiableAt ℝ g (F (γ t))) (hγ : DifferentiableAt ℝ γ t) :
    ‖fderiv ℝ (g ∘ F) (γ t)‖ * ‖deriv γ t‖ =
      ‖fderiv ℝ g (F (γ t))‖ * ‖deriv (F ∘ γ) t‖ := by
  have hf := real_fderiv_of_complex hF
  have hder := (hf.comp_hasDerivAt t hγ.hasDerivAt).deriv
  rw [(hg.hasFDerivAt.comp (γ t) hf).fderiv, norm_comp_complex_mul, hder]
  change ‖fderiv ℝ g (F (γ t))‖ * ‖a‖ * ‖deriv γ t‖ =
    ‖fderiv ℝ g (F (γ t))‖ * ‖a * deriv γ t‖
  rw [norm_mul, mul_assoc]

private theorem realDet_complex_mul (a : ℂ) :
    (ContinuousLinearMap.mul ℝ ℂ a).det = ‖a‖ ^ 2 := by
  change Algebra.norm ℝ a = _
  rw [Algebra.norm_complex_apply, Complex.sq_norm]

/-- The Laplacian-area pairing has no conformal Jacobian factor after
pullback through a holomorphic coordinate change. -/
theorem conformal_integral_laplacian {A B : Set ℂ} {F : ℂ → ℂ} {g φ : ℂ → ℝ}
    (hA : IsOpen A) (hB : IsOpen B)
    (hF : D12Complex.HolomorphicOn A F) (hFi : InjOn F A) (hFB : MapsTo F A B)
    (hφ : ContDiffOn ℝ 2 φ B) :
    (∫ z in F '' A, g z * coordinateLaplacian φ z ∂planeArea) =
      ∫ z in A, g (F z) * coordinateLaplacian (φ ∘ F) z ∂planeArea := by
  let : Measure.IsAddHaarMeasure planeArea :=
    inferInstanceAs (Measure.IsAddHaarMeasure (volume : Measure ℂ))
  have hd (z : ℂ) (hz : z ∈ A) : HasFDerivWithinAt F
      (ContinuousLinearMap.mul ℝ ℂ (deriv F z)) A z :=
    (real_fderiv_of_complex (hF.2 z hz).hasDerivAt).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul planeArea hA.measurableSet hd hFi]
  apply setIntegral_congr_fun hA.measurableSet
  intro z hz
  dsimp only
  rw [realDet_complex_mul, abs_of_nonneg (sq_nonneg _),
    Harmonic.laplacianPullback B A φ F hB hφ hF hFB z hz]
  simp only [smul_eq_mul]
  ring

end ConformalChanges

open private green_tendsto_pole from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Superlevels
open private sphere_harmonic_sub sphere_harmonic_const from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic
open private punctured_sphere_connected from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Superlevels

/-- Every closed positive superlevel omits a point, so a Möbius plane
chart can contain the entire region, including its pole. -/
theorem greenSuperlevel_exists_omittedPoint {U : Set S} {x : S} {t : ℝ}
    (hU : HasBoundaryVanishingGreen U x) (ht : 0 < t) :
    ∃ y : S, y ∉ closure (greenSuperlevel U x t) := by
  have hC : connectedComponentIn U x ≠ univ := by
    intro he
    let G := sphereGreen U x
    have hH : SphereHarmonicOn ({x}ᶜ) G := by
      have hh := (sphereGreen_isLeast hU.1).1.2.2.1
      rw [he] at hh
      simpa only [Set.compl_eq_univ_sdiff] using hh
    have hlim := green_tendsto_pole hU.1
    obtain ⟨y, hy⟩ : ∃ y : S, y ≠ x := exists_ne x
    have hb := hlim.eventually_gt_atTop (G y)
    rw [nhdsWithin, Filter.eventually_inf_principal] at hb
    obtain ⟨W, hW, hWo, hxW⟩ := _root_.mem_nhds_iff.mp (show _ ∈ 𝓝 x from hb)
    have hnot : y ∈ Wᶜ := fun hyW => (lt_irrefl (G y)) (hW hyW hy)
    have hsub : Wᶜ ⊆ ({x} : Set S)ᶜ := fun p hp eq => hp (eq.symm ▸ hxW)
    obtain ⟨q, hq, hmin⟩ := hWo.isClosed_compl.isCompact.exists_isMinOn ⟨y, hnot⟩
      (hU.2.mono hsub)
    have hglobal (p : S) (hp : p ≠ x) : G q ≤ G p := by
      by_cases hpW : p ∈ W
      · exact (hmin hnot).trans (hW hpW hp).le
      · exact hmin hpW
    have hneg := sphere_harmonic_sub
      (sphere_harmonic_const ({x}ᶜ) isClosed_singleton.isOpen_compl 0) hH
    have hmax := Harmonic.sphereStrongMaximum _ _
      (by simpa only [Set.compl_eq_univ_sdiff] using punctured_sphere_connected x)
      hneg q (hsub hq) (fun p hp => sub_le_sub_left (hglobal p hp) 0)
    obtain ⟨p, hp, hp'⟩ := ((hlim.eventually_gt_atTop (G q)).and self_mem_nhdsWithin).exists
    have hEq : 0 - G p = 0 - G q := hmax p hp'
    linarith
  obtain ⟨y, _, hy⟩ := Set.not_subset.mp (fun h => hC (univ_subset_iff.mp h))
  exact ⟨y, fun h => hy ((greenSuperlevel_domain U x t hU ht).2.2.2.2 h)⟩

section Projection

open P202Specs.PlanarRegionTopology
open GreenFormulaSpec (GreenRegionData coordinates)

open private coordinate_exists from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic
open private germ_smooth from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Superlevels

private theorem holomorphic_inverse_mobius {e : S ≃ₜ S} {M : D12Complex.Mobius.Coefficients}
    (hM : D12Complex.Mobius.Regular M) (he : (e : S → S) = D12Complex.Mobius.mobiusMap M) :
    D12Complex.SphereHolomorphicOn univ e.symm := by
  have hpair := D12Complex.Mobius.mobiusMap_biholomorphic M hM
  have hEq : (e.symm : S → S) = D12Complex.Mobius.mobiusMap (D12Complex.Mobius.inverseCoefficients M) := by
    funext y
    have h := hpair.2.2.1 (e.symm y)
    rw [← he] at h
    simpa only [e.apply_symm_apply] using h.symm
  rw [hEq]
  exact hpair.2.1

private theorem planar_projection_loop {e : S ≃ₜ S}
    (he : D12Complex.SphereHolomorphicOn univ e)
    (hei : D12Complex.SphereHolomorphicOn univ e.symm)
    {γ : C(ParameterCircle, S)} (hγ : SuperlevelsSpec.SmoothRegularSphereLoop γ)
    (havoid : ∀ q, γ q ≠ e sphereInfty) :
    ∃ β : C(ParameterCircle, Plane),
      (∀ q, e (sphereFinite (coordinates (β q))) = γ q) ∧
      (∀ t, ContDiffAt ℝ ∞ (realLift β) t) ∧
      ∀ t, deriv (realLift β) t ≠ 0 := by
  let b := sphereCoordinate .finite
  let H := b ∘ e.symm
  let F : ℂ → S := e ∘ b.symm
  have hsource (q : ParameterCircle) : e.symm (γ q) ∈ b.source := by
    intro h
    exact havoid q ((e.apply_symm_apply (γ q)).symm.trans (congrArg e h))
  have hcont (q : ParameterCircle) : ContinuousAt H (γ q) :=
    (coordinate_continuousAt .finite _ (hsource q)).comp e.symm.continuous.continuousAt
  let βC : C(ParameterCircle, ℂ) :=
    ⟨H ∘ γ, continuous_iff_continuousAt.mpr (fun q =>
      (hcont q).comp γ.continuous.continuousAt)⟩
  let β : C(ParameterCircle, Plane) := ⟨coordinates.symm ∘ βC,
    coordinates.symm.continuous.comp βC.continuous⟩
  have heq (q : ParameterCircle) : F (βC q) = γ q := by
    change e (b.symm (b (e.symm (γ q)))) = γ q
    rw [b.left_inv (hsource q), e.apply_symm_apply]
  have hsmβ (t : ℝ) : ContDiffAt ℝ ∞ (realLift β) t := by
    obtain ⟨c, hc⟩ := coordinate_exists (γ (t : ParameterCircle))
    let k := sphereCoordinate c
    let α : ℝ → ℂ := fun r => k (γ (r : ParameterCircle))
    have hH : ContDiffAt ℝ ∞ (H ∘ k.symm) (α t) :=
      germ_smooth ((D12Complex.sphereHolomorphicAt_iff_charts e.symm _ c .finite
        hc (hsource _)).mp (hei.2 _ (mem_univ _))).2
    have hnear : ∀ᶠ r : ℝ in 𝓝 t, γ (r : ParameterCircle) ∈ k.source :=
      (γ.continuous.comp (AddCircle.continuous_mk' (1 : ℝ))).continuousAt
        ((coordinate_open c).mem_nhds hc)
    have hsm : ContDiffAt ℝ ∞ ((H ∘ k.symm) ∘ α) t :=
      hH.comp t (hγ.2 c t hc).1
    apply coordinates.symm.contDiff.contDiffAt.comp t
    apply hsm.congr_of_eventuallyEq
    filter_upwards [hnear] with r hr
    change H (γ (r : ParameterCircle)) = H (k.symm (k (γ (r : ParameterCircle))))
    rw [k.left_inv hr]
  refine ⟨β, ?_, hsmβ, ?_⟩
  · intro q
    change F (coordinates (coordinates.symm (βC q))) = γ q
    rw [coordinates.apply_symm_apply, heq]
  · intro t
    obtain ⟨c, hc⟩ := coordinate_exists (γ (t : ParameterCircle))
    let k := sphereCoordinate c
    let α : ℝ → ℂ := fun r => k (γ (r : ParameterCircle))
    have hβC : ContDiffAt ℝ ∞ (k ∘ F ∘ coordinates) (realLift β t) := by
      have hg := (D12Complex.sphereHolomorphicAt_iff_charts e (e.symm (γ (t : ParameterCircle)))
        .finite c (hsource _) (by simpa using hc)).mp (he.2 _ (mem_univ _))
      have hg' : ContDiffAt ℝ ∞ (k ∘ F) (coordinates (realLift β t)) := by
        have hsm := germ_smooth hg.2
        change ContDiffAt ℝ ∞ (k ∘ F) (H (γ (t : ParameterCircle))) at hsm
        simpa only [show coordinates (realLift β t) = H (γ (t : ParameterCircle)) by
          change coordinates (coordinates.symm _) = _
          rw [coordinates.apply_symm_apply]; rfl] using hsm
      exact hg'.comp (realLift β t) coordinates.contDiff.contDiffAt
    have hα : α = (k ∘ F ∘ coordinates) ∘ realLift β := by
      funext r
      change k (γ (r : ParameterCircle)) =
        k (F (coordinates (coordinates.symm (βC (r : ParameterCircle)))))
      rw [coordinates.apply_symm_apply, heq]
    intro hzero
    have hz : HasDerivAt (realLift β) 0 t :=
      hzero ▸ ((hsmβ t).differentiableAt (by simp)).hasDerivAt
    have hd := (hβC.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hz
    rw [map_zero] at hd
    apply (hγ.2 c t hc).2
    change deriv α t = 0
    rw [hα]
    exact hd.deriv

/-- The regular spherical superlevel and its boundary in a single
Möbius plane coordinate. -/
theorem greenRegularRegion_mobius {U : Set S} {x : S} {t : ℝ}
    (hU : HasBoundaryVanishingGreen U x) (ht : 0 < t)
    (hreg : t ∉ greenCriticalHeights U x) :
    ∃ (e : S ≃ₜ S) (D : GreenRegionData),
      D12Complex.SphereHolomorphicOn univ e ∧
      D12Complex.SphereHolomorphicOn univ e.symm ∧
      e sphereInfty ∉ closure (greenSuperlevel U x t) ∧
      D.domain = (fun p : Plane => e (sphereFinite (coordinates p))) ⁻¹' greenSuperlevel U x t ∧
      ∃ γ : Fin D.boundaryCount → C(ParameterCircle, S),
        (∀ i, SuperlevelsSpec.SmoothRegularSphereLoop (γ i)) ∧
        Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
        frontier (greenSuperlevel U x t) = ⋃ i, range (γ i) ∧
        (∀ i q, γ i q = e (sphereFinite (coordinates ((D.curve i).parametrization q)))) ∧
        ∀ i, (D.curve i).joins = ∅ := by
  let A := greenSuperlevel U x t
  obtain ⟨p, hp⟩ := greenSuperlevel_exists_omittedPoint hU ht
  obtain ⟨e, M, hM, heM, hep⟩ := jordanProjectionChart p
  have he : D12Complex.SphereHolomorphicOn univ e :=
    heM.symm ▸ (D12Complex.Mobius.mobiusMap_holomorphic M hM)
  have hei := holomorphic_inverse_mobius hM heM
  let F : Plane → S := fun z => e (sphereFinite (coordinates z))
  have hF : Topology.IsOpenEmbedding F :=
    e.isOpenEmbedding.comp (OnePoint.isOpenEmbedding_coe.comp coordinates.toHomeomorph.isOpenEmbedding)
  have hcover : closure A ⊆ range F := by
    intro q hq
    rcases D12Complex.sphere_eq_infty_or_finite (e.symm q) with hq' | ⟨w, hq'⟩
    · change e.symm q = DiskSpec.sphereInfty at hq'
      exact False.elim (hp (by rw [← hep, ← hq', e.apply_symm_apply]; exact hq))
    · use coordinates.symm w
      change e (sphereFinite (coordinates (coordinates.symm w))) = q
      change e.symm q = sphereFinite w at hq'
      rw [coordinates.apply_symm_apply, ← hq', e.apply_symm_apply]
  obtain ⟨_, n, γ, hγ, hd, hf⟩ := greenRegularSuperlevel_frontier U x t hU ht hreg
  have hγavoid (i : Fin n) (q : ParameterCircle) : γ i q ≠ e sphereInfty := by
    intro h
    have hK : γ i q ∈ frontier A := hf.symm ▸ mem_iUnion_of_mem i ⟨q, rfl⟩
    exact hp (by rw [← hep, ← h]; exact frontier_subset_closure hK)
  choose β hβ hs hv using fun i => planar_projection_loop he hei (hγ i) (hγavoid i)
  obtain ⟨_, hA, hconn, _, _⟩ := greenSuperlevel_domain U x t hU ht
  have hproper : A ≠ univ := fun h => hp (by rw [show greenSuperlevel U x t = univ from h, closure_univ]; trivial)
  obtain ⟨D, hdom, hcount, hcurve⟩ := greenRegion_in_chart hA hconn hproper hF hcover
    γ (fun i => (hγ i).1) hd hf β hβ hs hv
  refine ⟨e, D, he, hei, (by rwa [hep]), hdom, γ ∘ Fin.cast hcount, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i => hγ (Fin.cast hcount i)
  · exact hd.comp_of_injective (Fin.cast_injective hcount)
  · rw [hf]
    ext y
    simp only [mem_iUnion, Function.comp_apply]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨Fin.cast hcount.symm i, by simpa using hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
  · intro i q
    rw [(hcurve i).1]
    exact (hβ _ _).symm
  · exact fun i => (hcurve i).2

open private chart_mem harmonic_on_of_local laplacian_congr_nhds from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic
open D12Complex (sphereHolomorphicAt_iff_charts HolomorphicGermAt)

private theorem holomorphic_plane_coordinate_change {e : S ≃ₜ S}
    (he : D12Complex.SphereHolomorphicOn univ e) (c : SphereCoordinate)
    {z : ℂ} (hz : e (sphereFinite z) ∈ (sphereCoordinate c).source) :
    HolomorphicGermAt (fun w => sphereCoordinate c (e (sphereFinite w))) z := by
  have hs : sphereFinite z ∈ (sphereCoordinate .finite).source := OnePoint.coe_ne_infty z
  have h := (sphereHolomorphicAt_iff_charts e (sphereFinite z) .finite c hs hz).mp
    (he.2 (sphereFinite z) (mem_univ _))
  have hz' : sphereCoordinate .finite (sphereFinite z) = z :=
    (sphereCoordinate .finite).right_inv (show z ∈ (sphereCoordinate .finite).target from mem_univ z)
  have hh := h.2
  rwa [hz'] at hh

/-- A sphere-harmonic function remains harmonic in the plane chart
obtained by moving the projection point by a Möbius map. -/
theorem sphereHarmonicOn_mobiusPlane {e : S ≃ₜ S}
    (he : D12Complex.SphereHolomorphicOn univ e) {A : Set S} {u : S → ℝ}
    (hu : SphereHarmonicOn A u) :
    D12Complex.HarmonicOn ((fun z => e (sphereFinite z)) ⁻¹' A)
      (fun z => u (e (sphereFinite z))) := by
  let F : ℂ → S := fun z => e (sphereFinite z)
  have hFc : Continuous F := e.continuous.comp D12Complex.continuous_sphereFinite
  apply harmonic_on_of_local (hu.1.preimage hFc)
  intro z hz
  obtain ⟨c, hc⟩ := coordinate_exists (F z)
  let k := sphereCoordinate c
  obtain ⟨O, hzO, hO, hhol⟩ := holomorphic_plane_coordinate_change he c hc
  let V := O ∩ F ⁻¹' (A ∩ k.source)
  have hV : IsOpen V := hO.inter ((hu.1.inter (coordinate_open c)).preimage hFc)
  have hzV : z ∈ V := ⟨hzO, hz, hc⟩
  have hmap : MapsTo (k ∘ F) V (sphereChartRegion c A) := fun _ hw =>
    chart_mem hw.2.1 hw.2.2
  have hpb := Harmonic.harmonicPullback (sphereChartRegion c A) V _ (k ∘ F)
    (hu.2 c) ⟨hV, fun w hw => hhol w hw.1⟩ hmap
  refine ⟨V, hzV, D12Complex.HarmonicRemovable.harmonicOn_congr hpb ?_⟩
  intro w hw
  change u (k.symm (k (F w))) = u (F w)
  rw [k.left_inv hw.2.2]

/-- Smooth compactly supported tests in a canonical sphere chart stay
smooth when expressed in a Möbius plane chart. -/
theorem smooth_sphereChartTest_mobiusPlane {e : S ≃ₜ S}
    (he : D12Complex.SphereHolomorphicOn univ e) (c : SphereCoordinate)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ContDiff ℝ ∞ (fun z => sphereChartTest c φ (e (sphereFinite z))) := by
  classical
  let F : ℂ → S := fun z => e (sphereFinite z)
  let k := sphereCoordinate c
  have hFc : Continuous F := e.continuous.comp D12Complex.continuous_sphereFinite
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : F z ∈ k.source
  · have hsm := hφ.contDiffAt.comp z (germ_smooth (holomorphic_plane_coordinate_change he c hz))
    apply hsm.congr_of_eventuallyEq
    filter_upwards [hFc.continuousAt ((coordinate_open c).mem_nhds hz)] with w hw
    change k.source.indicator (φ ∘ k) (F w) = φ (k (F w))
    rw [Set.indicator_of_mem (show F w ∈ k.source from hw)]
    rfl
  · have hK : IsCompact (k.symm '' tsupport φ) :=
      hk.image (coordinate_inverse_continuous c)
    have hout : F z ∉ k.symm '' tsupport φ := by
      rintro ⟨w, _, heq⟩
      have htarget : w ∈ k.target := by cases c <;> exact mem_univ w
      exact hz (heq ▸ k.map_target htarget)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hFc.continuousAt (hK.isClosed.isOpen_compl.mem_nhds hout)] with w hw
    by_cases hw' : F w ∈ k.source
    · change k.source.indicator (φ ∘ k) (F w) = 0
      rw [indicator_of_mem hw']
      change φ (k (F w)) = 0
      apply image_eq_zero_of_notMem_tsupport
      exact fun h => hw ⟨k (F w), h, k.left_inv hw'⟩
    · exact indicator_of_notMem hw' _

private theorem mobiusPlane_coordinatePair (e : S ≃ₜ S)
    (he : D12Complex.SphereHolomorphicOn univ e)
    (hei : D12Complex.SphereHolomorphicOn univ e.symm)
    (c : SphereCoordinate) (W : Set S) (hW : IsOpen W) :
    let F := fun z : ℂ => e (sphereFinite z)
    let k := sphereCoordinate c
    let V := W ∩ ({e sphereInfty}ᶜ ∩ k.source)
    D12Complex.BiholomorphicPair (F ⁻¹' V) (sphereChartRegion c V)
      (k ∘ F) (sphereCoordinate .finite ∘ e.symm ∘ k.symm) := by
  intro F k V
  let b := sphereCoordinate .finite
  let J := b ∘ e.symm ∘ k.symm
  have hV : IsOpen V := hW.inter (isClosed_singleton.isOpen_compl.inter (coordinate_open c))
  have hFo : IsOpen (F ⁻¹' V) := hV.preimage (e.continuous.comp D12Complex.continuous_sphereFinite)
  have hJ (p : S) (hp : p ∈ V) : e.symm p ∈ b.source := by
    intro h
    exact hp.2.1 ((e.apply_symm_apply p).symm.trans (congrArg e h))
  have hleft (w : ℂ) (hw : F w ∈ V) : J (k (F w)) = w := by
    change b (e.symm (k.symm (k (e (sphereFinite w))))) = w
    rw [k.left_inv hw.2.2, e.symm_apply_apply]
    exact b.right_inv (mem_univ w)
  have hright (w : ℂ) (hw : w ∈ sphereChartRegion c V) : F (J w) = k.symm w := by
    change e (b.symm (b (e.symm (k.symm w)))) = k.symm w
    rw [b.left_inv (hJ _ hw.2), e.apply_symm_apply]
  refine ⟨⟨hFo, ?_⟩, ⟨Harmonic.chartRegionOpen _ hV c, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨O, hwO, _, hO⟩ := holomorphic_plane_coordinate_change he c hw.2.2
    exact hO w hwO
  · intro w hw
    have hh := (sphereHolomorphicAt_iff_charts e.symm (k.symm w) c .finite
      (k.map_target hw.1) (hJ _ hw.2)).mp (hei.2 _ (mem_univ _))
    have h := hh.2
    rw [k.right_inv hw.1] at h
    obtain ⟨O, hwO, _, hO⟩ := h
    exact hO w hwO
  · intro w hw
    exact chart_mem hw hw.2.2
  · intro w hw
    change F (J w) ∈ V
    rw [hright w hw]
    exact hw.2
  · exact hleft
  · intro w hw
    change k (F (J w)) = w
    rw [hright w hw, k.right_inv hw.1]

open private spherePoleInChart restrict_pole normalized_distribution from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic

/-- The logarithmic singularity has the same unit coefficient in the
plane coordinate about any projection point other than the pole. -/
theorem sphereLogPole_mobiusPlane {e : S ≃ₜ S}
    (he : D12Complex.SphereHolomorphicOn univ e)
    (hei : D12Complex.SphereHolomorphicOn univ e.symm)
    {W : Set S} {a : ℂ} {u : S → ℝ} (hW : IsOpen W) (ha : e (sphereFinite a) ∈ W)
    (hp : HasSphereLogPole W (e (sphereFinite a)) u) :
    D12Complex.HasNormalizedLogPole ((fun z => e (sphereFinite z)) ⁻¹' W)
      a (fun z => u (e (sphereFinite z))) := by
  let F : ℂ → S := fun z => e (sphereFinite z)
  obtain ⟨c, hc⟩ := coordinate_exists (F a)
  let k := sphereCoordinate c
  let V := W ∩ ({e sphereInfty}ᶜ ∩ k.source)
  have hV : IsOpen V := hW.inter (isClosed_singleton.isOpen_compl.inter (coordinate_open c))
  have haV : F a ∈ V := ⟨ha, fun h => OnePoint.coe_ne_infty a (e.injective h), hc⟩
  have hb := restrict_pole (spherePoleInChart hW ha hp hc) (Harmonic.chartRegionOpen _ hV c)
    (chart_mem haV hc)
  have hpair := mobiusPlane_coordinatePair e he hei c W hW
  obtain ⟨N, q, haN, hNV, hq, hqn, hfac⟩ :=
    D12Complex.biholomorphic_local_factor hpair (show a ∈ F ⁻¹' V from haV)
  obtain ⟨r, hr, hsub, H, hH, hHval⟩ :=
    D12Complex.GreenConformal.normalized_pole_pullback_of_factorization
      hpair (show a ∈ F ⁻¹' V from haV) haN hNV hq hqn hfac hb
  refine ⟨r, hr, fun z hz => (hsub hz).1, H, hH, ?_⟩
  intro z hz
  have hh := hHval hz
  change H z = u (k.symm (k (F z))) + _ at hh
  rwa [k.left_inv (hsub hz.1).2.2] at hh

/-- Bulk pairing with a canonical chart test can be computed instead
in a Möbius chart containing the integration domain. -/
theorem sphereChartTest_integral_mobiusPlane (e : S ≃ₜ S)
    (he : D12Complex.SphereHolomorphicOn univ e)
    (hei : D12Complex.SphereHolomorphicOn univ e.symm)
    (c : SphereCoordinate) {W : Set S} (hW : IsOpen W)
    (hW' : e sphereInfty ∉ W) (u : S → ℝ)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ z in sphereChartRegion c W, u ((sphereCoordinate c).symm z) *
      coordinateLaplacian φ z ∂planeArea) =
    ∫ z in (fun w => e (sphereFinite w)) ⁻¹' W, u (e (sphereFinite z)) *
      coordinateLaplacian (fun w => sphereChartTest c φ (e (sphereFinite w))) z ∂planeArea := by
  classical
  let F : ℂ → S := fun z => e (sphereFinite z)
  let k := sphereCoordinate c
  let ψ : ℂ → ℝ := fun z => sphereChartTest c φ (F z)
  let V := W ∩ ({e sphereInfty}ᶜ ∩ k.source)
  let A := F ⁻¹' V
  let B := sphereChartRegion c V
  let P := F ⁻¹' W
  have hpair := mobiusPlane_coordinatePair e he hei c W hW
  have hB : B = sphereChartRegion c W := by
    ext z
    constructor
    · exact fun hz => ⟨hz.1, hz.2.1⟩
    · intro hz
      refine ⟨hz.1, hz.2, ?_, k.map_target hz.1⟩
      exact fun h => hW' (h ▸ hz.2)
  have himage : (k ∘ F) '' A = B := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hpair.2.2.1 hw
    · intro hz
      exact ⟨_, hpair.2.2.2.1 hz, hpair.2.2.2.2.2 hz⟩
  have hPh : IsOpen P := hW.preimage (e.continuous.comp D12Complex.continuous_sphereFinite)
  have hΔ (z : ℂ) (hz : z ∈ A) : coordinateLaplacian (φ ∘ k ∘ F) z = coordinateLaplacian ψ z := by
    apply laplacian_congr_nhds
    · exact ((hφ.of_le (by norm_num)).contDiffAt).comp z
        ((germ_smooth (holomorphic_plane_coordinate_change he c hz.2.2)).of_le (by norm_num))
    · filter_upwards [(e.continuous.comp D12Complex.continuous_sphereFinite).continuousAt
        ((coordinate_open c).mem_nhds hz.2.2)] with w hw
      change φ (k (F w)) = k.source.indicator (φ ∘ k) (F w)
      rw [Set.indicator_of_mem (show F w ∈ k.source from hw)]
      rfl
  have hout (z : ℂ) (hz : z ∈ P \ A) : coordinateLaplacian ψ z = 0 := by
    have hz' : F z ∉ k.source := fun hh => hz.2
      ⟨hz.1, fun h => hW' (h ▸ hz.1), hh⟩
    have hK : IsCompact (k.symm '' tsupport φ) := hk.image (coordinate_inverse_continuous c)
    have hzK : F z ∉ k.symm '' tsupport φ := by
      rintro ⟨w, _, heq⟩
      have htarget : w ∈ k.target := by cases c <;> exact mem_univ w
      exact hz' (heq ▸ k.map_target htarget)
    have heq : (fun _ : ℂ => (0 : ℝ)) =ᶠ[𝓝 z] ψ := by
      filter_upwards [(e.continuous.comp D12Complex.continuous_sphereFinite).continuousAt
        (hK.isClosed.isOpen_compl.mem_nhds hzK)] with w hw
      by_cases hw' : F w ∈ k.source
      · change 0 = k.source.indicator (φ ∘ k) (F w)
        rw [indicator_of_mem hw']
        change 0 = φ (k (F w))
        exact (image_eq_zero_of_notMem_tsupport (fun h => hw ⟨_, h, k.left_inv hw'⟩)).symm
      · exact (indicator_of_notMem hw' (φ ∘ (k : S → ℂ))).symm
    rw [← laplacian_congr_nhds contDiffAt_const heq]
    simp [coordinateLaplacian, D12Complex.partialX, D12Complex.partialY]
  change (∫ z in sphereChartRegion c W, u (k.symm z) * _ ∂planeArea) =
    ∫ z in P, u (F z) * coordinateLaplacian ψ z ∂planeArea
  rw [← hB, ← himage, conformal_integral_laplacian hpair.1.1 hpair.2.1.1 hpair.1
    hpair.2.2.2.2.1.injOn hpair.2.2.1 ((hφ.of_le (by norm_num)).contDiffOn)]
  calc
    _ = ∫ z in A, u (F z) * coordinateLaplacian ψ z ∂planeArea := by
      apply setIntegral_congr_fun hpair.1.1.measurableSet
      intro z hz
      dsimp only [Function.comp_apply]
      rw [k.left_inv hz.2.2, hΔ z hz]
    _ = _ := (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hPh.measurableSet
      (fun _ hz => hz.1) (fun z hz => by simp [hout z hz])).symm

open private sphere_harmonic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Superlevels

private theorem sphere_logPole_sub_const {W : Set S} {x : S} {G : S → ℝ}
    (hW : IsOpen W) (h : HasSphereLogPole W x G) (t : ℝ) :
    HasSphereLogPole W x (fun p => G p - t) := by
  obtain ⟨c, hc, r, hr, hsub, g, hg, heq⟩ := h
  have hconst := (sphere_harmonic_const W hW t).2 c
  have hct := D12Complex.HarmonicRemovable.harmonicOn_mono hconst Metric.isOpen_ball hsub
  refine ⟨c, hc, r, hr, hsub, fun z => g z - t,
    D12Complex.HarmonicRemovable.harmonicOn_sub hg hct, ?_⟩
  intro z hz
  have he := heq hz
  change g z = G ((sphereCoordinate c).symm z) + _ at he
  change g z - t = G ((sphereCoordinate c).symm z) - t + _
  rw [he]
  ring

/-- The planar Green identities apply to the untruncated correction
`G - t` in the projected region and on a neighborhood of its boundary. -/
theorem greenRegularRegion_planarData {U : Set S} {x : S} {t : ℝ}
    (hU : HasBoundaryVanishingGreen U x) (ht : 0 < t) (hreg : t ∉ greenCriticalHeights U x)
    {e : S ≃ₜ S} (he : D12Complex.SphereHolomorphicOn univ e)
    (hei : D12Complex.SphereHolomorphicOn univ e.symm)
    (hex : e sphereInfty ∉ closure (greenSuperlevel U x t))
    (D : GreenRegionData)
    (hdom : D.domain = (fun p : Plane => e (sphereFinite (coordinates p))) ⁻¹' greenSuperlevel U x t) :
    let F := fun z : ℂ => e (sphereFinite z)
    let u := fun z : ℂ => sphereGreen U x (F z) - t
    ∃ a ∈ coordinates '' D.domain, F a = x ∧
      ∃ O : Set ℂ, IsOpen O ∧ coordinates '' closure D.domain \ {a} ⊆ O ∧
        ContDiffOn ℝ ∞ u O ∧ LocallyIntegrable u planeArea ∧
        HasPlaneGreenLaplacian (coordinates '' D.domain) a u ∧
        (∀ z ∈ (coordinates '' D.domain) ∩ O, coordinateLaplacian u z = 0) ∧
        EqOn u 0 (coordinates '' frontier D.domain) ∧
        ∀ z ∈ (coordinates '' D.domain) ∩ O, 0 ≤ u z := by
  intro F u
  let A := greenSuperlevel U x t
  let C := connectedComponentIn U x
  let O := F ⁻¹' (C \ {x})
  have hF : Topology.IsOpenEmbedding F := e.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  obtain ⟨hx, hA, _, _, hAC⟩ := greenSuperlevel_domain U x t hU ht
  have hxx : e.symm x ≠ sphereInfty := fun h => hex (by rw [← h, e.apply_symm_apply]; exact subset_closure hx)
  obtain ⟨a, ha⟩ : ∃ a : ℂ, e.symm x = sphereFinite a := by
    rcases D12Complex.sphere_eq_infty_or_finite (e.symm x) with h | ⟨a, h⟩
    · exact False.elim (hxx h)
    · exact ⟨a, h⟩
  have hax : F a = x := by
    change e (sphereFinite a) = x
    rw [← ha, e.apply_symm_apply]
  have hchart : coordinates '' D.domain = F ⁻¹' A := by
    ext z
    rw [hdom]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hz
      refine ⟨coordinates.symm z, ?_, coordinates.apply_symm_apply z⟩
      change F (coordinates (coordinates.symm z)) ∈ A
      rw [coordinates.apply_symm_apply]
      exact hz
  have haA : a ∈ F ⁻¹' A := show F a ∈ A by rw [hax]; exact hx
  have hproj_cl {z : ℂ} (hz : z ∈ coordinates '' closure D.domain) : F z ∈ closure A := by
    obtain ⟨p, hp, rfl⟩ := hz
    have hemb : Topology.IsOpenEmbedding (F ∘ coordinates) :=
      hF.comp coordinates.toHomeomorph.isOpenEmbedding
    rw [hdom] at hp
    change p ∈ closure ((F ∘ coordinates) ⁻¹' A) at hp
    rw [← hemb.isOpenMap.preimage_closure_eq_closure_preimage hemb.continuous] at hp
    exact hp
  have hOa : coordinates '' closure D.domain \ {a} ⊆ O := by
    intro z hz
    exact ⟨hAC (hproj_cl hz.1), fun heq => hz.2 (hF.injective (heq.trans hax.symm))⟩
  have hleast := (sphereGreen_isLeast hU.1).1
  have hGc : SphereHarmonicOn (C \ {x}) (fun p => sphereGreen U x p - t) :=
    sphere_harmonic_sub hleast.2.2.1 (sphere_harmonic_const _ hleast.2.2.1.1 t)
  have hGp := sphere_logPole_sub_const hleast.1 hleast.2.2.2.1 t
  have hO : IsOpen O := hGc.1.preimage hF.continuous
  have hplan : D12Complex.HarmonicOn O u := sphereHarmonicOn_mobiusPlane he hGc
  have hsub : (F ⁻¹' A) \ {a} ⊆ O := by
    intro z hz
    exact ⟨hAC (subset_closure hz.1), fun heq => hz.2 (hF.injective (heq.trans hax.symm))⟩
  have hAo : IsOpen (F ⁻¹' A) := hA.preimage hF.continuous
  have hGp' : HasSphereLogPole C (F a) (fun p => sphereGreen U x p - t) := by
    rw [hax]
    exact hGp
  have hPole : D12Complex.HasNormalizedLogPole (F ⁻¹' A) a u :=
    restrict_pole (sphereLogPole_mobiusPlane he hei hleast.1
      (hAC (subset_closure haA)) hGp') hAo haA
  have hLap := normalized_distribution hAo haA
    (D12Complex.HarmonicRemovable.harmonicOn_mono hplan (hAo.sdiff isClosed_singleton) hsub) hPole
  have hli : LocallyIntegrable u planeArea := by
    apply locallyIntegrableOn_univ.mp
    have hcont : ContinuousOn u {a}ᶜ :=
      (hU.2.sub continuousOn_const).comp hF.continuous.continuousOn
        (fun z hz heq => hz (hF.injective (heq.trans hax.symm)))
    have hloc : LocallyIntegrableOn u {a}ᶜ planeArea := by
      change LocallyIntegrableOn u {a}ᶜ (volume : Measure ℂ)
      exact hcont.locallyIntegrableOn isClosed_singleton.isOpen_compl.measurableSet
    intro z _
    by_cases hz : z = a
    · subst z
      exact (hLap.1 a haA).filter_mono (by rw [hAo.nhdsWithin_eq haA, nhdsWithin_univ])
    · exact (hloc z hz).filter_mono
        (by rw [isClosed_singleton.isOpen_compl.nhdsWithin_eq hz, nhdsWithin_univ])
  refine ⟨a, hchart.symm ▸ haA, hax, O, hO, hOa, D12Complex.LocalConjugateRegularity.harmonic_smooth _ _ hplan,
    hli, hchart.symm ▸ hLap, fun z hz => hplan.2.2 z hz.2, ?_, ?_⟩
  · rintro z ⟨p, hp, rfl⟩
    have hemb : Topology.IsOpenEmbedding (F ∘ coordinates) :=
      hF.comp coordinates.toHomeomorph.isOpenEmbedding
    rw [hdom] at hp
    change p ∈ frontier ((F ∘ coordinates) ⁻¹' A) at hp
    rw [← hemb.isOpenMap.preimage_frontier_eq_frontier_preimage hemb.continuous] at hp
    change F (coordinates p) ∈ frontier (greenSuperlevel U x t) at hp
    rw [greenRegularSuperlevel_frontier_eq hU ht hreg] at hp
    exact sub_eq_zero.mpr hp.2
  · intro z hz
    rw [hchart] at hz
    exact sub_nonneg.mpr ((mem_superlevel_off_pole ht.le hz.2.2).mp hz.1).le

open private coordinates_apply from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.GreenFormula

private def planeCoordinatesIsometry : Plane ≃ₗᵢ[ℝ] ℂ :=
  { coordinates.toLinearEquiv with
    norm_map' := fun v => by
      have h : ‖coordinates v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [Complex.sq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [coordinates_apply, Complex.normSq_apply, Real.norm_eq_abs, pow_two]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h }

private theorem projected_fluxDensity {e : S ≃ₜ S}
    (he : D12Complex.SphereHolomorphicOn univ e) {W : Set S} {G : S → ℝ}
    (hG : SphereHarmonicOn W G) {γ : C(ParameterCircle, S)} {c : RegularJordanCurve}
    (hjoins : c.joins = ∅) (hγW : range γ ⊆ W)
    (hproj : ∀ q, γ q = e (sphereFinite (coordinates (c.parametrization q))))
    (t s : ℝ) :
    fluxDensity G γ s =
      ‖fderiv ℝ (fun z : Plane => G (e (sphereFinite (coordinates z))) - t)
        (realLift c.parametrization s)‖ * ‖deriv (realLift c.parametrization) s‖ / (2 * Real.pi) := by
  classical
  let p := γ (s : ParameterCircle)
  let d : SphereCoordinate := if p = sphereInfty then .reciprocal else .finite
  let k := sphereCoordinate d
  let F : ℂ → S := fun z => e (sphereFinite z)
  let b : ℝ → Plane := realLift c.parametrization
  let β : ℝ → ℂ := coordinates ∘ b
  let a := β s
  let f : ℂ → ℂ := k ∘ F
  let g : ℂ → ℝ := G ∘ k.symm
  have hpa : F a = p := (hproj (s : ParameterCircle)).symm
  have hsrc : p ∈ k.source := by
    dsimp only [k, d]
    split
    · rename_i h
      change p ≠ sphereFinite 0
      rw [h]
      exact OnePoint.infty_ne_coe 0
    · assumption
  have hsrc' : F a ∈ k.source := hpa.symm ▸ hsrc
  obtain ⟨N, ha, _, hN⟩ := holomorphic_plane_coordinate_change he d hsrc'
  have hf : HasDerivAt f (deriv f a) a := (hN a ha).hasDerivAt
  have hgp : DifferentiableAt ℝ g (f a) := by
    have hz := chart_mem (hγW (show p ∈ range γ from ⟨_, rfl⟩)) hsrc
    have hreg := D12Complex.LocalConjugateRegularity.harmonic_smooth _ _ (hG.2 d)
    have hdiff := (hreg.contDiffAt ((Harmonic.chartRegionOpen _ hG.1 d).mem_nhds hz)).differentiableAt (by simp)
    simpa only [f, Function.comp_apply, hpa] using hdiff
  have hb : DifferentiableAt ℝ b s :=
    (c.smooth_off_joins s (by rw [hjoins]; simp)).differentiableAt (by simp)
  have hβ : HasDerivAt β (coordinates (deriv b s)) s :=
    coordinates.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hb.hasDerivAt
  have hder : ‖deriv β s‖ = ‖deriv b s‖ := by
    rw [hβ.deriv]
    exact planeCoordinatesIsometry.norm_map _
  have hcomp : (fun z => G (F z)) =ᶠ[𝓝 a] g ∘ f := by
    filter_upwards [(e.continuous.comp D12Complex.continuous_sphereFinite).continuousAt
      ((coordinate_open d).mem_nhds hsrc')] with z hz
    change G (F z) = G (k.symm (k (F z)))
    rw [k.left_inv (show F z ∈ k.source from hz)]
  have hgF : DifferentiableAt ℝ (fun z => G (F z)) a :=
    (hgp.comp a (real_fderiv_of_complex hf).differentiableAt).congr_of_eventuallyEq hcomp
  have hnorm :
      ‖fderiv ℝ (fun z : Plane => G (F (coordinates z)) - t) (b s)‖ =
        ‖fderiv ℝ (g ∘ f) a‖ := by
    rw [fderiv_sub_const]
    have hdiff := hgF.hasFDerivAt.comp (b s) coordinates.toContinuousLinearMap.hasFDerivAt
    rw [show fderiv ℝ (fun z : Plane => G (F (coordinates z))) (b s) =
      (fderiv ℝ (fun z => G (F z)) a).comp coordinates.toContinuousLinearMap from hdiff.fderiv]
    change ‖(fderiv ℝ (fun z => G (F z)) a).comp (planeCoordinatesIsometry : Plane →L[ℝ] ℂ)‖ = _
    rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, hcomp.fderiv_eq]
  have hcurve : (fun r : ℝ => k (γ (r : ParameterCircle))) = f ∘ β :=
    funext fun r => congrArg k (hproj (r : ParameterCircle))
  change ‖fderiv ℝ g (k p)‖ * ‖deriv (fun r : ℝ => k (γ (r : ParameterCircle))) s‖ /
    (2 * Real.pi) = _
  rw [hcurve, hnorm, ← hder, ← show f a = k p from congrArg k hpa]
  rw [conformal_flux_density (γ := β) hf hgp hβ.differentiableAt]

private theorem flux_integrals {n : ℕ} (G : S → ℝ) (γ : Fin n → C(ParameterCircle, S))
    (hc : ∀ i, Continuous (fluxDensity G (γ i))) :
    (boundaryFluxMeasure G γ univ =
      ENNReal.ofReal (∑ i, ∫ s in (0 : ℝ)..1, fluxDensity G (γ i) s)) ∧
    (∀ {h : S → ℝ}, Measurable h → (∀ i, Continuous (fun s : ℝ => h (γ i (s : ParameterCircle)))) →
      (∫ p, h p ∂boundaryFluxMeasure G γ) =
      ∑ i, ∫ s in (0 : ℝ)..1, h (γ i (s : ParameterCircle)) * fluxDensity G (γ i) s) := by
  classical
  let d (i : Fin n) := fluxDensity G (γ i)
  let ρ (i : Fin n) := (volume.restrict (Icc (0 : ℝ) 1)).withDensity (ENNReal.ofReal ∘ d i)
  let f (i : Fin n) (s : ℝ) := γ i (s : ParameterCircle)
  have hfm (i) : Measurable (f i) := flux_loop_measurable (γ i)
  have hdint (i) : IntegrableOn (d i) (Icc (0 : ℝ) 1) volume :=
    (hc i).continuousOn.integrableOn_compact isCompact_Icc
  have hnn (i) (s : ℝ) : 0 ≤ d i s := fluxDensity_nonneg G _ _
  constructor
  · change (∑ i, Measure.map (f i) (ρ i)) univ = _
    rw [Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg
      (fun i _ => intervalIntegral.integral_nonneg zero_le_one (fun s _ => hnn i s))]
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.map_apply (hfm i) MeasurableSet.univ, preimage_univ,
      intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    change (ρ i) univ = _
    dsimp only [ρ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal (hdint i) (.of_forall (hnn i))]
    rfl
  · intro h hm hh
    change (∫ p, h p ∂(∑ i, Measure.map (f i) (ρ i))) = _
    have hci (i) : IntegrableOn (fun s => d i s * h (f i s)) (Icc (0 : ℝ) 1) volume :=
      ((hc i).mul (hh i)).continuousOn.integrableOn_compact isCompact_Icc
    have hdi (i) : Integrable (h ∘ f i) (ρ i) := by
      change Integrable (h ∘ f i) ((volume.restrict (Icc (0 : ℝ) 1)).withDensity
        (fun s => ENNReal.ofReal (fluxDensity G (γ i) s)))
      rw [integrable_withDensity_iff_integrable_smul₀'
        ((hc i).measurable.ennreal_ofReal.aemeasurable) (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
      exact (hci i).congr (.of_forall fun s => by
        change d i s * h (f i s) = (ENNReal.ofReal (d i s)).toReal * h (f i s)
        rw [ENNReal.toReal_ofReal (hnn i s)])
    rw [integral_finsetSum_measure (fun i _ =>
      (integrable_map_measure hm.aestronglyMeasurable (hfm i).aemeasurable).mpr (hdi i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_map (hfm i).aemeasurable hm.aestronglyMeasurable]
    change (∫ s, h (f i s) ∂((volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun s => ENNReal.ofReal (fluxDensity G (γ i) s)))) = _
    rw [integral_withDensity_eq_integral_toReal_smul ((hc i).measurable.ennreal_ofReal)
        (.of_forall (fun _ => ENNReal.ofReal_lt_top)),
      intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards with s
    change (ENNReal.ofReal (d i s)).toReal * h (f i s) = h (f i s) * d i s
    rw [ENNReal.toReal_ofReal (hnn i s), mul_comm]

private theorem greenRegularCharge_projected (U : Set S) (x : S) (t : ℝ)
    (hU : HasBoundaryVanishingGreen U x) (ht : 0 < t) (hreg : t ∉ greenCriticalHeights U x) :
    ∃ (μ : Measure S) (n : ℕ) (γ : Fin n → C(ParameterCircle, S)),
      (∀ i, SuperlevelsSpec.SmoothRegularSphereLoop (γ i)) ∧
      Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
      frontier (greenSuperlevel U x t) = ⋃ i, range (γ i) ∧
      μ = boundaryFluxMeasure (sphereGreen U x) γ ∧ IsGreenHarmonicMeasure U x t μ ∧
      ∃ (e : S ≃ₜ S) (a : ℂ),
        D12Complex.SphereHolomorphicOn univ e ∧ D12Complex.SphereHolomorphicOn univ e.symm ∧
        e sphereInfty ∉ closure (greenSuperlevel U x t) ∧ e (sphereFinite a) = x ∧
        ∀ (H : ℂ → ℝ) (h : S → ℝ), ContDiff ℝ ∞ H → HasCompactSupport H →
          Measurable h →
          (∀ z ∈ (fun z => e (sphereFinite z)) ⁻¹' closure (greenSuperlevel U x t),
            H z = h (e (sphereFinite z))) →
          (∀ z ∈ (fun z => e (sphereFinite z)) ⁻¹' greenSuperlevel U x t,
            0 ≤ coordinateLaplacian H z) →
          h x ≤ ∫ p, h p ∂μ := by
  classical
  let A := greenSuperlevel U x t
  obtain ⟨e, D, he, hei, hex, hdom, γ, hγ, hd, hf, hproj, hj⟩ :=
    greenRegularRegion_mobius hU ht hreg
  obtain ⟨a, ha, hax, O, hO, hOa, hu, hul, hpole, hΔ, hzero, hpos⟩ :=
    greenRegularRegion_planarData hU ht hreg he hei hex D hdom
  let F : ℂ → S := fun z => e (sphereFinite z)
  let u : ℂ → ℝ := fun z => sphereGreen U x (F z) - t
  let μ := boundaryFluxMeasure (sphereGreen U x) γ
  let b (j : Fin D.boundaryCount) := realLift (D.curve j).parametrization
  let w (j : Fin D.boundaryCount) (s : ℝ) :=
    ‖fderiv ℝ (u ∘ coordinates) (b j s)‖ * ‖deriv (b j) s‖
  have hb (j) (s : ℝ) : b j s ∈ frontier D.domain :=
    D.frontier_eq.symm ▸ mem_iUnion_of_mem j ⟨(s : ParameterCircle), rfl⟩
  have hO' (j) (s : ℝ) : coordinates (b j s) ∈ O := by
    refine hOa ⟨⟨_, frontier_subset_closure (hb j s), rfl⟩, ?_⟩
    rintro h
    obtain ⟨p, hp, heq⟩ := ha
    exact (hb j s).2 (D.open_domain.interior_eq.symm ▸
      (coordinates.injective (heq.trans h.symm) ▸ hp))
  have hH := (sphereGreen_isLeast hU.1).1.2.2.1
  have hflux (j) (s : ℝ) : fluxDensity (sphereGreen U x) (γ j) s = w j s / (2 * Real.pi) :=
    projected_fluxDensity he hH (hj j)
      (fun p hp => (greenRegularSuperlevel_frontier_eq hU ht hreg ▸
        (hf.symm ▸ mem_iUnion_of_mem j hp)).1)
      (hproj j) t s
  have hw (j) : Continuous (w j) := by
    have hb' : ContDiff ℝ ∞ (b j) := contDiff_iff_contDiffAt.mpr
      (fun s => (D.curve j).smooth_off_joins s (by rw [hj]; simp))
    have hOp : IsOpen (coordinates ⁻¹' O) := hO.preimage coordinates.continuous
    have huc : ContDiffOn ℝ ∞ (u ∘ coordinates) (coordinates ⁻¹' O) :=
      hu.comp coordinates.contDiff.contDiffOn (fun _ hz => hz)
    exact ((huc.continuousOn_fderiv_of_isOpen hOp (by simp)).comp_continuous
      hb'.continuous (hO' j)).norm.mul (hb'.continuous_deriv (by simp)).norm
  have hfc (j) : Continuous (fluxDensity (sphereGreen U x) (γ j)) :=
    (funext (hflux j)).symm ▸ (hw j).div_const (2 * Real.pi)
  obtain ⟨hmass, hfluxint⟩ := flux_integrals _ _ hfc
  have ht₀ : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hmass' := greenBoundaryFlux_total D hj ha hO hOa hu hul hpole hΔ hzero hpos
  have hmassEq : μ univ = 1 := by
    change boundaryFluxMeasure (sphereGreen U x) γ univ = 1
    rw [hmass]
    simp_rw [hflux, div_eq_mul_inv, intervalIntegral.integral_mul_const]
    rw [← Finset.sum_mul, show (∑ j, ∫ s in (0 : ℝ)..1, w j s) = _ from rfl, hmass',
      mul_inv_cancel₀ ht₀, ENNReal.ofReal_one]
  let : IsProbabilityMeasure μ := ⟨hmassEq⟩
  have hsupp := flux_supported (sphereGreen U x) γ isClosed_frontier
    (fun j p hp => hf.symm ▸ mem_iUnion_of_mem j hp)
  have hDchart : coordinates '' D.domain = F ⁻¹' A := by
    ext z
    rw [hdom]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hz
      refine ⟨coordinates.symm z, ?_, coordinates.apply_symm_apply z⟩
      change F (coordinates (coordinates.symm z)) ∈ A
      rw [coordinates.apply_symm_apply]
      exact hz
  have hbcl (j : Fin D.boundaryCount) (s : ℝ) : F (coordinates (b j s)) ∈ closure A := by
    have hb' : γ j (s : ParameterCircle) ∈ frontier A := hf.symm ▸ mem_iUnion_of_mem j ⟨_, rfl⟩
    rw [hproj j] at hb'
    exact frontier_subset_closure hb'
  refine ⟨μ, D.boundaryCount, γ, hγ, hd, hf, rfl,
    ⟨‹IsProbabilityMeasure μ›, hsupp, ?_⟩, ?_⟩
  swap
  · refine ⟨e, a, he, hei, hex, hax, ?_⟩
    intro H h hH hHk hm hmatch hsubharmonic
    have hmatch' (j : Fin D.boundaryCount) (s : ℝ) : h (γ j (s : ParameterCircle)) =
        H (coordinates (b j s)) := by
      rw [hproj j]
      exact (hmatch _ (hbcl j s)).symm
    have hcont (j : Fin D.boundaryCount) : Continuous (fun s : ℝ => h (γ j (s : ParameterCircle))) := by
      simp_rw [hmatch']
      exact hH.continuous.comp (coordinates.continuous.comp
        (contDiff_iff_contDiffAt.mpr (fun s =>
          (D.curve j).smooth_off_joins s (by rw [hj]; simp))).continuous)
    have hI := hfluxint hm hcont
    have hI' : (∫ p, h p ∂μ) = (∑ j, ∫ s in (0 : ℝ)..1, H (coordinates (b j s)) * w j s) /
        (2 * Real.pi) := by
      rw [hI, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_congr
      intro s _
      simp only [hmatch', hflux, div_eq_mul_inv, mul_assoc]
    have haA : a ∈ F ⁻¹' A := hDchart ▸ ha
    have hhx := hmatch a (subset_closure haA)
    change H a = h (F a) at hhx
    have hbulk : 0 ≤ ∫ z in coordinates '' D.domain,
        u z * coordinateLaplacian H z ∂planeArea := by
      apply integral_nonneg_of_ae
      have hne : ∀ᵐ z ∂planeArea, z ≠ a := by
        change ∀ᵐ z ∂(volume : Measure ℂ), z ∉ ({a} : Set ℂ)
        rw [ae_iff]
        simp
      filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem
        (coordinates.toHomeomorph.isOpenMap _ D.open_domain).measurableSet] with z hza hz
      exact mul_nonneg (hpos z ⟨hz, hOa ⟨image_mono subset_closure hz, hza⟩⟩)
        (hsubharmonic z (hDchart ▸ hz))
    have hGvol : (∫ z in coordinates '' D.domain, u z * coordinateLaplacian H z ∂planeArea) =
        (∑ j, ∫ s in (0 : ℝ)..1, H (coordinates (b j s)) * w j s) - 2 * Real.pi * H a :=
      greenIdentity_withPole D hj ha hO hOa hu hul hpole hH hHk hΔ hzero hpos
    rw [hGvol, hhx] at hbulk
    change F a = x at hax
    rw [hax] at hbulk
    rw [hI']
    apply (le_div_iff₀ (mul_pos (by norm_num) Real.pi_pos)).mpr
    linarith
  refine ⟨isOpen_univ, ?_⟩
  intro c
  refine ⟨greenAboveHeight_locallyIntegrable hU ht c, ?_⟩
  intro φ hφ hk _
  let k := sphereCoordinate c
  let v := greenAboveHeight U x t
  let ψ : ℂ → ℝ := fun z => sphereChartTest c φ (F z)
  have hψ := smooth_sphereChartTest_mobiusPlane he c hφ hk
  have hAopen := (greenSuperlevel_domain U x t hU ht).2.1
  have hchart := hDchart
  let K := coordinates '' closure D.domain
  obtain ⟨χ, hχ, hχc, _, _, V, hV, hKV, hχ1⟩ :=
    Mollify.exists_cutoff (D.bounded_domain.isCompact_closure.image coordinates.continuous)
      isOpen_univ (subset_univ K)
  let θ : ℂ → ℝ := fun z => χ z * ψ z
  have hθ : ContDiff ℝ ∞ θ := hχ.mul hψ
  have hθk : HasCompactSupport θ := hχc.mul_right
  have hlocal (z : ℂ) (hz : z ∈ K) : θ =ᶠ[𝓝 z] ψ := by
    filter_upwards [hV.mem_nhds (hKV hz)] with q hq
    change χ q * ψ q = ψ q
    rw [hχ1 hq, Pi.one_apply, one_mul]
  have hG : (∫ z in coordinates '' D.domain, u z * coordinateLaplacian θ z ∂planeArea) =
      (∑ j, ∫ s in (0 : ℝ)..1, θ (coordinates (b j s)) * w j s) - 2 * Real.pi * θ a :=
    greenIdentity_withPole D hj ha hO hOa hu hul hpole hθ hθk hΔ hzero hpos
  have hbulk :
      (∫ z in sphereChartRegion c (univ : Set S), v (k.symm z) * coordinateLaplacian φ z ∂planeArea) =
      ∫ z in coordinates '' D.domain, u z * coordinateLaplacian θ z ∂planeArea := by
    calc
      _ = ∫ z in sphereChartRegion c A, v (k.symm z) * coordinateLaplacian φ z ∂planeArea := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (Harmonic.chartRegionOpen _ isOpen_univ c).measurableSet (fun z hz => ⟨hz.1, mem_univ _⟩)
        intro z hz
        have hzA : k.symm z ∉ A := fun h => hz.2 ⟨hz.1.1, h⟩
        change greenAboveHeight U x t (k.symm z) * coordinateLaplacian φ z = 0
        rw [greenAboveHeight_eq_zero_of_not_mem hU ht hzA, zero_mul]
      _ = ∫ z in F ⁻¹' A, v (F z) * coordinateLaplacian ψ z ∂planeArea :=
        sphereChartTest_integral_mobiusPlane e he hei c hAopen (fun h => hex (subset_closure h)) v hφ hk
      _ = _ := by
        rw [← hchart]
        apply integral_congr_ae
        have hne : ∀ᵐ z ∂planeArea, z ≠ a := by
          change ∀ᵐ z ∂(volume : Measure ℂ), z ∉ ({a} : Set ℂ)
          rw [ae_iff]
          simp
        have hAo : IsOpen (coordinates '' D.domain) :=
          coordinates.toHomeomorph.isOpenMap _ D.open_domain
        filter_upwards [ae_restrict_mem hAo.measurableSet, ae_restrict_of_ae hne] with z hz hza
        have hz' : F z ∈ A := by rwa [hchart] at hz
        have hFne : F z ≠ x := fun h => hza
          (e.injective (h.trans hax.symm) |> OnePoint.coe_injective)
        have hzpos := (mem_superlevel_off_pole ht.le hFne).mp hz'
        have hEq : v (F z) = u z := max_eq_left (sub_nonneg.mpr hzpos.le)
        rw [hEq, laplacian_congr_nhds ((hθ.of_le (by norm_num)).contDiffAt)
          (hlocal z (image_mono subset_closure hz))]
  have hm : Measurable (sphereChartTest c φ) := by
    have hcont : ContinuousOn (φ ∘ k) k.source :=
      hφ.continuous.comp_continuousOn (fun p hp =>
        (coordinate_continuousAt c p hp).continuousWithinAt)
    exact hcont.measurable_piecewise continuousOn_const (coordinate_open c).measurableSet
  have htest : (∫ p, sphereChartTest c φ p ∂μ) =
      (∑ j, ∫ s in (0 : ℝ)..1, θ (coordinates (b j s)) * w j s) / (2 * Real.pi) := by
    have hγcont (j) : Continuous (fun s : ℝ => sphereChartTest c φ (γ j (s : ParameterCircle))) := by
      have hEq : (fun s : ℝ => sphereChartTest c φ (γ j (s : ParameterCircle))) =
          ψ ∘ coordinates ∘ b j := funext fun s => congrArg _ (hproj j (s : ParameterCircle))
      rw [hEq]
      exact hψ.continuous.comp (coordinates.continuous.comp
        (contDiff_iff_contDiffAt.mpr (fun s =>
          (D.curve j).smooth_off_joins s (by rw [hj]; simp))).continuous)
    rw [hfluxint hm hγcont, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro s _
    have hθval := (hlocal _ (image_mono frontier_subset_closure ⟨_, hb j s, rfl⟩)).eq_of_nhds
    dsimp only
    rw [hflux, hθval, hproj j (s : ParameterCircle)]
    change ψ (coordinates (b j s)) * (w j s / (2 * Real.pi)) =
      ψ (coordinates (b j s)) * w j s * (2 * Real.pi)⁻¹
    dsimp only [w]
    rw [div_eq_mul_inv]
    ring
  have hθa : θ a = sphereChartTest c φ x := by
    rw [(hlocal a (image_mono subset_closure ha)).eq_of_nhds]
    change sphereChartTest c φ (F a) = _
    exact congrArg (sphereChartTest c φ) hax
  have jint (ρ : Measure S) [IsFiniteMeasure ρ] :
      ρ.toSignedMeasure.Integrable (sphereChartTest c φ) := by
    change Integrable _ ρ.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact integrable_sphereChartTest c ρ hφ.continuous hk
  change -(∫ z in sphereChartRegion c (univ : Set S), v (k.symm z) *
    coordinateLaplacian φ z ∂planeArea) / (2 * Real.pi) = _
  rw [hbulk, hG, hθa, VectorMeasure.integral_sub_vectorMeasure (jint (Measure.dirac x)) (jint μ),
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure, integral_dirac, htest]
  field_simp [ht₀]
  ring

theorem greenRegularCharge : ChargeRegularSpec.greenRegularCharge_type := by
  intro U x t hU ht hreg
  obtain ⟨μ, n, γ, hγ, hd, hf, hflux, hcharge, _⟩ :=
    greenRegularCharge_projected U x t hU ht hreg
  exact ⟨μ, n, γ, hγ, hd, hf, hflux, hcharge⟩

open Metric
open D12Complex (CircleSubmeanOn HarmonicComparisonOn)

private theorem sphereSubharmonicOn_mobiusPlane {e : S ≃ₜ S}
    (he : D12Complex.SphereHolomorphicOn univ e)
    (hei : D12Complex.SphereHolomorphicOn univ e.symm)
    {V : Set S} {h : S → ℝ} (hh : SphereSubharmonicOn V h) :
    CircleSubmeanOn ((fun z => e (sphereFinite z)) ⁻¹' V) (fun z => h (e (sphereFinite z))) := by
  let F : ℂ → S := fun z => e (sphereFinite z)
  have hF : Topology.IsOpenEmbedding F := e.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  let P := F ⁻¹' V
  let u := h ∘ F
  suffices H : HarmonicComparisonOn P u from
    D12Complex.SubharmonicDefinition.subharmonicOn_circleSubmeanOn
      (D12Complex.SubharmonicDefinition.harmonicComparisonOn_subharmonicOn H)
  have huc : ContinuousOn u P := hh.2.1.comp hF.continuous.continuousOn (fun _ hp => hp)
  refine ⟨hh.1.preimage hF.continuous, huc, ?_⟩
  intro a R hR hsub η hηc hη hbound p hp
  by_contra hn
  let g : ℂ → ℝ := u - η
  have hgc : ContinuousOn g (closedBall a R) := (huc.mono hsub).sub hηc
  obtain ⟨z, hz, hm⟩ := (isCompact_closedBall a R).exists_isMaxOn ⟨p, hp⟩ hgc
  have hzpos : 0 < g z := (sub_pos.mpr (lt_of_not_ge hn)).trans_le (hm hp)
  let K : Set ℂ := closedBall a R ∩ g ⁻¹' {g z}
  have hKc : IsCompact K := (isCompact_closedBall a R).of_isClosed_subset
    (hgc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton) inter_subset_left
  have hKi : K ⊆ ball a R := by
    intro w hw
    by_contra hn'
    have hws : w ∈ sphere a R := le_antisymm hw.1 (le_of_not_gt hn')
    have hg : g w = g z := hw.2
    have hb : g w ≤ 0 := sub_nonpos.mpr (hbound w hws)
    exact (not_lt_of_ge (hg ▸ hb)) hzpos
  have hKo : IsOpen K := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    obtain ⟨c, hc⟩ := coordinate_exists (F w)
    let k := sphereCoordinate c
    let W := F '' ball a R
    let B := sphereChartRegion c (W ∩ ({e sphereInfty}ᶜ ∩ k.source))
    let J := sphereCoordinate .finite ∘ e.symm ∘ k.symm
    have hWo : IsOpen W := hF.isOpenMap _ isOpen_ball
    have hpair := mobiusPlane_coordinatePair e he hei c W hWo
    have hB : IsOpen B := hpair.2.1.1
    have hBsub : B ⊆ sphereChartRegion c V := by
      intro q hq
      obtain ⟨v, hv, hqv⟩ := hq.2.1
      refine ⟨hq.1, ?_⟩
      change k.symm q ∈ V
      rw [← hqv]
      exact hsub (ball_subset_closedBall hv)
    have hJ : MapsTo J B (ball a R) := by
      intro q hq
      obtain ⟨v, hv, hvq⟩ := (hpair.2.2.2.1 hq).1
      have heq : v = J q := hF.injective hvq
      rwa [← heq]
    have hJI : ∀ q ∈ B, F (J q) = k.symm q := by
      intro q hq
      have h := hpair.2.2.2.2.2 hq
      exact k.injOn (hpair.2.2.2.1 hq).2.2 (k.map_target hq.1) (h.trans (k.right_inv hq.1).symm)
    have hηB := Harmonic.harmonicPullback (ball a R) B η J hη hpair.2.1 hJ
    let gB := fun q => h (k.symm q) - η (J q)
    have hEq (q : ℂ) (hq : q ∈ B) : gB q = g (J q) := by
      change h (k.symm q) - η (J q) = h (F (J q)) - η (J q)
      rw [hJI q hq]
    have hJc : ContinuousOn J B := fun z hz =>
      (hpair.2.1.2 z hz).continuousAt.continuousWithinAt
    have hgcB : ContinuousOn gB B := ((hh.2.2 c).2.1.mono hBsub).sub
      (hηc.comp hJc fun q hq => ball_subset_closedBall (hJ hq))
    have hsubmean : ∀ (q : ℂ) (r : ℝ), 0 < r → closedBall q r ⊆ B →
        gB q ≤ Real.circleAverage gB q r := by
      intro q r hr hqr
      have hs := sphere_subset_closedBall.trans hqr
      have hhi := (((hh.2.2 c).2.1.mono hBsub).mono hs).circleIntegrable hr.le
      have hηi := ((hηc.comp hJc
        (fun q hq => ball_subset_closedBall (hJ hq))).mono hs).circleIntegrable hr.le
      change _ ≤ Real.circleAverage (fun k => (h ∘ (sphereCoordinate c).symm) k - (η ∘ J) k) q r
      rw [Real.circleAverage_fun_sub hhi hηi,
        D12Complex.MeanValueStrongPrinciple.circle_average_eq hηB hr.le hqr]
      exact sub_le_sub_right ((hh.2.2 c).2.2 q r hr (hqr.trans hBsub)) _
    have hwR : w ∈ ball a R := hKi hw
    have hwV : F w ∈ W ∩ ({e sphereInfty}ᶜ ∩ k.source) :=
      ⟨⟨w, hwR, rfl⟩, fun hp => OnePoint.coe_ne_infty w (e.injective hp), hc⟩
    have hwB : k (F w) ∈ B := chart_mem hwV hc
    have hleft : J (k (F w)) = w := hpair.2.2.2.2.1 hwV
    have hmaxB (q : ℂ) (hq : q ∈ B) : gB q ≤ gB (k (F w)) := by
      rw [hEq q hq, hEq _ hwB, hleft]
      exact (hm (ball_subset_closedBall (hJ hq))).trans_eq hw.2.symm
    obtain ⟨r, hr, hsubr, hlocr⟩ :=
      D12Complex.SubharmonicDefinition.submean_maximum_locally_constant hB hgcB hsubmean hwB hmaxB
    have hnbr : ∀ᶠ q in 𝓝 w, F q ∈ W ∩ ({e sphereInfty}ᶜ ∩ k.source) :=
      hF.continuous.continuousAt
        ((hWo.inter (isClosed_singleton.isOpen_compl.inter (coordinate_open c))).mem_nhds hwV)
    have hpre : ∀ᶠ q in 𝓝 w, k (F q) ∈ ball (k (F w)) r :=
      ((coordinate_continuousAt c _ hc).comp hF.continuous.continuousAt) (ball_mem_nhds _ hr)
    filter_upwards [hnbr, hpre] with q hq hqr
    have hleft' : J (k (F q)) = q := hpair.2.2.2.2.1 hq
    have hq' := hsubr hqr
    have hqball : q ∈ ball a R := hleft' ▸ hJ hq'
    refine ⟨ball_subset_closedBall hqball, ?_⟩
    have heq := hlocr _ hqr
    rw [hEq _ hq', hEq _ hwB, hleft', hleft] at heq
    exact heq.trans hw.2
  have hKuniv : K = univ := (show IsClopen K from ⟨hKc.isClosed, hKo⟩).eq_univ ⟨z, hz, rfl⟩
  exact NormedSpace.unbounded_univ ℝ ℂ (hKuniv ▸ hKc.isBounded)

section SubmeanSmoothing

private theorem smooth_eq_integral_translates (r : MollifySpec.radius) (g : ℂ → ℝ) (z : ℂ) :
    MollifySpec.smooth r g z = ∫ q, MollifySpec.kernel r q * g (z - q) ∂planeArea := by
  let : Measure.IsAddHaarMeasure planeArea :=
    inferInstanceAs (Measure.IsAddHaarMeasure (volume : Measure ℂ))
  change (∫ w, MollifySpec.kernel r (z - w) * g w ∂planeArea) = _
  rw [← integral_neg_eq_self (μ := planeArea)
    (f := fun q => MollifySpec.kernel r q * g (z - q))]
  rw [← integral_add_left_eq_self (μ := planeArea)
    (f := fun q => MollifySpec.kernel r (-q) * g (z - -q)) (-z)]
  apply integral_congr_ae
  filter_upwards with q
  simp [sub_eq_add_neg, add_comm]

/-- Convolution with a nonnegative radial mollifier preserves submean
comparison on circles whose entire translates fit in the original open set. -/
private theorem smooth_circle_submean {W : Set ℂ} {g : ℂ → ℝ}
    (hsub : CircleSubmeanOn W g) (hg : Continuous g) (hgk : HasCompactSupport g)
    (r : MollifySpec.radius) {z : ℂ} {R : ℝ} (hR : 0 < R)
    (hfit : closedBall z (r.1 + R) ⊆ W) :
    MollifySpec.smooth r g z ≤ Real.circleAverage (MollifySpec.smooth r g) z R := by
  let : IsLocallyFiniteMeasure planeArea :=
    inferInstanceAs (IsLocallyFiniteMeasure (volume : Measure ℂ))
  let k := MollifySpec.kernel r
  let J := Ioc (0 : ℝ) (2 * Real.pi)
  let ν : Measure ℝ := volume.restrict J
  let w : ℂ → ℝ → ℝ := fun q θ => k q * g (circleMap z R θ - q)
  have hk := Mollify.kernel_properties r
  have hkc : HasCompactSupport k :=
    (isCompact_closedBall 0 r.1).of_isClosed_subset (isClosed_tsupport _) hk.2.2.2.1
  have hki : Integrable k planeArea := hk.1.continuous.integrable_of_hasCompactSupport hkc
  obtain ⟨M, hM⟩ := hg.norm.bddAbove_range_of_hasCompactSupport (hgk.comp_left norm_zero)
  have hwi : Integrable (Function.uncurry w) (planeArea.prod ν) := by
    have hcont : Continuous (Function.uncurry w) :=
      (hk.1.continuous.comp continuous_fst).mul
        (hg.comp (((continuous_circleMap _ _).comp continuous_snd).sub continuous_fst))
    have hbd : Integrable (fun q : ℂ × ℝ => k q.1 * (M : ℝ)) (planeArea.prod ν) :=
      hki.mul_prod (integrable_const M)
    apply hbd.mono' hcont.aestronglyMeasurable
    filter_upwards with q
    change ‖k q.1 * g (circleMap z R q.2 - q.1)‖ ≤ k q.1 * M
    rw [norm_mul, Real.norm_of_nonneg (hk.2.1 q.1)]
    exact mul_le_mul_of_nonneg_left (hM (mem_range_self _)) (hk.2.1 q.1)
  have hcθ (q : ℂ) (θ : ℝ) : circleMap (z - q) R θ = circleMap z R θ - q := by
    simp only [circleMap]
    ring
  have havg : Real.circleAverage (MollifySpec.smooth r g) z R =
      ∫ q, k q * Real.circleAverage g (z - q) R ∂planeArea := by
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity)]
    simp only [smooth_eq_integral_translates, smul_eq_mul]
    change (2 * Real.pi)⁻¹ * (∫ θ, (∫ q, w q θ ∂planeArea) ∂ν) = _
    rw [← integral_integral_swap hwi, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with q
    simp only [w, integral_const_mul, Real.circleAverage_def, smul_eq_mul,
      intervalIntegral.integral_of_le (show 0 ≤ 2 * Real.pi by positivity), hcθ, ν, J]
    ring
  rw [smooth_eq_integral_translates, havg]
  have hleft : Integrable (fun q => k q * g (z - q)) planeArea :=
    (hk.1.continuous.mul (hg.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hkc.mul_right
  have hright : Integrable (fun q => k q * Real.circleAverage g (z - q) R) planeArea := by
    have hi := hwi.integral_prod_left.const_mul ((2 * Real.pi)⁻¹)
    refine hi.congr (.of_forall fun q => ?_)
    simp only [Function.uncurry, w, Real.circleAverage_def, intervalIntegral.integral_of_le (show 0 ≤ 2 * Real.pi by positivity),
      smul_eq_mul, hcθ, ν, J, integral_const_mul]
    ring
  apply integral_mono hleft hright
  intro q
  by_cases hq : q ∈ closedBall (0 : ℂ) r.1
  · apply mul_le_mul_of_nonneg_left _ (hk.2.1 q)
    apply hsub.2.2 _ _ hR
    intro p hp
    apply hfit
    rw [mem_closedBall] at hp hq ⊢
    have hdist : dist (z - q) z = dist q 0 := by
      simp [dist_eq_norm, sub_eq_add_neg, add_comm, add_left_comm]
    exact (dist_triangle p (z - q) z).trans (by rw [hdist]; linarith)
  · have hz : k q = 0 := image_eq_zero_of_notMem_tsupport
      (fun hx => hq (hk.2.2.2.1 hx))
    simp [hz]

open private directional laplacian_directional from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic

private theorem secondDeriv_nonneg_of_localMin {f : ℝ → ℝ} {a : ℝ}
    (hmin : IsLocalMin f a) (hc : ∀ᶠ t in 𝓝 a, ContinuousAt f t) :
    0 ≤ deriv (deriv f) a := by
  by_contra! hn
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_neg hn hmin.deriv_eq_zero
  have hright := deriv_neg_right_of_sign_deriv (hsign.filter_mono nhdsWithin_le_nhds)
  obtain ⟨b, hab, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hright
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff_ball.mp (hc.and hmin)
  let v := a + min (δ / 2) ((b - a) / 2)
  have hv : a < v := by
    dsimp [v]
    exact lt_add_of_pos_right _ (lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab)))
  have hvb : v < b := by dsimp [v]; linarith [min_le_right (δ / 2) ((b - a) / 2)]
  have hvδ : v - a < δ := by dsimp [v]; linarith [min_le_left (δ / 2) ((b - a) / 2)]
  have hi : Icc a v ⊆ ball a δ := by
    intro t ht
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2]
  have hanti : StrictAntiOn f (Icc a v) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun t ht => (hnear t (hi ht)).1.continuousWithinAt
    · rw [interior_Icc]
      exact fun t ht => hb ⟨ht.1, ht.2.trans hvb⟩
  exact (not_lt_of_ge (hnear v (hi ⟨hv.le, le_rfl⟩)).2)
    (hanti ⟨le_rfl, hv.le⟩ ⟨hv.le, le_rfl⟩ hv)

private theorem directional_second_nonneg_of_localMin {g : ℂ → ℝ} {z : ℂ}
    (hmin : IsLocalMin g z) (hg : ContDiffAt ℝ 2 g z) (v : ℂ) :
    0 ≤ fderiv ℝ (directional v g) z v := by
  let ℓ : ℝ → ℂ := fun t => z + t • v
  have hℓ (t : ℝ) : HasDerivAt ℓ v t := by
    simpa [ℓ] using ((hasDerivAt_id t).smul_const v).const_add z
  have hℓ0 : ℓ 0 = z := by simp [ℓ]
  have hcont : Tendsto ℓ (𝓝 0) (𝓝 z) := hℓ0 ▸ (hℓ 0).continuousAt
  have hg1 : ContDiffAt ℝ 1 (directional v g) z :=
    (hg.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  obtain ⟨U, hU, hgU⟩ := hg.contDiffOn (m := 1) (by norm_num) (by simp)
  obtain ⟨W, hWU, hWo, hzW⟩ := _root_.mem_nhds_iff.mp hU
  have hdf : deriv (g ∘ ℓ) =ᶠ[𝓝 (0 : ℝ)] (directional v g) ∘ ℓ := by
    filter_upwards [hcont (hWo.mem_nhds hzW)] with t ht
    have hh := ((hgU.mono hWU).contDiffAt (hWo.mem_nhds ht)).differentiableAt (by norm_num)
    exact (hh.hasFDerivAt.comp_hasDerivAt t (hℓ t)).deriv
  have hdf2 : HasDerivAt ((directional v g) ∘ ℓ) (fderiv ℝ (directional v g) z v) 0 := by
    have hh := (hg1.differentiableAt (by norm_num)).hasFDerivAt
    rw [← hℓ0] at hh
    simpa only [hℓ0] using hh.comp_hasDerivAt 0 (hℓ 0)
  have hm : IsLocalMin (g ∘ ℓ) 0 := by
    have hh := hcont.eventually hmin
    change ∀ᶠ t in 𝓝 (0 : ℝ), g (ℓ 0) ≤ g (ℓ t)
    rwa [hℓ0]
  have hc : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt (g ∘ ℓ) t := by
    filter_upwards [hcont (hWo.mem_nhds hzW)] with t ht
    exact ((hgU.mono hWU).contDiffAt (hWo.mem_nhds ht)).continuousAt.comp (hℓ t).continuousAt
  rw [← hdf2.deriv, ← hdf.deriv_eq]
  exact secondDeriv_nonneg_of_localMin hm hc

open private second_partial_eq from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.HarmonicFoundation
open private directional_smooth from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic

private theorem laplacian_nonneg_of_localMin {g : ℂ → ℝ} {z : ℂ}
    (hmin : IsLocalMin g z) (hg : ContDiffAt ℝ 2 g z) :
    0 ≤ coordinateLaplacian g z := by
  have h (v : ℂ) : 0 ≤ fderiv ℝ (fderiv ℝ g) z v v := by
    have hnn := directional_second_nonneg_of_localMin hmin hg v
    have hd := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    change 0 ≤ fderiv ℝ (fun y => fderiv ℝ g y v) z v at hnn
    rw [fderiv_clm_apply hd (differentiableAt_const _)] at hnn
    simpa using hnn
  obtain ⟨hX, hY⟩ := second_partial_eq g z hg
  change 0 ≤ D12Complex.partialX (D12Complex.partialX g) z +
    D12Complex.partialY (D12Complex.partialY g) z
  rw [hX, hY]
  exact add_nonneg (h _) (h _)

private theorem coordinateLaplacian_sub_at {g h : ℂ → ℝ} {z : ℂ}
    (hg : ContDiffAt ℝ 2 g z) (hh : ContDiffAt ℝ 2 h z) :
    coordinateLaplacian (g - h) z = coordinateLaplacian g z - coordinateLaplacian h z := by
  have hgh : ContDiffAt ℝ 2 (g - h) z := hg.sub hh
  rw [D12Complex.HarmonicFoundation.coordinateLaplacian_eq_laplacian _ _ hgh,
    D12Complex.HarmonicFoundation.coordinateLaplacian_eq_laplacian _ _ hg,
    D12Complex.HarmonicFoundation.coordinateLaplacian_eq_laplacian _ _ hh]
  exact hg.laplacian_sub hh

private theorem smooth_submean_laplacian_nonneg {W : Set ℂ} {g : ℂ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : CircleSubmeanOn W g) (z : ℂ) (hz : z ∈ W) :
    0 ≤ coordinateLaplacian g z := by
  by_contra! hn
  have hΔ : Continuous (coordinateLaplacian g) := by
    rw [laplacian_directional hg]
    exact (directional_smooth (directional_smooth hg)).continuous.add
      (directional_smooth (directional_smooth hg)).continuous
  let N := W ∩ {p : ℂ | coordinateLaplacian g p < 0}
  have hN : IsOpen N := hs.1.inter (isOpen_lt hΔ continuous_const)
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hN z ⟨hz, hn⟩
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrN : closedBall z r ⊆ N := (closedBall_subset_ball (half_lt_self hR)).trans hsub
  let η := D12Complex.diskPoissonExtension z r g
  obtain ⟨hηc, hη, hηeq⟩ :=
    D12Complex.SubharmonicDefinition.diskPoissonExtension_solution z r g hr hg.continuous.continuousOn
  have hcmp : ∀ p ∈ closedBall z r, g p ≤ η p :=
    (D12Complex.SubharmonicDefinition.circleSubmeanOn_harmonicComparisonOn hs).2.2 z r hr
      (fun p hp => (hrN hp).1) η hηc hη (fun p hp => (hηeq hp).ge)
  let f := g - η
  have hΔf (p : ℂ) (hp : p ∈ ball z r) : coordinateLaplacian f p < 0 := by
    rw [coordinateLaplacian_sub_at (hg.of_le (by norm_num)).contDiffAt
      (hη.2.1.contDiffAt (isOpen_ball.mem_nhds hp)), hη.2.2 p hp, sub_zero]
    exact (hrN (ball_subset_closedBall hp)).2
  have hneg : ∃ p ∈ closedBall z r, f p < 0 := by
    by_contra! hnot
    have heq : f =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [closedBall_mem_nhds z hr] with p hp
      exact le_antisymm (sub_nonpos.mpr (hcmp p hp)) (hnot _ hp)
    have hsm : ContDiffAt ℝ 2 f z := (hg.of_le (by norm_num)).contDiffAt.sub
      (hη.2.1.contDiffAt (ball_mem_nhds z hr))
    have hzero := laplacian_congr_nhds hsm heq
    have hlt := hΔf z (mem_ball_self hr)
    rw [hzero] at hlt
    simp [coordinateLaplacian, D12Complex.partialX, D12Complex.partialY] at hlt
  obtain ⟨p, hp, hpneg⟩ := hneg
  obtain ⟨q, hq, hmin⟩ := (isCompact_closedBall z r).exists_isMinOn ⟨p, hp⟩
    (hg.continuous.continuousOn.sub hηc)
  have hqneg := (hmin hp).trans_lt hpneg
  have hq' : q ∈ ball z r := by
    by_contra h
    have hqs : q ∈ sphere z r := le_antisymm hq (le_of_not_gt h)
    exact (lt_irrefl (0 : ℝ)) ((sub_eq_zero.mpr (hηeq hqs).symm).symm ▸ hqneg)
  have hm : IsLocalMin f q :=
    hmin.isLocalMin (mem_of_superset (isOpen_ball.mem_nhds hq') ball_subset_closedBall)
  have hgs : ContDiffAt ℝ 2 f q :=
    (hg.of_le (by norm_num)).contDiffAt.sub (hη.2.1.contDiffAt (isOpen_ball.mem_nhds hq'))
  exact (not_lt_of_ge (laplacian_nonneg_of_localMin hm hgs)) (hΔf q hq')

open private radius_tendsto from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify

private theorem exists_smooth_submean_approximation {W K : Set ℂ} {g : ℂ → ℝ}
    (hg : CircleSubmeanOn W g) (hK : IsCompact K) (hKW : K ⊆ W) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℂ → ℝ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
      (∀ z ∈ K, 0 ≤ coordinateLaplacian H z) ∧ ∀ z ∈ K, |H z - g z| ≤ ε := by
  let : IsLocallyFiniteMeasure planeArea :=
    inferInstanceAs (IsLocallyFiniteMeasure (volume : Measure ℂ))
  have hloc : LocallyIntegrableOn g W planeArea :=
    hg.2.1.locallyIntegrableOn hg.1.measurableSet
  obtain ⟨χ, hχ, hχk, hχW, _, ⟨V, hV, hKV, hχV⟩, hsmooth, hsame⟩ :=
    Mollify.smooth_after_cutoff hg.1 hloc hK hKW
  let g₀ : ℂ → ℝ := MollifySpec.cutoff χ g
  have h₀ : Continuous g₀ := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ tsupport χ
    · exact hχ.continuous.continuousAt.smul (hg.2.1.continuousAt (hg.1.mem_nhds (hχW hz)))
    · apply continuousAt_const.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with p hp
      change χ p • g p = (0 : ℝ)
      rw [image_eq_zero_of_notMem_tsupport hp, zero_smul]
  have h₀k : HasCompactSupport g₀ := hχk.smul_right
  have h₀eq : EqOn g₀ g V := fun z hz => by simp [g₀, MollifySpec.cutoff, hχV hz]
  have hsub₀ : CircleSubmeanOn (V ∩ W) g₀ := by
    refine ⟨hV.inter hg.1, h₀.continuousOn, ?_⟩
    intro a R hR hsub
    rw [h₀eq (hsub (mem_closedBall_self hR.le)).1,
      Real.circleAverage_congr_sphere (f₁ := g₀) (f₂ := g) (by
        intro p hp
        rw [abs_of_pos hR] at hp
        exact h₀eq (hsub (sphere_subset_closedBall hp)).1)]
    exact hg.2.2 a R hR (fun p hp => (hsub hp).2)
  obtain ⟨δ, hδ, hpad⟩ := hK.exists_cthickening_subset_open (hV.inter hg.1)
    (fun z hz => ⟨hKV hz, hKW hz⟩)
  have happ := Mollify.tendsto_uniformly_on_compacts hg.1 hg.2.1 K hK hKW
  have hevent := Metric.tendstoUniformlyOn_iff.mp happ ε hε
  let rn : ℕ → MollifySpec.radius := fun n => ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hrt : Tendsto rn atTop MollifySpec.SmallRadii :=
    tendsto_comap_iff.mpr tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn, hnear, happ'⟩ := (hrt.eventually
    ((radius_tendsto.eventually (gt_mem_nhds (show 0 < δ / 4 by positivity))).and
      (hsame.and hevent))).exists
  let r := rn n
  let H := MollifySpec.smooth r g₀
  refine ⟨H, (hsmooth r).1, (hsmooth r).2, ?_, ?_⟩
  · intro z hz
    let B := ball z (δ / 4)
    have hB : CircleSubmeanOn B H := by
      refine ⟨isOpen_ball, (hsmooth r).1.continuous.continuousOn, ?_⟩
      intro a R hR hsub
      apply smooth_circle_submean hsub₀ h₀ h₀k r hR
      have haz : dist a z < δ / 4 := hsub (mem_closedBall_self hR.le)
      have hm : a + (R : ℂ) ∈ closedBall a R := by
        rw [mem_closedBall, dist_eq_norm]
        simp [abs_of_pos hR]
      have hℓ : dist (a + (R : ℂ)) z < δ / 4 := hsub hm
      have hdist : dist (a + (R : ℂ)) a = R := by
        rw [dist_eq_norm]
        simp [abs_of_pos hR]
      have hR' : R < δ / 2 := by
        linarith [dist_triangle (a + (R : ℂ)) z a, dist_comm z a]
      intro p hp
      apply hpad (mem_cthickening_of_dist_le p z δ K hz _)
      exact (dist_triangle p a z).trans (by linarith [mem_closedBall.mp hp])
    exact smooth_submean_laplacian_nonneg (hsmooth r).1 hB z (mem_ball_self (by positivity))
  · intro z hz
    have hEq : H z = MollifySpec.localized W r g z := hnear hz
    rw [hEq]
    exact le_of_lt (by simpa [Real.dist_eq, abs_sub_comm] using happ' z hz)

end SubmeanSmoothing

theorem greenRegularSubmean : ChargeRegularSpec.greenRegularSubmean_type := by
  classical
  intro U x t hU ht hreg μ hμ V h hV hh
  obtain ⟨ν, _, _, _, _, _, _, hν, e, a, he, hei, hex, hax, htest⟩ :=
    greenRegularCharge_projected U x t hU ht hreg
  rw [isGreenHarmonicMeasure_unique U x t μ ν hμ hν]
  obtain ⟨hprob, hsupp, _⟩ := hν
  let := hprob
  let A := greenSuperlevel U x t
  let F : ℂ → S := fun z => e (sphereFinite z)
  let K := F ⁻¹' closure A
  let P := F ⁻¹' V
  let g := h ∘ F
  have hF : Topology.IsOpenEmbedding F := e.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  have hKr : closure A ⊆ range F := by
    intro p hp
    rcases D12Complex.sphere_eq_infty_or_finite (e.symm p) with h' | ⟨w, h'⟩
    · change e.symm p = sphereInfty at h'
      exact False.elim (hex (by rw [← h', e.apply_symm_apply]; exact hp))
    · change e.symm p = sphereFinite w at h'
      exact ⟨w, by change e (sphereFinite w) = p; rw [← h', e.apply_symm_apply]⟩
  have hKc : IsCompact K :=
    (hF.isInducing.isCompact_preimage_iff hKr).mpr
      (greenSuperlevel_domain U x t hU ht).2.2.2.1
  have hKp : K ⊆ P := fun _ hz => hV hz
  have hg := sphereSubharmonicOn_mobiusPlane he hei hh
  have hxa : x ∈ A := (greenSuperlevel_domain U x t hU ht).1
  have haK : a ∈ K := by
    change e (sphereFinite a) ∈ closure A
    rw [hax]
    exact subset_closure hxa
  have hsupp' : ∀ᵐ p ∂ν, p ∈ frontier A := by rw [ae_iff]; exact hsupp
  have hhInt : Integrable h ν := by
    have hc : ContinuousOn h (closure A) := hh.2.1.mono hV
    have hm : Measurable ((closure A).indicator h) :=
      hc.measurable_piecewise continuousOn_const isClosed_closure.measurableSet
    have hcomp : IsCompact (closure A) := (greenSuperlevel_domain U x t hU ht).2.2.2.1
    obtain ⟨b, hb⟩ := hcomp.exists_bound_of_continuousOn hc
    have heq : ((closure A).indicator h) =ᵐ[ν] h :=
      hsupp'.mono fun p hp => indicator_of_mem (frontier_subset_closure hp) h
    apply ((integrable_const b).mono' hm.aestronglyMeasurable ?_).congr heq
    filter_upwards [hsupp'] with p hp
    rw [indicator_of_mem (frontier_subset_closure hp)]
    exact hb _ (frontier_subset_closure hp)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨H, hH, hHk, hΔ, hnear⟩ := exists_smooth_submean_approximation
    (W := P) (g := g) hg hKc hKp (half_pos hε)
  let B : Set S := {e sphereInfty}ᶜ
  let L : S → ℂ := sphereCoordinate .finite ∘ e.symm
  let Hs : S → ℝ := B.indicator (H ∘ L)
  have hsrc (p : S) (hp : p ∈ B) : e.symm p ∈ (sphereCoordinate .finite).source := by
    intro heq
    exact hp ((e.apply_symm_apply p).symm.trans (congrArg e heq))
  have hHs : ContinuousOn (H ∘ L) B := fun p hp =>
    (hH.continuous.continuousAt.comp
      ((coordinate_continuousAt .finite _ (hsrc p hp)).comp e.symm.continuous.continuousAt)).continuousWithinAt
  have hHm : Measurable Hs := by
    have hm : Measurable (B.piecewise (H ∘ L) (0 : S → ℝ)) :=
      hHs.measurable_piecewise continuousOn_const isClosed_singleton.isOpen_compl.measurableSet
    simpa only [Set.piecewise_eq_indicator] using hm
  have hHF (z : ℂ) : Hs (F z) = H z := by
    have hz : F z ∈ B := fun h' => OnePoint.coe_ne_infty z (e.injective h')
    change B.indicator (H ∘ L) (F z) = _
    rw [indicator_of_mem hz]
    change H ((sphereCoordinate .finite) (e.symm (e (sphereFinite z)))) = _
    rw [e.symm_apply_apply]
    rfl
  have hHsInt := integrable_sphereChartTest .finite (ν.map e.symm) hH.continuous hHk
  have hHsInt' : Integrable Hs ν := by
    have h := (integrable_map_measure hHsInt.aestronglyMeasurable
      e.symm.continuous.measurable.aemeasurable).mp hHsInt
    convert h using 1
    funext p
    have heq : e.symm p ∈ (sphereCoordinate .finite).source ↔ p ∈ B :=
      ⟨fun hs hp => hs (e.symm_apply_eq.mpr hp), hsrc p⟩
    by_cases hp : p ∈ B
    · change B.indicator (H ∘ L) p =
        (sphereCoordinate .finite).source.indicator (H ∘ sphereCoordinate .finite) (e.symm p)
      rw [indicator_of_mem hp, indicator_of_mem (heq.mpr hp)]
      rfl
    · change B.indicator (H ∘ L) p =
        (sphereCoordinate .finite).source.indicator (H ∘ sphereCoordinate .finite) (e.symm p)
      rw [indicator_of_notMem hp, indicator_of_notMem (fun hs => hp (heq.mp hs))]
  have hcomparison : Hs x ≤ ∫ p, Hs p ∂ν :=
    htest _ _ hH hHk hHm (fun z _ => (hHF z).symm) (fun z hz => hΔ z (subset_closure hz))
  have hnear' (p : S) (hp : p ∈ closure A) : |Hs p - h p| ≤ ε / 2 := by
    obtain ⟨z, rfl⟩ := hKr hp
    rw [hHF]
    exact hnear z hp
  have hx' : h x ≤ Hs x + ε / 2 := by
    have hl := (abs_le.mp (hnear' x (subset_closure hxa))).1
    linarith
  have hi : (∫ p, Hs p ∂ν) ≤ ∫ p, (h p + ε / 2) ∂ν := by
    apply integral_mono_ae hHsInt' (hhInt.add (integrable_const _))
    filter_upwards [hsupp'] with p hp
    have hl := (abs_le.mp (hnear' p (frontier_subset_closure hp))).2
    change Hs p ≤ h p + ε / 2
    linarith
  rw [integral_add hhInt (integrable_const (ε / 2)), integral_const, probReal_univ, one_smul] at hi
  linarith

end Projection

end YeChenII
