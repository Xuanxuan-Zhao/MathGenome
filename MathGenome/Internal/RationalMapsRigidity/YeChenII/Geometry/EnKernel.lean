import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnKernel
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.KernelDistance
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Moving
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Metric
import Batteries.Tactic.OpenPrivate

open Filter Set
open scoped Topology
open D12Complex (SphereCoordinate finiteCoordinate sphereCoordinate)
open D12Complex.Mobius
open YeChenII.Germs (holomorphic_iff holomorphic_comp derivative_norm_comp
  derivative_norm_in_charts derivative_norm_distance_limit)

noncomputable section

namespace YeChenII

open DiskSpec (S UnitPhase)
local notation "A" => DiskSpec.A
local notation "sphereFinite" => DiskSpec.sphereFinite
local notation "sphereInfty" => DiskSpec.sphereInfty
local notation "unitDisk" => DiskSpec.unitDisk
local notation "coveringRadius" => CoverdefsSpec.coveringRadius
local notation "planeCoveringRadius" => CoverdefsSpec.planeCoveringRadius
open GermSpec RadiusSpec KernelDistanceSpec CompactConvergenceSpec

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private physicalChart_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private coordinate_distance_limit from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
attribute [local instance] sphericalSpace

set_option maxHeartbeats 800000

private theorem scaledChart_mobius (c : SphereCoordinate) (u : UnitPhase) (x : S)
    {s : ℝ} (hs : 0 < s) :
    ∃ M : Coefficients, Regular M ∧ scaledSphereChart c u x s = mobiusMap M := by
  obtain ⟨M, hM, hrot⟩ := rotationAt_mobius c u x
  let B : Coefficients := !![(s : ℂ), 0; 0, 1]
  have hs₀ : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hB : Regular B := by simpa [Regular, B, Matrix.det_fin_two] using hs₀
  refine ⟨M * B, regular_mul _ _ hM hB, ?_⟩
  rw [mobiusMap_mul _ _ hM hB, ← hrot]
  funext p
  induction p using OnePoint.rec with
  | infty =>
    have hb : mobiusMap B sphereInfty = sphereInfty := by
      exact (mobiusMap_infty B).2 (by simp [B])
    change DiskSpec.rotationAt c u x sphereInfty = DiskSpec.rotationAt c u x (mobiusMap B sphereInfty)
    rw [hb]
  | coe z =>
    have hb : mobiusMap B (sphereFinite z) = sphereFinite ((s : ℂ) * z) := by
      rw [mobiusMap_finite _ _ (by simp [B])]
      simp [B]
    change A c u x s z = DiskSpec.rotationAt c u x (mobiusMap B (sphereFinite z))
    rw [hb]
    rfl

private theorem physicalHolomorphic (c : SphereCoordinate) (u : UnitPhase) (x : S)
    {s : ℝ} (hs : 0 < s) : Holomorphic (M := .plane) (N := .sphere) univ (A c u x s) :=
  ⟨isOpen_univ, fun z _ => physicalChart_holomorphic c u x s hs z⟩

/-- Spherical derivative of the physical chart, in Euclidean source units. -/
private theorem physicalDerivative (c : SphereCoordinate) (u : UnitPhase) (x : S)
    {s : ℝ} (hs : 0 < s) (z : ℂ) :
    derivativeNorm (M := .plane) (N := .sphere) (A c u x s) z =
      s / (1 + s ^ 2 * ‖z‖ ^ 2) := by
  have hp := derivative_norm_distance_limit (physicalHolomorphic c u x hs) (mem_univ z)
  have hf : HasDerivAt (fun w : ℂ => (s : ℂ) * w) (s : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (s : ℂ)
  have h := coordinate_distance_limit (M := .sphere) (.finite : Model.sphere.Chart) hf.differentiableAt
  have he : (fun w => distance .sphere (A c u x s w) (A c u x s z) / distance .plane w z) =
      fun w => distance .sphere
        ((chart (M := .sphere) .finite).symm ((s : ℂ) * w))
        ((chart (M := .sphere) .finite).symm ((s : ℂ) * z)) / ‖w - z‖ := by
    funext w
    change DiskSpec.sphericalDist _ _ / dist w z = DiskSpec.sphericalDist _ _ / _
    rw [dist_eq_norm]
    unfold DiskSpec.A
    rw [(rotationAt_isometry c u x).2]
    rfl
  rw [he] at hp
  have heq := tendsto_nhds_unique hp h
  rw [heq]
  change ‖deriv (fun w : ℂ => (s : ℂ) * w) z‖ *
    (1 + ‖(s : ℂ) * z‖ ^ 2)⁻¹ = _
  rw [hf.deriv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, mul_pow,
    div_eq_mul_inv]

private theorem finiteProjection {f : ℂ → S} {V : Set ℂ}
    (hf : Holomorphic (M := .plane) (N := .sphere) V f)
    (hfinite : ∀ w ∈ V, f w ≠ sphereInfty) :
    Holomorphic (M := .plane) (N := .plane) V (finiteCoordinate ∘ f) := by
  have h := (holomorphic_iff (M := .plane) (N := .sphere) V f).mp hf
  exact ⟨h.1, fun w hw => ((h.2 w hw).2 () .finite trivial (hfinite w hw)).differentiableAt⟩

private theorem kernelRadiusContinuous {O : Set ℂ} (hO : IsPlaneHyperbolic O) :
    ContinuousOn (planeCoveringRadius O) O := by
  obtain ⟨hd, hp⟩ := density_regularity (M := .plane) hO ()
  have hc : ContinuousOn (CoverdefsSpec.planeHyperbolicDensity O) O := by
    simpa [MetricSpec.chartDensity, MetricSpec.chartRegion, chart] using hd.continuousOn
  apply (continuousOn_const.div hc fun z hz => ?_).congr
  · intro z hz
    dsimp [CoverdefsSpec.planeHyperbolicDensity]
    have hh : planeCoveringRadius O z ≠ 0 := by
      obtain ⟨p, hp⟩ := hO.2 z hz
      exact (pointedDiskCover_radius (M := .plane) hp).2.ne'
    field_simp
  · have hz' : z ∈ MetricSpec.chartRegion (M := .plane) O () := ⟨trivial, hz⟩
    exact (hp z hz').1.ne'


/-- Translate a fixed compact subdisk of the limiting cover to the moving center. -/
private theorem kernelLower {V : ℕ → Set S} {O : Set ℂ} {z : ℂ} {Z : ℕ → ℂ}
    {P : ℕ → ℂ → S} {v : ℕ → ℝ}
    (hV : ∀ n, CoverdefsSpec.IsHyperbolic (V n)) (hO : CoverdefsSpec.IsPlaneHyperbolic O)
    (hz : z ∈ O) (hZ : Tendsto Z atTop (𝓝 z))
    (hP : ∀ n, Holomorphic (M := .plane) (N := .sphere) univ (P n))
    (hc : LimitSpec.EventuallyContainsCompacts atTop (fun n => P n ⁻¹' V n) O)
    (hv : Tendsto (fun n => derivativeNorm (M := .plane) (N := .sphere) (P n) (Z n) / v n)
      atTop (𝓝 1)) (hvpos : ∀ n, 0 < v n) :
    ∀ b < planeCoveringRadius O z,
      ∀ᶠ n in atTop, b < coveringRadius (V n) (P n (Z n)) / v n := by
  intro b hb
  obtain ⟨g, hg⟩ := hO.2 z hz
  have hgR := (pointedDiskCover_radius (M := .plane) hg).1
  obtain ⟨r, hr, hr₁⟩ := exists_between (max_lt hb (show (0 : ℝ) < planeCoveringRadius O z from
    (pointedDiskCover_radius (M := .plane) hg).2))
  let t := r / planeCoveringRadius O z
  have hR := (pointedDiskCover_radius (M := .plane) hg).2
  have ht : 0 < t := div_pos ((le_max_right _ _).trans_lt hr) hR
  have ht₁ : t < 1 := (div_lt_one hR).mpr hr₁
  have hball : Metric.closedBall (0 : ℂ) t ⊆ unitDisk :=
    Metric.closedBall_subset_ball ht₁
  have hgHol : Holomorphic (M := .plane) (N := .plane) unitDisk g := hg.2.1.1
  have hgCont : ContinuousOn g unitDisk :=
    fun w hw => ((holomorphic_iff (M := .plane) (N := .plane) unitDisk g).mp hgHol).2 w hw |>.1.continuousWithinAt
  have hgmap : MapsTo g unitDisk O :=
    fun w hw => connectedComponentIn_subset O z (hg.2.1.2.2.1.choose hw)
  let K := g '' Metric.closedBall (0 : ℂ) t
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn (hgCont.mono hball)
  have hKO : K ⊆ O := image_subset_iff.mpr (hgmap.mono_left hball)
  obtain ⟨η, hη, hηO⟩ := hK.exists_cthickening_subset_open hO.1 hKO
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_isCompact_cthickening
  let e := min η δ
  have he : 0 < e := lt_min hη hδ
  have heO : Metric.cthickening e K ⊆ O :=
    (Metric.cthickening_mono (min_le_left _ _) K).trans hηO
  have heK : IsCompact (Metric.cthickening e K) :=
    hδK.of_isClosed_subset Metric.isClosed_cthickening (Metric.cthickening_mono (min_le_right _ _) K)
  have hshift := (Metric.tendsto_nhds.mp hZ) e he
  have hlim := (tendsto_const_nhds (x := r)).mul hv
  have hlim' : Tendsto (fun n => r *
      (derivativeNorm (M := .plane) (N := .sphere) (P n) (Z n) / v n))
      atTop (𝓝 r) := by simpa using hlim
  filter_upwards [hc _ heK heO, hshift, hlim'.eventually_const_lt ((le_max_left _ _).trans_lt hr)]
      with n hKn hn hb'
  let G : ℂ → ℂ := fun w => g ((t : ℂ) * w) + (Z n - z)
  have hG0 : G 0 = Z n := by simp [G, hg.2.2]
  have htm (w : ℂ) (hw : w ∈ unitDisk) : (t : ℂ) * w ∈ Metric.closedBall (0 : ℂ) t := by
    change dist w 0 < 1 at hw
    rw [dist_zero_right] at hw
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht]
    nlinarith
  have hGmap : MapsTo G unitDisk (P n ⁻¹' V n) := by
    intro w hw
    apply hKn
    apply Metric.thickening_subset_cthickening
    rw [Metric.mem_thickening_iff]
    refine ⟨g ((t : ℂ) * w), ⟨_, htm w hw, rfl⟩, ?_⟩
    simpa [G, dist_eq_norm] using hn
  have hGdiff (w : ℂ) (hw : w ∈ unitDisk) : DifferentiableAt ℂ G w := by
    have hd := ((holomorphic_iff (M := .plane) (N := .plane) unitDisk g).mp hgHol).2 _ (hball (htm w hw))
    have hs : DifferentiableAt ℂ (fun x : ℂ => (t : ℂ) * x) w := by fun_prop
    exact ((hd.2 () () trivial trivial).differentiableAt.comp w hs).add_const _
  have hG : Holomorphic (M := .plane) (N := .plane) unitDisk G :=
    ⟨Metric.isOpen_ball, hGdiff⟩
  have hGd : derivativeNorm (M := .plane) (N := .plane) G 0 = r := by
    have hscale : HasDerivAt (fun w : ℂ => (t : ℂ) * w) (t : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (t : ℂ)
    have hd := ((holomorphic_iff (M := .plane) (N := .plane) unitDisk g).mp hgHol).2 0 (Metric.mem_ball_self zero_lt_one)
    have hd' : HasDerivAt g (deriv g 0) ((t : ℂ) * 0) := by
      rw [mul_zero]
      exact (hd.2 () () trivial trivial).differentiableAt.hasDerivAt
    change ‖deriv G 0‖ = r
    have hDG : HasDerivAt G (deriv g 0 * (t : ℂ)) 0 :=
      (hd'.comp 0 hscale).add_const (Z n - z)
    rw [hDG.deriv, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht]
    change planeCoveringRadius O z = ‖deriv g 0‖ at hgR
    rw [← hgR, mul_comm]
    exact div_mul_cancel₀ r hR.ne'
  have hzV : P n (Z n) ∈ V n := hG0 ▸ hGmap (Metric.mem_ball_self zero_lt_one)
  have hle := (coveringRadius_isGreatest (M := .sphere) (hV n) hzV).2
    (show derivativeNorm (M := .plane) (N := .sphere) (P n ∘ G) 0 ∈ _ from
      ⟨P n ∘ G, holomorphic_comp hG (hP n) (mapsTo_univ _ _), hGmap,
        congrArg (P n) hG0, rfl⟩)
  rw [derivative_norm_comp hG (hP n) (mapsTo_univ _ _) (Metric.mem_ball_self zero_lt_one),
    hGd, hG0] at hle
  apply hb'.trans_le
  rw [← mul_div_assoc, mul_comm]
  exact div_le_div_of_nonneg_right hle (hvpos n).le


private theorem scaledExtremalMap {U : Set S} (hU : CoverdefsSpec.IsHyperbolic U)
    (c : SphereCoordinate) (u : UnitPhase) (x : S) {s : ℝ} (hs : 0 < s)
    (z : ℂ) (hz : z ∈ scaledDomain c u x s U) :
    ∃ f : ℂ → S, Holomorphic (M := .plane) (N := .sphere) unitDisk f ∧
      MapsTo f unitDisk (scaledComplement c u x s U)ᶜ ∧ f 0 = sphereFinite z ∧
      coveringRadius U (A c u x s z) =
        (s / (1 + s ^ 2 * ‖z‖ ^ 2)) * ‖deriv (finiteCoordinate ∘ f) 0‖ := by
  obtain ⟨M, hM, hT⟩ := scaledChart_mobius c u x hs
  let T := mobiusMap M
  let I := mobiusMap (inverseCoefficients M)
  have hInv := mobiusMap_inverse M hM
  have hTH : Holomorphic (M := .sphere) (N := .sphere) univ T := mobiusMap_holomorphic M hM
  have hIH : Holomorphic (M := .sphere) (N := .sphere) univ I :=
    mobiusMap_holomorphic _ (regular_inverseCoefficients M hM)
  have hzU : A c u x s z ∈ U := hz
  obtain ⟨p, hp⟩ := hU.2 _ hzU
  have hpH : Holomorphic (M := .plane) (N := .sphere) unitDisk p := hp.2.1.1
  have hpMap : MapsTo p unitDisk U :=
    fun w hw => connectedComponentIn_subset _ _ (hp.2.1.2.2.1.choose hw)
  let f := I ∘ p
  have hf : Holomorphic (M := .plane) (N := .sphere) unitDisk f :=
    holomorphic_comp hpH hIH (mapsTo_univ _ _)
  have hTf : T ∘ f = p := funext fun w => hInv.2 (p w)
  have hTA (w : ℂ) : T (sphereFinite w) = A c u x s w := by rw [show T = _ from hT.symm]; rfl
  have hf0 : f 0 = sphereFinite z :=
    hInv.1.injective (by
      change (T ∘ f) 0 = T (sphereFinite z)
      rw [hTf, hp.2.2, hTA])
  refine ⟨f, hf, ?_, hf0, ?_⟩
  · intro w hw
    change ¬ (scaledSphereChart c u x s (f w) ∉ U)
    rw [hT, not_not]
    change (T ∘ f) w ∈ U
    rw [hTf]
    exact hpMap hw
  have h0 : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  let d := chosenChart .sphere (A c u x s z)
  have hd := Germs.chart_valid .sphere (A c u x s z)
  have hzfinite : sphereFinite z ∈ (chart (M := .sphere) .finite).source :=
    OnePoint.coe_ne_infty z
  have hN := derivative_norm_in_charts (.finite : Model.sphere.Chart) d hTH
    (mem_univ (sphereFinite z)) hzfinite (by rwa [hTA])
  have hP := derivative_norm_in_charts (() : Model.plane.Chart) d
    (physicalHolomorphic c u x hs) (mem_univ z) (mem_univ z) hd
  have hEq : coordinateMap (M := .sphere) (N := .sphere) .finite d T =
      coordinateMap (M := .plane) (N := .sphere) () d (A c u x s) := by
    funext w
    exact congrArg (chart d) (hTA w)
  have hden : 0 < DiskSpec.sphericalDensity z := by
    unfold DiskSpec.sphericalDensity
    positivity
  rw [hEq] at hN
  change derivativeNorm (M := .sphere) (N := .sphere) T (sphereFinite z) =
    ‖deriv (coordinateMap (M := .plane) () d (A c u x s)) z‖ *
      DiskSpec.sphericalDensity (chart d (T (sphereFinite z))) / DiskSpec.sphericalDensity z at hN
  rw [hTA] at hN
  have hTN : derivativeNorm (M := .sphere) (N := .sphere) T (sphereFinite z) *
      DiskSpec.sphericalDensity z =
      derivativeNorm (M := .plane) (N := .sphere) (A c u x s) z := by
    rw [hN, div_mul_cancel₀ _ hden.ne']
    simp only [density, div_one] at hP
    exact hP.symm
  have hfFin : f 0 ∈ (chart (M := .sphere) .finite).source := by
    rw [hf0]
    exact hzfinite
  have hF := derivative_norm_in_charts (M := .plane) (N := .sphere) () .finite hf h0
    (mem_univ 0) hfFin
  change derivativeNorm (M := .plane) (N := .sphere) f 0 =
    ‖deriv (finiteCoordinate ∘ f) 0‖ * DiskSpec.sphericalDensity (finiteCoordinate (f 0)) / 1 at hF
  rw [hf0, show finiteCoordinate (sphereFinite z) = z from rfl, div_one] at hF
  have hh := derivative_norm_comp (M := .plane) (N := .sphere) (P := .sphere)
    hf hTH (mapsTo_univ f unitDisk) h0
  rw [hTf, hf0, hF] at hh
  have hr : coveringRadius U (A c u x s z) =
      derivativeNorm (M := .plane) (N := .sphere) p 0 :=
    (pointedDiskCover_radius (M := .sphere) hp).1
  rw [hr, hh, mul_left_comm, hTN, physicalDerivative c u x hs, mul_comm]

private theorem approximatingOmission {E : Set S} {F : ℕ → Set S} {q : S}
    (hF : ∀ n, IsCompact (F n)) (hne : ∀ n, (F n).Nonempty)
    (hH : KerneldefsSpec.TendstoSphericalHausdorff atTop F E) (hq : q ∈ E) :
    ∃ Q : ℕ → S, (∀ n, Q n ∈ F n) ∧ Tendsto Q atTop (𝓝 q) := by
  have hm (n : ℕ) := (hF n).exists_isMinOn (hne n)
    (continuous_id.dist continuous_const : Continuous (fun p : S => dist p q)).continuousOn
  choose Q hQ hmin using hm
  refine ⟨Q, hQ, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [hH ε hε] with n hn
  obtain ⟨p, hp, hdist⟩ := hn.2 q hq
  apply (hmin n hp).trans_lt
  change dist p q < ε
  rw [dist_comm, sphericalSpace_dist]
  exact hdist

/-- Normality, derivative convergence and persistence of the moving omissions
put the disk limit in the pointed component. -/
private theorem extremalLimitBound {E : Set S} {F : ℕ → Set S} {Z : ℕ → ℂ} {z : ℂ}
    {f : ℕ → ℂ → S} {B : ℝ} (hz : z ∈ pointedKernel E)
    (hO : CoverdefsSpec.IsPlaneHyperbolic (pointedKernel E))
    (hinfty : sphereInfty ∈ E) (hZ : Tendsto Z atTop (𝓝 z))
    (hF : ∀ n, IsCompact (F n)) (hne : ∀ n, (F n).Nonempty)
    (hH : KerneldefsSpec.TendstoSphericalHausdorff atTop F E)
    (hMaps : ∀ n, MapsTo (f n) unitDisk (F n)ᶜ)
    (hf0 : ∀ n, f n 0 = sphereFinite (Z n))
    (hB : ∀ n, B ≤ ‖deriv (finiteCoordinate ∘ f n) 0‖)
    (hpos : 0 < B)
    (hf : ∀ n, Holomorphic (M := .plane) (N := .sphere) unitDisk (f n))
    (hnorm : ∃ ε > 0, ∀ n, ∃ T : MobiusTriple,
      MobiusSpec.tripleSeparation ε T ∧ MovingSpec.OmitsTriple unitDisk (f n) (fun _ => T)) :
    B ≤ planeCoveringRadius (pointedKernel E) z := by
  obtain ⟨ε, hε, hT⟩ := hnorm
  have hD : IsOpen unitDisk := Metric.isOpen_ball
  have h0 : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  obtain ⟨φ, g, hφ, hgCont, hg⟩ :=
    (separatedOmissions (M := .plane) ε hD hε).1.2 f (fun n => ⟨hf n, hT n⟩)
  have hconv : HolomorphicConvergence (M := .plane) (N := .sphere) atTop
      (fun _ => unitDisk) (f ∘ φ) unitDisk g :=
    ⟨hD, Eventually.of_forall fun n => hf (φ n), hg⟩
  have hg0 : g 0 = sphereFinite z := by
    have h₁ : Tendsto (fun n => f (φ n) 0) atTop (𝓝 (g 0)) := by
      refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
      filter_upwards [hg.2 {0} isCompact_singleton (singleton_subset_iff.mpr h0) δ hδ] with n hn
      rw [sphericalSpace_dist]
      exact hn 0 (mem_singleton 0)
    have h₂ := (D12Complex.continuous_sphereFinite.tendsto z).comp (hZ.comp hφ.tendsto_atTop)
    simp only [Function.comp_def, ← hf0] at h₂
    exact tendsto_nhds_unique h₁ h₂
  have hcoord := coordinateDerivativeConvergence (M := .plane) (N := .sphere) hconv () .finite 1
  have hc0 : (0 : ℂ) ∈ coordinateDomain (M := .plane) (N := .sphere) () .finite unitDisk g :=
    ⟨trivial, h0, by change g 0 ≠ sphereInfty; rw [hg0]; exact OnePoint.coe_ne_infty z⟩
  have hderiv : Tendsto (fun n => deriv (finiteCoordinate ∘ f (φ n)) 0)
      atTop (𝓝 (deriv (finiteCoordinate ∘ g) 0)) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hcoord.2 {0} isCompact_singleton (singleton_subset_iff.mpr hc0) δ hδ] with n hn
    have hi := hn 0 (mem_singleton 0)
    simp only [iteratedDeriv_one] at hi
    exact hi
  have hge := le_of_tendsto_of_tendsto tendsto_const_nhds hderiv.norm
    (Eventually.of_forall fun n => hB (φ n))
  have hpre : IsPreconnected unitDisk := (convex_ball (0 : ℂ) 1).isPreconnected
  have hnonconst : ComponentwiseNonconstant unitDisk g := by
    intro w hw he
    rw [hpre.connectedComponentIn hw] at he
    have hnear : ∀ᶠ a in 𝓝 (0 : ℂ), a ∈ unitDisk := hD.mem_nhds h0
    have he' : (finiteCoordinate ∘ g) =ᶠ[𝓝 (0 : ℂ)] fun _ => finiteCoordinate (g w) :=
      hnear.mono fun a ha => congrArg finiteCoordinate (he ha)
    rw [he'.deriv_eq, deriv_const, norm_zero] at hge
    exact (not_le_of_gt hpos) hge
  have homit (q : S) (hq : q ∈ E) :
      ∀ w ∈ unitDisk, g w ≠ q := by
    obtain ⟨Q, hQ, hlim⟩ := approximatingOmission hF hne hH hq
    exact omittedMovingValuePersistence hconv hnonconst (hlim.comp hφ.tendsto_atTop)
      (Eventually.of_forall fun n w hw he => by
        apply hMaps (φ n) hw
        rw [show f (φ n) w = Q (φ n) from he]
        exact hQ (φ n))
  have hgplane := finiteProjection (holomorphicLimit hconv) (homit _ hinfty)
  let G := finiteCoordinate ∘ g
  have hG0 : G 0 = z := by simp only [G, Function.comp_apply, hg0]; rfl
  have hGmaps : MapsTo G unitDisk (KerneldefsSpec.planeComplement E) := by
    intro w hw
    have hw' : g w ∈ (sphereCoordinate .finite).source := homit _ hinfty w hw
    have he : sphereFinite (G w) = g w := (sphereCoordinate .finite).left_inv hw'
    exact fun hm => homit _ hm w hw he.symm
  have hGcont : ContinuousOn G unitDisk := fun w hw =>
    ((holomorphic_iff (M := .plane) (N := .plane) unitDisk G).mp hgplane).2 w hw |>.1.continuousWithinAt
  have hGmaps' : MapsTo G unitDisk (pointedKernel E) := by
    have hzi : z ∈ G '' unitDisk := ⟨0, h0, hG0⟩
    have hsub := (hpre.image G hGcont).subset_connectedComponentIn
      hzi (mapsTo_iff_image_subset.mp hGmaps)
    have hcz : connectedComponentIn (KerneldefsSpec.planeComplement E) 0 =
        connectedComponentIn (KerneldefsSpec.planeComplement E) z := connectedComponentIn_eq hz
    rw [← hcz] at hsub
    exact mapsTo_iff_image_subset.mpr hsub
  exact hge.trans ((coveringRadius_isGreatest (M := .plane) hO hz).2
    ⟨G, hgplane, hGmaps', hG0, rfl⟩)


open private hyperbolic_of_triple from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private scaledChart_surjective scaledChart_continuous thick_data
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.KernelDistance

private theorem eventuallySeparated {F : ℕ → Set S} {E : Set S}
    (hH : KerneldefsSpec.TendstoSphericalHausdorff atTop F E)
    {a b d : S} (ha : a ∈ E) (hb : b ∈ E) (hd : d ∈ E)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ ε > 0, ∀ᶠ n in atTop, ∃ T : MobiusTriple,
      MobiusSpec.tripleSeparation ε T ∧ T.val.1 ∈ F n ∧ T.val.2.1 ∈ F n ∧ T.val.2.2 ∈ F n := by
  let ε := min (dist a b) (min (dist a d) (dist b d)) / 3
  have hε : 0 < ε := div_pos (lt_min (dist_pos.mpr hab)
    (lt_min (dist_pos.mpr had) (dist_pos.mpr hbd))) (by norm_num)
  have hsep (p q P Q : S) (h : 3 * ε ≤ dist p q)
      (hP : dist p P < ε) (hQ : dist q Q < ε) : ε ≤ dist P Q := by
    have h1 := dist_triangle p P q
    have h2 := dist_triangle P Q q
    rw [dist_comm Q q] at h2
    linarith
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hH ε hε] with n hn
  obtain ⟨p, hp, hap⟩ := hn.2 a ha
  obtain ⟨B, hB, hBb⟩ := hn.2 b hb
  obtain ⟨D, hD, hDd⟩ := hn.2 d hd
  simp only [← sphericalSpace_dist] at hap hBb hDd
  have hle : 3 * ε = min (dist a b) (min (dist a d) (dist b d)) := by dsimp [ε]; ring
  have h₁ := hsep a b p B (hle ▸ min_le_left _ _) hap hBb
  have h₂ := hsep a d p D (by rw [hle]; exact (min_le_right _ _).trans (min_le_left _ _)) hap hDd
  have h₃ := hsep b d B D (by rw [hle]; exact (min_le_right _ _).trans (min_le_right _ _)) hBb hDd
  let T : MobiusTriple := ⟨(p,B,D), dist_pos.mp (hε.trans_le h₁),
    dist_pos.mp (hε.trans_le h₂), dist_pos.mp (hε.trans_le h₃)⟩
  refine ⟨T, ⟨?_, ?_, ?_⟩, hp, hB, hD⟩ <;>
    simpa only [T, ← sphericalSpace_dist] using ‹ε ≤ dist _ _›

private theorem movingRadiusConvergence {U : ℕ → Set S} {x : ℕ → S} {s : ℕ → ℝ}
    {c : ℕ → SphereCoordinate} {u : ℕ → UnitPhase} {E : Set S} {Z : ℕ → ℂ} {z : ℂ}
    (hs : PointedScales U x s c) (hE : IsClosed E)
    (hH : KerneldefsSpec.TendstoSphericalHausdorff atTop
      (fun n => scaledComplement (c n) (u n) (x n) (s n) (U n)) E)
    (hz : z ∈ pointedKernel E) (hZ : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun n => coveringRadius (U n) (A (c n) (u n) (x n) (s n) (Z n)) / s n)
      atTop (𝓝 (planeCoveringRadius (pointedKernel E) z)) := by
  let O := pointedKernel E
  let P := fun n => A (c n) (u n) (x n) (s n)
  let F := fun n => scaledComplement (c n) (u n) (x n) (s n) (U n)
  let R := planeCoveringRadius O z
  obtain ⟨_, hinfty, htr, _, hO⟩ := scaledComplements_limit_geometry U x s c u E hs hE hH
  have hpos : ∀ n, 0 < s n := fun n => (hs.2.1 n).2.2
  obtain ⟨σ, hσ, ht⟩ := hs.1.1
  have hU : ∀ n, CoverdefsSpec.IsHyperbolic (U n) := fun n =>
    hyperbolic_of_triple ((thick_data hs).1 n).1 hσ (ht _ (mem_range_self n))
  have hc : LimitSpec.EventuallyContainsCompacts atTop (fun n => P n ⁻¹' U n) O :=
    (scaledBoundaryDistance_tendsto U x s c u E hs hE hH).1
  let k := fun n => (1 + s n ^ 2 * ‖Z n‖ ^ 2)⁻¹
  have hk : Tendsto k atTop (𝓝 1) := by
    have h₁ := (hs.2.2.1.pow 2).mul (hZ.norm.pow 2)
    have h₂ := (tendsto_const_nhds (x := (1 : ℝ))).add h₁
    simpa only [k, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero, inv_one] using
      h₂.inv₀ (by norm_num)
  have hPN : ∀ n, derivativeNorm (M := .plane) (N := .sphere) (P n) (Z n) / s n = k n := by
    intro n
    dsimp [P, k]
    rw [physicalDerivative (c n) (u n) (x n) (hpos n)]
    field_simp [(hpos n).ne']
  have hPH : ∀ n, Holomorphic (M := .plane) (N := .sphere) univ (P n) := fun n =>
    physicalHolomorphic _ _ _ (hpos n)
  refine tendsto_order.mpr ⟨kernelLower hU hO hz hZ hPH hc (by rw [funext hPN]; exact hk) hpos, ?_⟩
  intro b hb
  let B := (R + b) / 2
  have hRB : R < B := by dsimp [B]; linarith
  have hBb : B < b := by dsimp [B]; linarith
  obtain ⟨g, hg⟩ := hO.2 z hz
  have hB : 0 < B := (pointedDiskCover_radius (M := .plane) hg).2.trans hRB
  have hG : ∀ᶠ n in atTop, Z n ∈ P n ⁻¹' U n := by
    obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hO.1.mem_nhds hz)
    filter_upwards [hc _ (isCompact_closedBall z r) hrO, (Metric.tendsto_nhds.mp hZ) r hr] with n hn hzn
    exact hn (Metric.mem_closedBall.mpr hzn.le)
  obtain ⟨_, δ, _, hδ, a, a', a'', ha, ha', ha'', _, _, _, h₁, h₂, h₃⟩ := htr
  obtain ⟨ε, hε, hSep⟩ := eventuallySeparated hH ha ha' ha''
    (D12Complex.sphereFinite_injective.ne (dist_pos.mp (hδ.trans_le h₁)))
    (D12Complex.sphereFinite_injective.ne (dist_pos.mp (hδ.trans_le h₂)))
    (D12Complex.sphereFinite_injective.ne (dist_pos.mp (hδ.trans_le h₃)))
  by_contra! hn
  have hBad : ∃ᶠ n in atTop, b ≤ coveringRadius (U n) (P n (Z n)) / s n := hn
  have hsmall : ∀ᶠ n in atTop, B * k n < b := by
    have hlim := (tendsto_const_nhds (x := B)).mul hk
    exact hlim.eventually_lt_const (by simpa using hBb)
  obtain ⟨φ, hφ, hφgood⟩ := extraction_of_frequently_atTop
    (hBad.and_eventually (hG.and (hSep.and hsmall)))
  have hHol (n : ℕ) := scaledExtremalMap (hU (φ n)) (c (φ n)) (u (φ n)) (x (φ n))
    (hpos (φ n)) (Z (φ n)) (hφgood n).2.1
  choose f hf hfMap hf0 hfR using hHol
  have hderiv (n : ℕ) : B ≤ ‖deriv (finiteCoordinate ∘ f n) 0‖ := by
    have hh := (hφgood n).2.2.2.trans_le (hφgood n).1
    rw [hfR n] at hh
    have he : (s (φ n) / (1 + s (φ n) ^ 2 * ‖Z (φ n)‖ ^ 2)) *
        ‖deriv (finiteCoordinate ∘ f n) 0‖ / s (φ n) =
        ‖deriv (finiteCoordinate ∘ f n) 0‖ * k (φ n) := by
      dsimp [k]
      field_simp [(hpos (φ n)).ne']
    rw [he] at hh
    exact (lt_of_mul_lt_mul_right hh (by dsimp [k]; positivity)).le
  have hcomp (n : ℕ) : IsCompact (F n) :=
    (((thick_data hs).1 n).1.isClosed_compl.preimage
      (scaledChart_continuous _ _ _ (hpos n))).isCompact
  have hne (n : ℕ) : (F n).Nonempty :=
    ((thick_data hs).1 n).2.preimage (scaledChart_surjective _ _ _ (hpos n))
  have hHaus : KerneldefsSpec.TendstoSphericalHausdorff atTop (F ∘ φ) E :=
    fun δ hδ => hφ.tendsto_atTop.eventually (hH δ hδ)
  have hcontr := extremalLimitBound hz hO hinfty (hZ.comp hφ.tendsto_atTop)
    (fun n => hcomp (φ n)) (fun n => hne (φ n)) hHaus hfMap hf0 hderiv hB hf
    ⟨ε, hε, fun n => by
      obtain ⟨T, hT, hT₁, hT₂, hT₃⟩ := (hφgood n).2.2.1
      exact ⟨T, hT, fun w hw => ⟨fun he => hfMap n hw (he ▸ hT₁),
        fun he => hfMap n hw (he ▸ hT₂), fun he => hfMap n hw (he ▸ hT₃)⟩⟩⟩
  exact hRB.not_ge hcontr


/-- Any failure of uniformity on a compact set supplies convergent moving centers. -/
private theorem locallyUniformRadius {U : ℕ → Set S} {x : ℕ → S} {s : ℕ → ℝ}
    {c : ℕ → SphereCoordinate} {u : ℕ → UnitPhase} {E : Set S}
    (h : PointedScales U x s c) (hE : IsClosed E)
    (hH : KerneldefsSpec.TendstoSphericalHausdorff atTop
      (fun n => scaledComplement (c n) (u n) (x n) (s n) (U n)) E) :
    LimitSpec.TendstoLocallyUniformlyOn atTop dist
      (fun n => scaledDomain (c n) (u n) (x n) (s n) (U n))
      (fun n z => coveringRadius (U n) (A (c n) (u n) (x n) (s n) z) / s n)
      (pointedKernel E) (planeCoveringRadius (pointedKernel E)) := by
  let R := planeCoveringRadius (pointedKernel E)
  let Q := fun n z => coveringRadius (U n) (A (c n) (u n) (x n) (s n) z) / s n
  have hO := (scaledComplements_limit_geometry U x s c u E h hE hH).2.2.2.2
  refine ⟨(scaledBoundaryDistance_tendsto U x s c u E h hE hH).1, ?_⟩
  intro K hK hKO ε hε
  change ∀ᶠ n in atTop, ∀ z ∈ K, dist (Q n z) (R z) < ε
  by_contra! hbad
  obtain ⟨φ, hφ, hφbad⟩ := extraction_of_frequently_atTop hbad
  choose Z hZ hbad using hφbad
  obtain ⟨z, hz, ψ, hψ, hZlim⟩ := hK.tendsto_subseq hZ
  let ρ := φ ∘ ψ
  have hρ := hφ.comp hψ
  have hzO := hKO hz
  have hRlim := ((kernelRadiusContinuous hO) z hzO).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (Z ∘ ψ) hZlim
      (Eventually.of_forall fun n => hKO (hZ (ψ n))))
  have hQlim := movingRadiusConvergence (h.subsequence hρ) hE
    (fun δ hδ => hρ.tendsto_atTop.eventually (hH δ hδ)) hzO hZlim
  have hd := hQlim.dist hRlim
  rw [dist_self] at hd
  have hh := hd.eventually_lt_const hε
  obtain ⟨n, hn⟩ := hh.exists
  exact (not_lt_of_ge (hbad (ψ n))) hn

theorem pointedLimits : EnKernelSpec.pointedLimits_type := by
  intro U x s c u E h hE hH
  obtain ⟨⟨r, hr, hfree⟩, _, ⟨_, _, _, _, a, _, _, ha, _⟩, hD, hO⟩ :=
    scaledComplements_limit_geometry U x s c u E h hE hH
  have h₀ := hfree 0 (Metric.mem_ball_self hr)
  have hb := scaledBoundaryDistance_tendsto U x s c u E h hE hH
  have hR := locallyUniformRadius h hE hH
  have he {z : ℂ} (hz : z ∈ pointedKernel E) :=
    pointedKernelBoundaryDistance_eq_infDist_frontier hE ⟨a, ha⟩ hz
  refine ⟨h₀, hD, hO, ⟨hb.1, ?_⟩, hR, ?_⟩
  · intro K hK hKO ε hε
    filter_upwards [hb.2 K hK hKO ε hε] with n hn z hz
    simpa only [← he (hKO hz)] using hn z hz
  · intro l k _ _ hlk z hz
    have hC := hb.1 {z} isCompact_singleton (singleton_subset_iff.mpr hz)
    have hlim := fun (f : ℕ → ℂ → ℝ) (L : ℂ → ℝ)
        (hf : LimitSpec.TendstoLocallyUniformlyOn atTop dist
          (fun n => scaledDomain (c n) (u n) (x n) (s n) (U n)) f (pointedKernel E) L) =>
      Metric.tendsto_nhds.mpr fun ε hε => (hf.2 {z} isCompact_singleton
        (singleton_subset_iff.mpr hz) ε hε).mono fun n hn => hn z (mem_singleton z)
    have hbz := hlim _ _ hb
    have hRz := hlim _ _ hR
    rw [show KerneldefsSpec.pointedKernelBoundaryDistance E z = _ from he hz] at hbz
    have hle : ∀ᶠ n in atTop,
        l * (coveringRadius (U n) (A (c n) (u n) (x n) (s n) z) / s n) ≤
            CoverdefsSpec.boundaryDistance (U n) (A (c n) (u n) (x n) (s n) z) / s n ∧
        CoverdefsSpec.boundaryDistance (U n) (A (c n) (u n) (x n) (s n) z) / s n ≤
            k * (coveringRadius (U n) (A (c n) (u n) (x n) (s n) z) / s n) := by
      filter_upwards [hC] with n hn
      have hh := hlk n _ (hn (mem_singleton z))
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact ⟨div_le_div_of_nonneg_right hh.1 (h.2.1 n).2.2.le,
        div_le_div_of_nonneg_right hh.2 (h.2.1 n).2.2.le⟩
    exact ⟨le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hRz) hbz (hle.mono fun _ hn => hn.1),
      le_of_tendsto_of_tendsto hbz (tendsto_const_nhds.mul hRz) (hle.mono fun _ hn => hn.2)⟩

theorem pointedLimits_subsequence : EnKernelSpec.pointedLimits_subsequence_type := by
  intro U x s c u h
  obtain ⟨φ, E, hφ, hE, hne, hH⟩ := scaledComplements_subsequence U x s c u h
  exact ⟨φ, E, hφ, hE, hne, hH, pointedLimits _ _ _ _ _ E (h.subsequence hφ) hE hH⟩

end YeChenII
