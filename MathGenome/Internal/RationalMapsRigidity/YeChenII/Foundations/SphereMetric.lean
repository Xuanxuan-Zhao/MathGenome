import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.SphereMetric
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Disk

open Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open D12Complex (SphereCoordinate sphereCoordinate finiteCoordinate)
open D12Complex.Chordal
open YeChenII.SphereMetricSpec

noncomputable section
namespace YeChenII

/-! Use the canonical definitions in `DiskSpec` throughout the proofs. -/

private theorem stereo_norm (x : DiskSpec.S) : ‖stereographic x‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using stereographic_mem_sphere x

private theorem chordal_le_one (x y : DiskSpec.S) : chordal x y ≤ 1 := by
  rw [chordal_half_chord, dist_eq_norm]
  have h := norm_sub_le (stereographic x) (stereographic y)
  rw [stereo_norm, stereo_norm] at h
  linarith

private theorem sphericalDist_nonneg (x y : DiskSpec.S) : 0 ≤ DiskSpec.sphericalDist x y :=
  Real.arcsin_nonneg.mpr (chordal_nonneg x y)

private theorem sphericalDist_le_half_pi (x y : DiskSpec.S) : DiskSpec.sphericalDist x y ≤ Real.pi / 2 :=
  Real.arcsin_le_pi_div_two _

theorem sphericalChordalBounds : sphericalChordalBounds_type := by
  intro x y
  have hs : Real.sin (DiskSpec.sphericalDist x y) = chordal x y :=
    Real.sin_arcsin (by linarith [chordal_nonneg x y]) (chordal_le_one x y)
  rw [← hs]
  exact ⟨rfl, Real.mul_le_sin (sphericalDist_nonneg x y) (sphericalDist_le_half_pi x y),
    Real.sin_le (sphericalDist_nonneg x y)⟩

private theorem sphericalDist_angle (x y : DiskSpec.S) :
    2 * DiskSpec.sphericalDist x y = InnerProductGeometry.angle (stereographic x) (stereographic y) := by
  have hc := (sphericalChordalBounds x y).1
  rw [chordal_half_chord, dist_eq_norm] at hc
  have hn := norm_sub_sq_real (stereographic x) (stereographic y)
  rw [stereo_norm, stereo_norm] at hn
  apply Real.injOn_cos
  · exact ⟨by linarith [sphericalDist_nonneg x y], by linarith [sphericalDist_le_half_pi x y]⟩
  · exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  rw [Real.cos_two_mul', InnerProductGeometry.cos_angle, stereo_norm, stereo_norm]
  nlinarith [congrArg (fun a : ℝ => a ^ 2) hc, Real.sin_sq_add_cos_sq (DiskSpec.sphericalDist x y)]

private theorem sphericalDist_triangle (x y z : DiskSpec.S) :
    DiskSpec.sphericalDist x z ≤ DiskSpec.sphericalDist x y + DiskSpec.sphericalDist y z := by
  have h := InnerProductGeometry.angle_le_angle_add_angle
    (stereographic x) (stereographic y) (stereographic z)
  rw [← sphericalDist_angle, ← sphericalDist_angle, ← sphericalDist_angle] at h
  linarith

private theorem sphericalDist_comm (x y : DiskSpec.S) : DiskSpec.sphericalDist x y = DiskSpec.sphericalDist y x := by
  unfold DiskSpec.sphericalDist
  rw [chordal_comm]

theorem sphericalMetric : sphericalMetric_type := by
  obtain ⟨m, ht, hm, _, _⟩ := chordal_metric
  have ho (s : Set DiskSpec.S) : IsOpen s ↔
      ∀ x ∈ s, ∃ ε > 0, ∀ y, chordal x y < ε → y ∈ s := by
    change @IsOpen DiskSpec.S (inferInstance : TopologicalSpace D12Complex.RiemannSphere) s ↔ _
    rw [← ht]
    rw [@Metric.isOpen_iff DiskSpec.S m.toPseudoMetricSpace]
    simp only [Set.subset_def, @Metric.mem_ball DiskSpec.S m.toPseudoMetricSpace, hm]
    exact forall_congr' fun x => imp_congr_right fun _ =>
      exists_congr fun ε => and_congr_right fun _ =>
        forall_congr' fun y => by rw [chordal_comm y x]
  have hs (s : Set DiskSpec.S) : IsOpen s ↔
      ∀ x ∈ s, ∃ ε > 0, ∀ y, DiskSpec.sphericalDist x y < ε → y ∈ s := by
    rw [ho]
    constructor
    · intro h x hx
      obtain ⟨ε, hp, hε⟩ := h x hx
      exact ⟨ε, hp, fun y hy => hε y (lt_of_le_of_lt (sphericalChordalBounds x y).2.2 hy)⟩
    · intro h x hx
      obtain ⟨ε, hp, hε⟩ := h x hx
      refine ⟨2 / Real.pi * ε, by positivity, fun y hy => hε y ?_⟩
      exact lt_of_mul_lt_mul_left
        (lt_of_le_of_lt (sphericalChordalBounds x y).2.1 hy) (by positivity)
  refine ⟨MetricSpace.ofDistTopology DiskSpec.sphericalDist ?_ sphericalDist_comm sphericalDist_triangle hs ?_,
    rfl, fun _ _ => rfl, inferInstance⟩
  · intro x
    simp [DiskSpec.sphericalDist, chordal_self]
  · intro x y h
    exact (chordal_eq_zero_iff x y).mp (Real.arcsin_eq_zero_iff.mp h)

private theorem dist_zero_infty : DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) DiskSpec.sphereInfty = Real.pi / 2 := by
  change Real.arcsin (chordal (DiskSpec.sphereFinite 0) DiskSpec.sphereInfty) = _
  rw [chordal_infty.2 0 |>.1]
  simp

theorem sphericalDiameter : sphericalDiameter_type := by
  unfold sphericalDiameter_type DiskSpec.sphericalDiam
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · exact ⟨_, DiskSpec.sphereFinite 0, mem_univ _, DiskSpec.sphereInfty, mem_univ _, rfl⟩
  · rintro d ⟨x, -, y, -, rfl⟩
    exact sphericalDist_le_half_pi x y
  · intro a ha
    exact ⟨Real.pi / 2, ⟨DiskSpec.sphereFinite 0, mem_univ _, DiskSpec.sphereInfty, mem_univ _, dist_zero_infty.symm⟩, ha⟩

theorem sphericalLineElement : sphericalLineElement_type := by
  intro w v P hP
  simp only [mem_insert_iff, mem_singleton_iff] at hP
  rcases hP with rfl | rfl
  · obtain ⟨V, hV, hn⟩ := D12Complex.SphericalDerivative.stereographic_line_element w v
    exact ⟨V, hV, by rw [hn]; ring⟩
  · obtain ⟨V, hV, hn⟩ := D12Complex.SphericalDerivative.reciprocal_line_element w v
    exact ⟨V, hV, by rw [hn]; ring⟩

theorem rotationAt_isometry : rotationAt_isometry_type := by
  intro c u x
  obtain ⟨M, hM, hrot⟩ := rotationAt_mobius c u x
  refine ⟨?_, fun p q => congrArg Real.arcsin (rotationAt_chordal c u x p q)⟩
  change Function.Bijective (rotationAt c u x)
  rw [hrot]
  exact D12Complex.Mobius.mobiusMap_bijective M hM

private theorem dist_zero_finite (z : ℂ) :
    DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) (DiskSpec.sphereFinite z) = Real.arctan ‖z‖ := by
  change Real.arcsin (chordal (DiskSpec.sphereFinite 0) (DiskSpec.sphereFinite z)) = _
  rw [chordal_finite, Real.arctan_eq_arcsin]
  simp [add_comm]

theorem physicalChart_dist :
    physicalChart_dist_type := by
  intro c u x hx r hr Z
  unfold DiskSpec.A
  nth_rw 1 [← rotationAt_center c u x hx]
  rw [(rotationAt_isometry c u x).2, dist_zero_finite,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

private theorem exists_rotation_center (x : DiskSpec.S) :
    ∃ c : SphereCoordinate, ∃ u : DiskSpec.UnitPhase,
      x ∈ (sphereCoordinate c).source ∧ DiskSpec.rotationAt c u x (DiskSpec.sphereFinite 0) = x := by
  let u : DiskSpec.UnitPhase := ⟨1, norm_one⟩
  by_cases hx : x = DiskSpec.sphereInfty
  · subst x
    have h : DiskSpec.sphereInfty ∈ (sphereCoordinate .reciprocal).source := OnePoint.infty_ne_coe 0
    exact ⟨.reciprocal, u, h, rotationAt_center .reciprocal u _ h⟩
  · exact ⟨.finite, u, hx, rotationAt_center .finite u x hx⟩

theorem physicalChart_disk :
    physicalChart_disk_type := by
  intro c u x hx r hr t ht ht'
  have hR := (rotationAt_isometry c u x).2
  have hzero := rotationAt_center c u x hx
  ext y
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    change DiskSpec.sphericalDist x (DiskSpec.A c u x r Z) < t
    rw [physicalChart_dist c u x hx r hr Z]
    change dist Z 0 < _ at hZ
    rw [dist_zero_right, lt_div_iff₀ hr, mul_comm] at hZ
    calc
      _ < Real.arctan (Real.tan t) := Real.arctan_strictMono hZ
      _ = t := Real.arctan_tan (by linarith [Real.pi_pos]) ht'
  · intro hy
    obtain ⟨p, rfl⟩ := (rotationAt_isometry c u x).1.surjective y
    change DiskSpec.sphericalDist x (DiskSpec.rotationAt c u x p) < t at hy
    nth_rw 1 [← hzero] at hy
    rw [hR] at hy
    induction p using OnePoint.rec with
    | infty =>
      change DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) DiskSpec.sphereInfty < t at hy
      rw [dist_zero_infty] at hy
      linarith
    | coe z =>
      change DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) (DiskSpec.sphereFinite z) < t at hy
      rw [dist_zero_finite, ← Real.arctan_tan (by linarith [Real.pi_pos] : -(Real.pi/2) < t) ht',
        Real.arctan_strictMono.lt_iff_lt] at hy
      refine ⟨(r : ℂ)⁻¹ * z, ?_, ?_⟩
      · change dist ((r : ℂ)⁻¹ * z) 0 < _
        rw [dist_zero_right, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
          ← div_eq_inv_mul, div_lt_div_iff_of_pos_right hr]
        exact hy
      · have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
        unfold DiskSpec.A
        rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
        rfl

open D12Complex.Mobius (Coefficients Regular mobiusMap mobiusMap_mul regular_mul
  mobiusMap_finite)

private theorem physicalChart_holomorphic (c : SphereCoordinate) (u : DiskSpec.UnitPhase)
    (x : DiskSpec.S) (r : ℝ) (hr : 0 < r) (Z : ℂ) :
    D12Complex.PlaneSphereHolomorphicAt (DiskSpec.A c u x r) Z := by
  obtain ⟨M, hM, hrot⟩ := rotationAt_mobius c u x
  let B : Coefficients := !![(r : ℂ), 0; 0, 1]
  have hr₀ : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hB : Regular B := by simpa [Regular, B, Matrix.det_fin_two] using hr₀
  have hscale (z : ℂ) : mobiusMap B (DiskSpec.sphereFinite z) =
      DiskSpec.sphereFinite ((r : ℂ) * z) := by
    rw [mobiusMap_finite _ _ (by simp [B])]
    simp [B]
  have hchart : DiskSpec.A c u x r = fun z => mobiusMap (M * B) (DiskSpec.sphereFinite z) := by
    funext z
    rw [mobiusMap_mul _ _ hM hB, Function.comp_apply, hscale, ← hrot]
    rfl
  rw [hchart]
  have prove (M : Coefficients) (hM : Regular M) :
      D12Complex.PlaneSphereHolomorphicAt (fun z => mobiusMap M (DiskSpec.sphereFinite z)) Z := by
    let n : ℂ → ℂ := fun z => M 0 0 * z + M 0 1
    let d : ℂ → ℂ := fun z => M 1 0 * z + M 1 1
    have hn : D12Complex.HolomorphicGermAt n Z :=
      ⟨univ, mem_univ _, isOpen_univ, fun z _ => by dsimp [n]; fun_prop⟩
    have hd : D12Complex.HolomorphicGermAt d Z :=
      ⟨univ, mem_univ _, isOpen_univ, fun z _ => by dsimp [d]; fun_prop⟩
    have hpair (z : ℂ) : n z ≠ 0 ∨ d z ≠ 0 := by
      simpa [n, d] using D12Complex.Mobius.image_pair_nonzero M hM z 1 (Or.inr one_ne_zero)
    have he (z : ℂ) : mobiusMap M (DiskSpec.sphereFinite z) = D12Complex.Mobius.spherePair (n z) (d z) := by
      change mobiusMap M (D12Complex.sphereFinite z) = _
      rw [← D12Complex.Mobius.spherePair_self z,
        D12Complex.Mobius.mobiusMap_pair _ _ _ (Or.inr one_ne_zero)]
      simp [n, d]
    simpa only [he] using D12Complex.Mobius.planeSphereHolomorphicAt_pair hn hd (hpair Z)
  exact prove _ (regular_mul _ _ hM hB)

private theorem physicalChart_velocity (c : SphereCoordinate) (u : DiskSpec.UnitPhase) (x : DiskSpec.S)
    (r : ℝ) (hr : 0 < r) (Z V : ℂ) :
    ∃ W : Euclidean3,
      HasDerivAt (fun t : ℝ => stereographic (DiskSpec.A c u x r (Z + t • V))) W 0 ∧
      ‖W‖ / 2 = r * ‖V‖ / (1 + r ^ 2 * ‖Z‖ ^ 2) := by
  let E : ℂ → DiskSpec.S := fun z => DiskSpec.rotationAt c u x (DiskSpec.sphereFinite z)
  have hA : DiskSpec.A c u x 1 = E := by
    funext z
    simp [DiskSpec.A, E]
  have hd (w : ℂ) : DifferentiableAt ℝ (stereographic ∘ E) w := by
    rw [← hA]
    exact (D12Complex.Marty.stereographic_differential _ _
      (physicalChart_holomorphic c u x 1 one_pos w)).1
  let w : ℂ := (r : ℂ) * Z
  let v : ℂ := (r : ℂ) * V
  have hdiff : DifferentiableAt ℝ (fun t : ℝ => stereographic (E (w + t • v))) 0 :=
    (hd _).comp 0 (by fun_prop)
  obtain ⟨W, hW, hn⟩ :=
    D12Complex.SphericalDerivative.line_element_of_chordal E
      (fun p q => rotationAt_chordal c u x _ _) w v hdiff
  have he : (fun t : ℝ => stereographic (DiskSpec.A c u x r (Z + t • V))) =
      fun t : ℝ => stereographic (E (w + t • v)) := by
    funext t
    simp [DiskSpec.A, E, w, v, mul_add, Complex.real_smul, mul_left_comm]
  refine ⟨W, he ▸ hW, ?_⟩
  rw [hn]
  simp only [v, w, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
  ring

theorem physicalChart_lineElement : physicalChart_lineElement_type := by
  intro c u x _ r hr Z V
  exact physicalChart_velocity c u x r hr Z V

private theorem physicalChart_scalar_deriv (c : SphereCoordinate) (u : DiskSpec.UnitPhase) (x : DiskSpec.S)
    (r : ℝ) (hr : 0 < r) (Z : ℂ) (hZ : DiskSpec.A c u x r Z ≠ DiskSpec.sphereInfty) :
    let F := finiteCoordinate ∘ DiskSpec.A c u x r
    HasDerivAt F (deriv F Z) Z ∧
      ‖deriv F Z‖ / (1 + ‖F Z‖ ^ 2) = r / (1 + r ^ 2 * ‖Z‖ ^ 2) := by
  dsimp only
  let P := DiskSpec.A c u x r
  have hP := physicalChart_holomorphic c u x r hr Z
  have hF := (D12Complex.planeSphereHolomorphicAt_iff_chart P Z .finite hZ).mp hP |>.2
  refine ⟨hF.differentiableAt.hasDerivAt, ?_⟩
  have hd := D12Complex.Marty.stereographic_differential P Z hP
  have hcurve : HasDerivAt (fun t : ℝ => Z + t • (1 : ℂ)) (1 : ℂ) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).smul_const (1 : ℂ)).const_add Z using 1 <;> simp
  have hd' : HasFDerivAt (stereographic ∘ P) (fderiv ℝ (stereographic ∘ P) Z)
      (Z + (0 : ℝ) • (1 : ℂ)) := by simpa only [zero_smul, add_zero] using hd.1.hasFDerivAt
  have hh := hd'.comp_hasDerivAt 0 hcurve
  obtain ⟨W, hW, hn⟩ := physicalChart_velocity c u x r hr Z 1
  change HasDerivAt (fun t : ℝ => stereographic (P (Z + t • (1 : ℂ)))) _ 0 at hh
  have hv := hd.2 (1 : ℂ)
  rw [hh.unique hW, D12Complex.SphericalDerivative.sphericalDeriv_finite P Z hZ] at hv
  simp only [norm_one, mul_one] at hv hn
  change ‖W‖ = 2 * (‖deriv (finiteCoordinate ∘ P) Z‖ / (1 + ‖(finiteCoordinate ∘ P) Z‖ ^ 2)) at hv
  linarith

private theorem sphereFinite_embedding : MeasurableEmbedding DiskSpec.sphereFinite :=
  OnePoint.isOpenEmbedding_coe.measurableEmbedding

private theorem physicalChart_injective (c : SphereCoordinate) (u : DiskSpec.UnitPhase) (x : DiskSpec.S)
    (r : ℝ) (hr : 0 < r) : Function.Injective (DiskSpec.A c u x r) := by
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  intro a b hab
  exact mul_left_cancel₀ hn (sphereFinite_embedding.injective
    ((rotationAt_isometry c u x).1.injective hab))

private theorem complex_derivative_det (d : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ).det = ‖d‖ ^ 2 := by
  rw [ContinuousLinearMap.det]
  change ((ContinuousLinearMap.toSpanSingleton ℂ d).toLinearMap.restrictScalars ℝ).det = _
  rw [LinearMap.det_restrictScalars]
  change Algebra.norm ℝ (ContinuousLinearMap.toSpanSingleton ℂ d).det = _
  rw [ContinuousLinearMap.det_toSpanSingleton, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

private theorem sphericalDensity_measurable : Measurable DiskSpec.sphericalDensity := by
  unfold DiskSpec.sphericalDensity
  exact (continuous_const.add (continuous_norm.pow 2)).measurable.inv

theorem physicalChart_lintegral :
    physicalChart_lintegral_type := by
  intro c u x _ r hr U hU f hf
  let P := DiskSpec.A c u x r
  let F := finiteCoordinate ∘ P
  let V := U ∩ P ⁻¹' ({DiskSpec.sphereInfty}ᶜ)
  let g : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal ((DiskSpec.sphericalDensity z) ^ 2)
  have hg : Measurable g := (sphericalDensity_measurable.pow_const 2).ennreal_ofReal
  have hP : Continuous P :=
    continuous_iff_continuousAt.mpr (fun z => (physicalChart_holomorphic c u x r hr z).1)
  have hV : MeasurableSet V := hU.inter ((measurableSet_singleton _).compl.preimage hP.measurable)
  have hfin (z : ℂ) (hz : z ∈ V) : DiskSpec.sphereFinite (F z) = P z :=
    D12Complex.sphere_eq_finiteCoordinate_of_ne_infty hz.2 |>.symm
  have hF : InjOn F V := fun a ha b hb hab =>
    physicalChart_injective c u x r hr (by change P a = P b; rw [← hfin a ha, ← hfin b hb, hab])
  have hD : ∀ z ∈ V, HasFDerivWithinAt F
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F z)).restrictScalars ℝ) V z := by
    intro z hz
    exact ((physicalChart_scalar_deriv c u x r hr z hz.2).1.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hFV : MeasurableSet (F '' V) := measurable_image_of_fderivWithin hV hD hF
  have he : P '' V = DiskSpec.sphereFinite '' (F '' V) := by
    rw [image_image]
    exact image_congr (fun z hz => (hfin z hz).symm)
  have hVae : V =ᵐ[DiskSpec.planeArea] U := by
    by_cases h : (P ⁻¹' {DiskSpec.sphereInfty}).Nonempty
    · obtain ⟨a, ha⟩ := h
      have hEq : P ⁻¹' {DiskSpec.sphereInfty} = {a} := by
        ext b
        exact ⟨fun hb => mem_singleton_iff.mpr (physicalChart_injective c u x r hr
          ((mem_singleton_iff.mp hb).trans (mem_singleton_iff.mp ha).symm)),
          fun hb => (mem_singleton_iff.mp hb).symm ▸ ha⟩
      have hnull : ∀ᵐ z ∂DiskSpec.planeArea, z ∉ ({a} : Set ℂ) := by
        rw [ae_iff]
        simp [DiskSpec.planeArea]
      filter_upwards [hnull] with z hz
      apply propext
      change (z ∈ U ∧ z ∉ P ⁻¹' {DiskSpec.sphereInfty}) ↔ z ∈ U
      simp [hEq, hz]
    · have hh : P ⁻¹' {DiskSpec.sphereInfty} = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      filter_upwards [] with z
      apply propext
      change (z ∈ U ∧ z ∉ P ⁻¹' {DiskSpec.sphereInfty}) ↔ z ∈ U
      simp [hh]
  have himage : P '' V =ᵐ[DiskSpec.sphericalArea] P '' U := by
    have hnull : ∀ᵐ z ∂DiskSpec.sphericalArea, z ∉ ({DiskSpec.sphereInfty} : Set DiskSpec.S) := by
      rw [ae_iff]
      simpa [DiskSpec.sphericalArea_infty_type] using sphericalArea_infty
    filter_upwards [hnull] with z hz
    apply propext
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha.1, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ⟨ha, hz⟩, rfl⟩
  change (∫⁻ z in P '' U, f z ∂DiskSpec.sphericalArea) = _
  rw [← setLIntegral_congr himage, he]
  change (∫⁻ z in DiskSpec.sphereFinite '' (F '' V), f z ∂Measure.map DiskSpec.sphereFinite (DiskSpec.planeArea.withDensity g)) = _
  rw [sphereFinite_embedding.restrict_map, sphereFinite_embedding.lintegral_map,
    preimage_image_eq _ sphereFinite_embedding.injective]
  rw [setLIntegral_withDensity_eq_setLIntegral_mul DiskSpec.planeArea hg
    (show Measurable (fun z => f (DiskSpec.sphereFinite z)) from hf.comp sphereFinite_embedding.measurable) hFV]
  change (∫⁻ z in F '' V, g z * f (DiskSpec.sphereFinite z) ∂DiskSpec.planeArea) = _
  unfold DiskSpec.planeArea at hVae ⊢
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hV hD hF,
    ← setLIntegral_congr hVae]
  apply setLIntegral_congr_fun hV
  intro z hz
  dsimp only
  rw [complex_derivative_det, abs_of_nonneg (sq_nonneg _), hfin z hz, ← mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm _ (f (P z))]
  congr 2
  have h := (physicalChart_scalar_deriv c u x r hr z hz.2).2
  change ‖deriv F z‖ / (1 + ‖F z‖ ^ 2) = _ at h
  change ‖deriv F z‖ ^ 2 * ((1 + ‖F z‖ ^ 2)⁻¹) ^ 2 = _
  have h2 : (‖deriv F z‖ / (1 + ‖F z‖ ^ 2)) ^ 2 =
      (r / (1 + r ^ 2 * ‖z‖ ^ 2)) ^ 2 := congrArg (fun a : ℝ => a ^ 2) h
  rw [div_pow, div_pow] at h2
  simpa only [div_eq_mul_inv, inv_pow] using h2

theorem physicalChart_area :
    physicalChart_area_type := by
  intro c u x hx r hr U hU
  simpa using physicalChart_lintegral c u x hx r hr U hU
    (fun _ => 1) measurable_const

theorem physicalChart_null : physicalChart_null_type := by
  intro c u x hx r hr U
  let P := DiskSpec.A c u x r
  let g : ℂ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (r ^ 2 / (1 + r ^ 2 * ‖z‖ ^ 2) ^ 2)
  have hg : Measurable g := by
    apply Measurable.ennreal_ofReal
    fun_prop
  have hpos : ∀ᵐ z ∂DiskSpec.planeArea, g z ≠ 0 :=
    Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have measurable_null_iff (V : Set ℂ) (hV : MeasurableSet V) :
      DiskSpec.sphericalArea (P '' V) = 0 ↔ DiskSpec.planeArea V = 0 := by
    change DiskSpec.sphericalArea (DiskSpec.A c u x r '' V) = 0 ↔ _
    rw [physicalChart_area c u x hx r hr V hV]
    change (∫⁻ z in V, g z ∂DiskSpec.planeArea) = 0 ↔ _
    rw [← withDensity_apply _ hV]
    exact ⟨fun h => withDensity_absolutelyContinuous' hg.aemeasurable hpos h,
      fun h => withDensity_absolutelyContinuous _ _ h⟩
  constructor
  · intro hU
    obtain ⟨V, hUV, hV, hV₀⟩ := exists_measurable_superset_of_null hU
    have hP : Measurable P :=
      (continuous_iff_continuousAt.mpr
        (fun z => (physicalChart_holomorphic c u x r hr z).1)).measurable
    exact measure_mono_null (image_subset_iff.mp hUV)
      ((measurable_null_iff _ (hV.preimage hP)).mp
        (measure_mono_null (image_preimage_subset P V) hV₀))
  · intro hU
    obtain ⟨V, hUV, hV, hV₀⟩ := exists_measurable_superset_of_null hU
    exact measure_mono_null (image_mono hUV) ((measurable_null_iff V hV).mpr hV₀)

private def meridian (t : ℝ) : DiskSpec.S :=
  if t = Real.pi / 2 then DiskSpec.sphereInfty else DiskSpec.sphereFinite (Real.tan t : ℂ)

private theorem meridian_zero : meridian 0 = DiskSpec.sphereFinite 0 := by
  simp [meridian, Real.pi_div_two_pos.ne]

private theorem meridian_dist (s t : ℝ) (hs : s ∈ Icc 0 (Real.pi / 2))
    (ht : t ∈ Icc 0 (Real.pi / 2)) : DiskSpec.sphericalDist (meridian s) (meridian t) = |s - t| := by
  have hst : |s - t| ≤ Real.pi / 2 := abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  have hs' (h : s ≠ Real.pi / 2) := lt_of_le_of_ne hs.2 h
  have ht' (h : t ≠ Real.pi / 2) := lt_of_le_of_ne ht.2 h
  have htans : Real.tan s ≥ 0 := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hs.1 hs.2
  have htant : Real.tan t ≥ 0 := Real.tan_nonneg_of_nonneg_of_le_pi_div_two ht.1 ht.2
  have hcos (a : ℝ) (ha : a ∈ Ico 0 (Real.pi / 2)) :
      1 / Real.sqrt (1 + Real.tan a ^ 2) = Real.cos a := by
    rw [← Real.cos_arctan, Real.arctan_tan (by linarith [ha.1, Real.pi_div_two_pos]) ha.2]
  have hsin (a : ℝ) (ha : a ∈ Ico 0 (Real.pi / 2)) :
      Real.tan a / Real.sqrt (1 + Real.tan a ^ 2) = Real.sin a := by
    rw [← Real.sin_arctan, Real.arctan_tan (by linarith [ha.1, Real.pi_div_two_pos]) ha.2]
  change Real.arcsin (chordal (meridian s) (meridian t)) = _
  rw [← Real.arcsin_sin (by linarith [abs_nonneg (s - t), Real.pi_div_two_pos] :
    -(Real.pi / 2) ≤ |s - t|) hst]
  congr 1
  by_cases h1 : s = Real.pi / 2 <;> by_cases h2 : t = Real.pi / 2
  · simp [meridian, h1, h2, chordal_self]
  · rw [meridian, ite_eq_left h1, meridian, ite_eq_right h2, (chordal_infty.2 _).2,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htant, hcos t ⟨ht.1, ht' h2⟩,
      h1, abs_of_nonneg (sub_nonneg.mpr ht.2), Real.sin_pi_div_two_sub]
  · rw [meridian, ite_eq_right h1, meridian, ite_eq_left h2, (chordal_infty.2 _).1,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htans, hcos s ⟨hs.1, hs' h1⟩,
      h2, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub, Real.sin_pi_div_two_sub]
  · rw [meridian, ite_eq_right h1, meridian, ite_eq_right h2, chordal_finite, ← Complex.ofReal_sub]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htans, abs_of_nonneg htant]
    nth_rw 1 [← abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg (1 + Real.tan s ^ 2))
      (Real.sqrt_nonneg (1 + Real.tan t ^ 2)))]
    rw [← abs_div,
      ← Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos] : |s - t| ≤ Real.pi),
      Real.sin_sub, ← hsin s ⟨hs.1, hs' h1⟩, ← hcos t ⟨ht.1, ht' h2⟩,
      ← hcos s ⟨hs.1, hs' h1⟩, ← hsin t ⟨ht.1, ht' h2⟩]
    congr 1
    ring

private theorem radial_geodesic (p : DiskSpec.S) :
    ∃ γ : ℝ → DiskSpec.S, γ 0 = DiskSpec.sphereFinite 0 ∧ γ (DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) p) = p ∧
    ∀ s ∈ Icc 0 (DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) p), ∀ t ∈ Icc 0 (DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) p),
      DiskSpec.sphericalDist (γ s) (γ t) = |s - t| := by
  induction p using OnePoint.rec with
  | infty =>
    have h : DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) (OnePoint.infty : DiskSpec.S) = Real.pi / 2 := dist_zero_infty
    rw [h]
    exact ⟨meridian, meridian_zero, by rw [meridian, ite_eq_left rfl]; rfl, fun s hs t ht => meridian_dist s t hs ht⟩
  | coe z =>
    have h : DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) (↑z : DiskSpec.S) = Real.arctan ‖z‖ := dist_zero_finite z
    rw [h]
    let u : DiskSpec.UnitPhase := if hz : z = 0 then ⟨1, norm_one⟩ else
      ⟨z / (‖z‖ : ℂ), by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z),
          div_self (norm_ne_zero_iff.mpr hz)]⟩
    refine ⟨DiskSpec.phaseRotation u ∘ meridian, ?_, ?_, ?_⟩
    · rw [Function.comp_apply, meridian_zero]
      change DiskSpec.sphereFinite ((u : ℂ) * 0) = _
      rw [mul_zero]
    · rw [Function.comp_apply, meridian, ite_eq_right (Real.arctan_lt_pi_div_two _).ne, Real.tan_arctan]
      change DiskSpec.sphereFinite ((u : ℂ) * (‖z‖ : ℂ)) = DiskSpec.sphereFinite z
      congr 1
      by_cases hz : z = 0
      · simp [hz]
      · simp only [u, dite_eq_right hz]
        apply div_mul_cancel₀
        exact_mod_cast norm_ne_zero_iff.mpr hz
    · intro s hs t ht
      change Real.arcsin (chordal (DiskSpec.phaseRotation u (meridian s)) (DiskSpec.phaseRotation u (meridian t))) = _
      rw [phaseRotation_chordal]
      exact meridian_dist s t ⟨hs.1, hs.2.trans (Real.arctan_lt_pi_div_two _).le⟩
        ⟨ht.1, ht.2.trans (Real.arctan_lt_pi_div_two _).le⟩

theorem sphericalGeodesic :
    sphericalGeodesic_type := by
  intro x y
  obtain ⟨c, u, _, hc⟩ := exists_rotation_center x
  obtain ⟨p, rfl⟩ := (rotationAt_isometry c u x).1.surjective y
  obtain ⟨γ, h0, h1, hγ⟩ := radial_geodesic p
  have hd : DiskSpec.sphericalDist x (DiskSpec.rotationAt c u x p) = DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) p :=
    calc
      _ = DiskSpec.sphericalDist (DiskSpec.rotationAt c u x (DiskSpec.sphereFinite 0)) (DiskSpec.rotationAt c u x p) :=
        congrArg (fun a => DiskSpec.sphericalDist a (DiskSpec.rotationAt c u x p)) hc.symm
      _ = _ := (rotationAt_isometry c u x).2 _ _
  refine ⟨DiskSpec.rotationAt c u x ∘ γ, by simpa only [Function.comp_apply, h0] using hc, ?_, ?_⟩
  · rw [Function.comp_apply, hd, h1]
  · rw [hd]
    intro s hs t ht
    rw [Function.comp_apply, Function.comp_apply, (rotationAt_isometry c u x).2]
    exact hγ s hs t ht

private def radialIntegrand (r : ℝ) : ℝ := r / (1 + r ^ 2) ^ 2

private def radialPrimitive (r : ℝ) : ℝ := -(1 + r ^ 2)⁻¹ / 2

private theorem radial_hasDerivAt (r : ℝ) :
    HasDerivAt radialPrimitive (radialIntegrand r) r := by
  have hn : 1 + r ^ 2 ≠ 0 := by positivity
  have hd := (((hasDerivAt_id r).pow 2).const_add 1).inv hn
  convert hd.neg.div_const 2 using 1
  · rfl
  · simp [radialIntegrand]
    ring

private theorem radial_integrand_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ radialIntegrand r :=
  div_nonneg hr (sq_nonneg _)

private theorem radial_polar (T : Set ℝ) (hT : MeasurableSet T) :
    (∫⁻ z in (fun z : ℂ => ‖z‖) ⁻¹' T, ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹ ^ 2)) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ r in Ioi (0 : ℝ) ∩ T, ENNReal.ofReal (radialIntegrand r) := by
  let W : Set ℂ := (fun z : ℂ => ‖z‖) ⁻¹' T
  let G : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹ ^ 2)
  have hW : MeasurableSet W := hT.preimage continuous_norm.measurable
  change (∫⁻ z in W, G z) = _
  rw [← lintegral_indicator hW, ← Complex.lintegral_comp_polarCoord_symm]
  change (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    ENNReal.ofReal p.1 * W.indicator G (Complex.polarCoord.symm p)) = _
  have hP : Continuous (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
    change Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p)
    simp_rw [Complex.polarCoord_symm_apply]
    fun_prop
  have hG : Measurable G := (sphericalDensity_measurable.pow_const 2).ennreal_ofReal
  have hm : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 * W.indicator G (Complex.polarCoord.symm p)) :=
    measurable_fst.ennreal_ofReal.mul ((hG.indicator hW).comp hP.measurable)
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hm.aemeasurable,
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator (measurableSet_Ioi.inter hT),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro r
  by_cases hr : r ∈ Ioi (0 : ℝ)
  · have hr' : 0 < r := hr
    rw [indicator_of_mem hr]
    by_cases hrt : r ∈ T
    · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) ∩ T from ⟨hr, hrt⟩)]
      have h1 (θ : ℝ) : W.indicator G (Complex.polarCoord.symm (r, θ)) =
          ENNReal.ofReal ((1 + r ^ 2)⁻¹ ^ 2) := by
        have hn : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hr']
        have hm : Complex.polarCoord.symm (r, θ) ∈ W := by
          change ‖Complex.polarCoord.symm (r, θ)‖ ∈ T
          rwa [hn]
        rw [indicator_of_mem hm]
        exact congrArg (fun a : ℝ => ENNReal.ofReal ((1 + a ^ 2)⁻¹ ^ 2)) hn
      have h2 : ENNReal.ofReal r * ENNReal.ofReal ((1 + r ^ 2)⁻¹ ^ 2) =
          ENNReal.ofReal (radialIntegrand r) := by
        rw [← ENNReal.ofReal_mul hr'.le]
        congr 1
        rw [radialIntegrand, div_eq_mul_inv, inv_pow]
      simp_rw [h1, h2]
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
        show Real.pi - (-Real.pi) = 2 * Real.pi by ring, mul_comm]
    · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) ∩ T from fun h => hrt h.2), mul_zero]
      have h1 (θ : ℝ) : W.indicator G (Complex.polarCoord.symm (r, θ)) = 0 := by
        apply indicator_of_notMem
        change ‖Complex.polarCoord.symm (r, θ)‖ ∉ T
        rwa [Complex.norm_polarCoord_symm, abs_of_pos hr']
      simp only [h1, mul_zero, lintegral_zero]
  · rw [indicator_of_notMem hr, indicator_of_notMem (show r ∉ Ioi (0 : ℝ) ∩ T from fun h => hr h.1), mul_zero]

private theorem radial_plane_total :
    (∫⁻ z : ℂ, ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹ ^ 2)) = ENNReal.ofReal Real.pi := by
  have hlim : Tendsto radialPrimitive atTop (𝓝 0) := by
    have hpow : Tendsto (fun r : ℝ => r ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
    have hsum : Tendsto (fun r : ℝ => 1 + r ^ 2) atTop atTop :=
      tendsto_atTop_mono (fun r => by linarith) hpow
    have h := tendsto_inv_atTop_zero.comp hsum
    change Tendsto (fun r : ℝ => -(1 + r ^ 2)⁻¹ / 2) atTop (𝓝 0)
    simpa using h.neg.div_const 2
  have hd : ∀ r ∈ Ici (0 : ℝ), HasDerivAt radialPrimitive (radialIntegrand r) r :=
    fun r _ => radial_hasDerivAt r
  have hpos : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ radialIntegrand r :=
    fun _ hr => radial_integrand_nonneg hr.out.le
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim
  have hI := integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim
  have h0 : 0 - radialPrimitive 0 = 1 / 2 := by norm_num [radialPrimitive]
  have hp := radial_polar univ MeasurableSet.univ
  rw [preimage_univ, setLIntegral_univ, inter_univ] at hp
  rw [hp, ← ofReal_integral_eq_lintegral_ofReal hi
    (ae_restrict_of_forall_mem measurableSet_Ioi hpos), hI, h0, ← ENNReal.ofReal_mul (by positivity)]
  ring_nf

private theorem radial_plane_disk (R : ℝ) (hR : 0 ≤ R) :
    (∫⁻ z in DiskSpec.disk 0 R, ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹ ^ 2)) =
      ENNReal.ofReal (Real.pi * (R ^ 2 / (1 + R ^ 2))) := by
  have hp := radial_polar (Iio R) measurableSet_Iio
  have he : (fun z : ℂ => ‖z‖) ⁻¹' Iio R = DiskSpec.disk 0 R := by
    ext z
    change ‖z‖ < R ↔ dist z 0 < R
    rw [dist_zero_right]
  rw [he, show Ioi (0 : ℝ) ∩ Iio R = Ioo 0 R by rfl] at hp
  have hc : Continuous radialIntegrand := by
    unfold radialIntegrand
    exact continuous_id.div₀ (by fun_prop) (fun r => by positivity)
  have hi : IntegrableOn radialIntegrand (Ioo 0 R) :=
    hc.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self
  have hI : ∫ r in Ioo 0 R, radialIntegrand r = radialPrimitive R - radialPrimitive 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => radial_hasDerivAt r)
      (hc.intervalIntegrable _ _)
  rw [hp, ← ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem measurableSet_Ioo
    (fun r hr => radial_integrand_nonneg hr.1.le)), hI, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_num [radialPrimitive]
  field_simp
  ring

theorem sphericalArea_total : sphericalArea_total_type := by
  unfold sphericalArea_total_type DiskSpec.sphericalArea
  rw [Measure.map_apply sphereFinite_embedding.measurable MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact radial_plane_total

theorem sphericalArea_disk : sphericalArea_disk_type := by
  intro x t ht ht'
  obtain ⟨c, u, hx, hc⟩ := exists_rotation_center x
  rcases ht'.eq_or_lt with rfl | htlt
  · have he : DiskSpec.sphericalDisk x (Real.pi / 2) =
        (DiskSpec.A c u x 1) '' univ := by
      ext y
      obtain ⟨p, rfl⟩ := (rotationAt_isometry c u x).1.surjective y
      have hdist : DiskSpec.sphericalDist x (DiskSpec.rotationAt c u x p) = DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) p := by
        nth_rw 1 [← hc]
        exact (rotationAt_isometry c u x).2 _ _
      change DiskSpec.sphericalDist x (DiskSpec.rotationAt c u x p) < Real.pi / 2 ↔ _
      rw [hdist]
      induction p using OnePoint.rec with
      | infty =>
        change DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) DiskSpec.sphereInfty < Real.pi / 2 ↔ _
        rw [dist_zero_infty, lt_self_iff_false]
        refine ⟨False.elim, ?_⟩
        rintro ⟨z, -, hz⟩
        exact OnePoint.coe_ne_infty ((↑(1 : ℝ) : ℂ) * z)
          ((rotationAt_isometry c u x).1.injective hz)
      | coe z =>
        change DiskSpec.sphericalDist (DiskSpec.sphereFinite 0) (DiskSpec.sphereFinite z) < Real.pi / 2 ↔ _
        rw [dist_zero_finite]
        exact ⟨fun _ => ⟨z, mem_univ _, by
          change DiskSpec.rotationAt c u x (DiskSpec.sphereFinite ((↑(1 : ℝ) : ℂ) * z)) =
            DiskSpec.rotationAt c u x (DiskSpec.sphereFinite z)
          simp⟩,
          fun _ => Real.arctan_lt_pi_div_two _⟩
    rw [he, physicalChart_area c u x hx 1 one_pos univ MeasurableSet.univ,
      setLIntegral_univ]
    rw [Real.sin_pi_div_two]
    simpa [DiskSpec.planeArea, div_eq_mul_inv, inv_pow] using radial_plane_total
  · rw [← physicalChart_disk c u x hx 1 one_pos t ht htlt, div_one,
      physicalChart_area c u x hx 1 one_pos (DiskSpec.disk 0 (Real.tan t))
        (show MeasurableSet (DiskSpec.disk 0 (Real.tan t)) from Metric.isOpen_ball.measurableSet)]
    have htan : 0 ≤ Real.tan t := Real.tan_nonneg_of_nonneg_of_le_pi_div_two ht ht'
    have hs : Real.sin t ^ 2 = Real.tan t ^ 2 / (1 + Real.tan t ^ 2) := by
      have he := Real.sin_arctan (Real.tan t)
      rw [Real.arctan_tan (by linarith [Real.pi_div_two_pos]) htlt] at he
      rw [he, div_pow, Real.sq_sqrt (by positivity)]
    rw [hs]
    simpa [DiskSpec.planeArea, div_eq_mul_inv, inv_pow] using radial_plane_disk (Real.tan t) htan

theorem sphericalArea_disk_bounds : sphericalArea_disk_bounds_type := by
  intro x t ht ht'
  rw [sphericalArea_disk x t ht ht']
  have hlo := Real.mul_le_sin ht ht'
  have hhi := Real.sin_le ht
  have hn : 0 ≤ 2 / Real.pi * t := by positivity
  refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
  · have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hlo 2) Real.pi_pos.le
    convert hm using 1
    field_simp
    ring
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn.trans hlo) hhi 2) Real.pi_pos.le

private theorem sphericalDisk_open (x : DiskSpec.S) (r : ℝ) : IsOpen (DiskSpec.sphericalDisk x r) := by
  obtain ⟨m, ht, hd, _⟩ := sphericalMetric
  change @IsOpen DiskSpec.S (inferInstance : TopologicalSpace D12Complex.RiemannSphere) _
  rw [← ht]
  have he : DiskSpec.sphericalDisk x r = @Metric.ball DiskSpec.S m.toPseudoMetricSpace x r := by
    ext y
    change DiskSpec.sphericalDist x y < r ↔ @dist DiskSpec.S m.toDist y x < r
    rw [hd, sphericalDist_comm]
  rw [he]
  exact @Metric.isOpen_ball DiskSpec.S m.toPseudoMetricSpace x r

theorem sphericalPacking : sphericalPacking_type := by
  classical
  intro x R ρ centers hρ hR hsmall hcent hsep
  have hρ' : ρ ≤ Real.pi / 2 := by linarith
  have hd : PairwiseDisjoint (↑centers : Set DiskSpec.S) (fun y => DiskSpec.sphericalDisk y ρ) := by
    intro y hy z hz hyz
    refine disjoint_left.mpr fun v hv hw => ?_
    have hm := sphericalDist_triangle y v z
    rw [sphericalDist_comm v z] at hm
    change DiskSpec.sphericalDist y v < ρ at hv
    change DiskSpec.sphericalDist z v < ρ at hw
    linarith [hsep y hy z hz hyz]
  have hsub : (⋃ y ∈ centers, DiskSpec.sphericalDisk y ρ) ⊆ DiskSpec.sphericalDisk x (R + ρ) := by
    intro z hz
    simp only [mem_iUnion] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have hxy := hcent y hy
    change DiskSpec.sphericalDist x y < R at hxy
    change DiskSpec.sphericalDist y z < ρ at hz
    change DiskSpec.sphericalDist x z < R + ρ
    linarith [sphericalDist_triangle x y z]
  have hsum : (∑ _y ∈ centers, ENNReal.ofReal ((4 / Real.pi) * ρ ^ 2)) ≤
      ENNReal.ofReal (Real.pi * (R + ρ) ^ 2) := calc
    _ ≤ ∑ y ∈ centers, DiskSpec.sphericalArea (DiskSpec.sphericalDisk y ρ) :=
      Finset.sum_le_sum fun y _ =>
        (sphericalArea_disk_bounds y ρ hρ.le hρ').1
    _ = DiskSpec.sphericalArea (⋃ y ∈ centers, DiskSpec.sphericalDisk y ρ) :=
      (measure_biUnion_finset hd fun y _ => (sphericalDisk_open y ρ).measurableSet).symm
    _ ≤ DiskSpec.sphericalArea (DiskSpec.sphericalDisk x (R + ρ)) := measure_mono hsub
    _ ≤ _ := (sphericalArea_disk_bounds x _ (by positivity) hsmall).2
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hsum
  have hw : 0 < (4 / Real.pi) * ρ ^ 2 := by positivity
  apply (le_div_iff₀ hw).mpr at hsum
  convert hsum using 1
  field_simp

theorem sphericalIntrinsicDistance :
    sphericalIntrinsicDistance_type := by
  intro m hm x y
  let _ : MetricSpace DiskSpec.S := m
  let _ : TopologicalSpace DiskSpec.S := m.toUniformSpace.toTopologicalSpace
  let _ : PseudoEMetricSpace DiskSpec.S := m.toPseudoMetricSpace.toPseudoEMetricSpace
  let L := DiskSpec.sphericalDist x y
  have hL : 0 ≤ L := sphericalDist_nonneg x y
  have hd (p q : DiskSpec.S) : edist p q = ENNReal.ofReal (DiskSpec.sphericalDist p q) :=
    (@edist_dist DiskSpec.S m.toPseudoMetricSpace p q).trans (congrArg ENNReal.ofReal (hm p q))
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := sphericalGeodesic x y
  let P : ℝ → DiskSpec.S := fun t => γ (L * t)
  have hparam (s : ℝ) (hs : s ∈ Icc 0 1) : L * s ∈ Icc 0 L :=
    ⟨mul_nonneg hL hs.1, mul_le_of_le_one_right hL hs.2⟩
  have hP (s : ℝ) (hs : s ∈ Icc 0 1) (t : ℝ) (ht : t ∈ Icc 0 1) :
      dist (P s) (P t) = L * |s - t| := by
    change @dist DiskSpec.S m.toDist (P s) (P t) = _
    rw [hm]
    change DiskSpec.sphericalDist (γ (L * s)) (γ (L * t)) = _
    rw [hγ _ (hparam s hs) _ (hparam t ht), ← mul_sub, abs_mul, abs_of_nonneg hL]
  have hcont : ContinuousOn P (Icc 0 1) :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨L, hL⟩)
      (fun s hs t ht => (hP s hs t ht).le.trans_eq (by rw [Real.dist_eq]; rfl))).continuousOn
  have hP0 : P 0 = x := by simpa [P] using hγ0
  have hP1 : P 1 = y := by simpa [P, L] using hγ1
  refine ⟨⟨P, hcont, hP0, hP1, ?_⟩, ?_⟩
  · have he (s : ℝ) (hs : s ∈ Icc 0 1) (t : ℝ) (ht : t ∈ Icc 0 1) :
        edist (P s) (P t) = edist (L * s) (L * t) := by
      rw [@edist_dist DiskSpec.S m.toPseudoMetricSpace, hP s hs t ht, edist_dist, Real.dist_eq,
        ← mul_sub, abs_mul, abs_of_nonneg hL]
    have hv : eVariationOn P (Icc 0 1) = eVariationOn (fun t : ℝ => L * t) (Icc 0 1) := by
      unfold eVariationOn
      apply iSup_congr
      rintro ⟨n, u, _, hu⟩
      exact Finset.sum_congr rfl fun i _ => he _ (hu (i + 1)) _ (hu i)
    change ENNReal.ofReal L = eVariationOn P (Icc 0 1)
    have hmono : Monotone (fun t : ℝ => L * t) := fun a b hab => mul_le_mul_of_nonneg_left hab hL
    rw [hv, ← univ_inter (Icc (0 : ℝ) 1), (hmono.monotoneOn (univ : Set ℝ)).eVariationOn_eq (mem_univ _) (mem_univ _)]
    simp
  · rintro z ⟨Q, _, hQ0, hQ1, rfl⟩
    have hh := eVariationOn.edist_le Q h0 h1
    rw [hQ0, hQ1, hd] at hh
    exact hh

theorem sphericalMetricSpeed : sphericalMetricSpeed_type := by
  intro γ a v h
  let D : ℝ → ℝ := fun t => DiskSpec.sphericalDist (γ t) (γ a)
  have hchord (t : ℝ) : chordal (γ t) (γ a) = ‖stereographic (γ t) - stereographic (γ a)‖ / 2 := by
    rw [chordal_half_chord, dist_eq_norm]
  have hD : Tendsto D (𝓝[≠] a) (𝓝 0) := by
    have hc : ContinuousAt (fun t => ‖stereographic (γ t) - stereographic (γ a)‖ / 2) a :=
      (h.continuousAt.sub continuousAt_const).norm.div_const 2
    have ht := Real.continuous_arcsin.continuousAt.tendsto.comp hc.tendsto
    simpa only [D, DiskSpec.sphericalDist, Function.comp_def, ← hchord, chordal_self, Real.arcsin_zero] using
      ht.mono_left nhdsWithin_le_nhds
  have hsin : Tendsto (fun t => Real.sinc (D t)) (𝓝[≠] a) (𝓝 1) := by
    simpa only [Real.sinc_zero, Function.comp_def] using Real.continuous_sinc.continuousAt.tendsto.comp hD
  have hquot : Tendsto (fun t => chordal (γ t) (γ a) / |t - a|) (𝓝[≠] a) (𝓝 (‖v‖ / 2)) := by
    have hs := h.tendsto_slope.norm.div_const 2
    unfold slope at hs
    simpa only [hchord, vsub_eq_sub, norm_smul, norm_inv, Real.norm_eq_abs,
      div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, Function.comp_def] using hs
  have hsinc (t : ℝ) : Real.sinc (D t) * D t = chordal (γ t) (γ a) := by
    rw [(sphericalChordalBounds (γ t) (γ a)).1]
    change Real.sinc (D t) * D t = Real.sin (D t)
    by_cases he : D t = 0
    · simp [he]
    · rw [Real.sinc_of_ne_zero he, div_mul_cancel₀ _ he]
  have hn (t : ℝ) : Real.sinc (D t) ≠ 0 := by
    apply (Real.sinc_pos _).ne'
    rw [abs_of_nonneg (sphericalDist_nonneg (γ t) (γ a))]
    exact (sphericalDist_le_half_pi (γ t) (γ a)).trans_lt (by linarith [Real.pi_pos])
  have ht := hquot.div hsin one_ne_zero
  rw [div_one] at ht
  apply ht.congr
  intro t
  change (chordal (γ t) (γ a) / |t - a|) / Real.sinc (D t) = D t / |t - a|
  rw [← hsinc]
  calc
    _ = ((D t / |t - a|) * Real.sinc (D t)) / Real.sinc (D t) := by ring
    _ = _ := mul_div_cancel_right₀ _ (hn t)

private theorem chartSpeed_of_lineElement {P : ℂ → DiskSpec.S} {z : ℝ → ℂ}
    {a : ℝ} {v : ℂ} {V : Euclidean3} (hz : HasDerivAt z v a)
    (hP : DifferentiableAt ℝ (stereographic ∘ P) (z a))
    (hV : HasDerivAt (fun t : ℝ => stereographic (P (z a + t • v))) V 0) :
    Tendsto (fun t => DiskSpec.sphericalDist (P (z t)) (P (z a)) / |t - a|)
      (𝓝[≠] a) (𝓝 (‖V‖ / 2)) := by
  have hAffine : HasDerivAt (fun t : ℝ => z a + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (z a)
  have hd := hP.hasFDerivAt
  have hd₀ : HasFDerivAt (stereographic ∘ P) (fderiv ℝ (stereographic ∘ P) (z a))
      (z a + (0 : ℝ) • v) := by simpa only [zero_smul, add_zero] using hd
  have hAffine' := hd₀.comp_hasDerivAt 0 hAffine
  change HasDerivAt (fun t : ℝ => stereographic (P (z a + t • v))) _ 0 at hAffine'
  have hEq := hAffine'.unique hV
  have hCurve := hd.comp_hasDerivAt a hz
  rw [hEq] at hCurve
  exact sphericalMetricSpeed (P ∘ z) a V hCurve

/-- The length element evaluated on the velocity of a curve in either standard chart. -/
theorem sphericalChartSpeed : sphericalChartSpeed_type := by
  intro P hP z a v hz
  obtain ⟨V, hV, hn⟩ := sphericalLineElement (z a) v P hP
  have hd : DifferentiableAt ℝ (stereographic ∘ P) (z a) := by
    simp only [mem_insert_iff, mem_singleton_iff] at hP
    rcases hP with rfl | rfl
    · exact D12Complex.SphericalDerivative.differentiable_finiteStereographic (z a)
    · exact D12Complex.SphericalDerivative.differentiable_reciprocalStereographic (z a)
  simpa only [hn] using chartSpeed_of_lineElement hz hd hV

/-- The length element evaluated on the velocity of a curve in a physical chart. -/
theorem physicalChartSpeed : physicalChartSpeed_type := by
  intro c u x hx r hr z a v hz
  obtain ⟨V, hV, hn⟩ := physicalChart_lineElement c u x hx r hr (z a) v
  have hd := (D12Complex.Marty.stereographic_differential _ _
    (physicalChart_holomorphic c u x r hr (z a))).1
  simpa only [hn] using chartSpeed_of_lineElement hz hd hV

end YeChenII
