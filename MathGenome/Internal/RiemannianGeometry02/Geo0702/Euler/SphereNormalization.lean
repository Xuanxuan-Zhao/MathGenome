import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.SphereNormalization
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedIntegration
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ClassicalStokesFormulas
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.RegularDomains
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Integration.ClassicalFormulas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section

namespace Geo0702.Euler.SphereNormalization

open Specs.Geo0702.Euler.SphereNormalization
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.RegularDomainData SmoothManifolds.BoundaryData
  SmoothManifolds.MapData SmoothManifolds.MapClassData SmoothManifolds.EmbeddedData
  SmoothManifolds.FiniteRegularityData SmoothManifolds.ClassicalData
  SmoothManifolds.ClassicalIntegralData SmoothManifolds.LocalIntegrationData
open SmoothManifolds (manifoldContDiffAt_iff_oneChart manifoldContDiff_of_le
  intrinsicBoundary_euclidean)
open SmoothManifolds.ClassicalResults (extendVector_coe)
open Set Filter MeasureTheory
open scoped Matrix Nat Topology

private def kernel (t : ℝ) : ℝ := 2 * t - t ^ 2

private theorem kernel_continuous : Continuous kernel := by
  unfold kernel
  fun_prop

/-- Integrating the derivative of (t - 1)(2t - t²)^(k+1) gives the recurrence. -/
private theorem angular_recurrence (k : ℕ) :
    (2 * (k : ℝ) + 3) * angularIntegral (k + 2) =
      (2 * (k : ℝ) + 2) * angularIntegral (k + 1) := by
  let P : ℝ → ℝ := fun t => (t - 1) * kernel t ^ (k + 1)
  let f : ℝ → ℝ := fun t => (2 * (k : ℝ) + 3) * kernel t ^ (k + 1)
  let g : ℝ → ℝ := fun t => (2 * (k : ℝ) + 2) * kernel t ^ k
  have hderiv (t : ℝ) : HasDerivAt P (f t - g t) t := by
    have hk : HasDerivAt kernel (2 - 2 * t) t := by
      exact (((hasDerivAt_id t).const_mul 2).sub ((hasDerivAt_id t).pow 2)).congr_deriv
        (by simp)
    refine (((hasDerivAt_id t).sub_const 1).mul (hk.pow (k + 1))).congr_deriv ?_
    simp only [f, g, id_eq, Pi.pow_apply, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
      pow_succ, kernel]
    ring
  have hf : Continuous f := continuous_const.mul (kernel_continuous.pow _)
  have hg : Continuous g := continuous_const.mul (kernel_continuous.pow _)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun t _ => hderiv t) ((hf.sub hg).intervalIntegrable 0 1)
  have hends : P 1 - P 0 = 0 := by simp [P, kernel, pow_succ]
  rw [hends, intervalIntegral.integral_sub (hf.intervalIntegrable 0 1)
    (hg.intervalIntegrable 0 1)] at h
  simpa [f, g, angularIntegral, kernel, intervalIntegral.integral_const_mul,
    show k + 2 - 1 = k + 1 by omega] using sub_eq_zero.mp h

theorem angular_integral : AngularIntegral := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1 k]
  clear hm
  induction k with
  | zero => norm_num [angularIntegral, Nat.doubleFactorial]
  | succ k ih =>
    have ha : 2 * (k + 1 + 1) - 1 = (2 * (k + 1) - 1) + 2 := by omega
    have hb : ((2 * (k + 1 + 1) - 1 : ℕ) : ℝ) = 2 * k + 3 := by
      rw [show 2 * (k + 1 + 1) - 1 = 2 * k + 3 by omega]
      push_cast
      ring
    rw [ha, Nat.doubleFactorial_add_two, ← ha, Nat.cast_mul, hb, mul_assoc, mul_left_comm,
      angular_recurrence k, mul_left_comm, ih]
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    ring

private theorem coefficient_mul_area (m : ℕ) (hm : 1 ≤ m) :
    angularCoefficient m * (2 * Real.pi ^ m / ((m - 1)! : ℝ)) = 1 := by
  rw [angularCoefficient, mul_assoc ((2 * Real.pi) ^ m)⁻¹, angular_integral m hm,
    mul_pow]
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hf : ((m - 1)! : ℝ) ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ m = 2 ^ (m - 1) * 2 := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  rw [hpow]
  field_simp

private def definingFunction {d : ℕ} (x : Euclidean d) : ℝ := x ⬝ᵥ x - 1

private theorem definingFunction_contDiff {d : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (definingFunction (d := d)) := by
  unfold definingFunction dotProduct
  fun_prop

private theorem definingFunction_regular {d : ℕ}
    (T : SmoothManifold d .euclidean (Euclidean d)) (R : SmoothManifold 1 .euclidean ℝ)
    (hT : euclideanChart d ∈ T.smoothStructure.val) (hR : HasStandardRealChart R) :
    IsSmoothMap T R definingFunction ∧ IsRegularValue T R definingFunction 0 := by
  let F : Euclidean d → Euclidean 1 := fun x _ => definingFunction x
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_pi.mpr fun _ => definingFunction_contDiff
  have hs : IsSmoothMap T R definingFunction := by
    intro x
    apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ T.smoothStructure.property.1
      R.smoothStructure.property.1 _ _).mpr
    exact ⟨definingFunction_contDiff.continuous.continuousAt, euclideanChart d, hT,
      realChart, hR, mem_univ _, mem_univ _,
      univ, isOpen_univ, mem_univ _, F, hF.contDiffOn, Filter.EventuallyEq.rfl⟩
  refine ⟨hs, fun x hx => ?_⟩
  have hs₁ : ManifoldContDiff 1 T.smoothStructure.val R.smoothStructure.val definingFunction :=
    manifoldContDiff_of_le ⊤ 1 _ _ _ le_top hs
  let L : Euclidean d →L[ℝ] ℝ :=
    ∑ i : Fin d, (2 * x i) • ContinuousLinearMap.proj i
  have hL : HasFDerivAt definingFunction L x := by
    unfold definingFunction dotProduct
    apply HasFDerivAt.sub_const
    have hEach (i : Fin d) : HasFDerivAt (fun z : Euclidean d => z i * z i)
        ((2 * x i) • (ContinuousLinearMap.proj i : Euclidean d →L[ℝ] ℝ)) x := by
      let Q : Euclidean d →L[ℝ] ℝ := ContinuousLinearMap.proj i
      have hscale : Q x • Q + Q x • Q = (2 * x i) • Q := by
        apply ContinuousLinearMap.ext
        intro v
        change x i * v i + x i * v i = (2 * x i) * v i
        ring
      exact ((Q.hasFDerivAt (x := x)).fun_mul Q.hasFDerivAt).congr_fderiv hscale
    exact HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hEach i
  let A : Euclidean d →L[ℝ] Euclidean 1 := ContinuousLinearMap.pi fun _ => L
  have hA : HasFDerivAt F A x := hasFDerivAt_pi.mpr fun _ => hL
  have hcoord : chartDerivative (euclideanChart d) realChart definingFunction x = A :=
    SmoothManifolds.FiniteRegularity.coordinateDerivative_eq _ _ x (mem_univ _) A
      ⟨F, hA, Filter.EventuallyEq.rfl⟩
  apply (SmoothManifolds.MapClasses.chart_invariants T R definingFunction hs₁ x (euclideanChart d)
    realChart hT hR (mem_univ _) (mem_univ _)).2.2.mpr
  rw [hcoord]
  have hx' : x ⬝ᵥ x = 1 := sub_eq_zero.mp hx
  have hAx : L x = 2 := by
    simp only [L, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    change 2 * (x ⬝ᵥ x) = 2
    rw [hx', mul_one]
  intro y
  refine ⟨(y 0 / 2) • x, ?_⟩
  ext i
  rw [Fin.eq_zero i]
  change L ((y 0 / 2) • x) = y 0
  rw [map_smul, hAx, smul_eq_mul, div_mul_cancel₀ _ (by norm_num)]

private theorem ball_preimage (d : ℕ) :
    closedUnitBall d = WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  ext x
  simp only [closedUnitBall, mem_ofPred_eq, mem_preimage, Metric.mem_closedBall, dist_zero_right]
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, pow_two]

private theorem ball_compact (d : ℕ) : IsCompact (closedUnitBall d) := by
  rw [ball_preimage]
  change IsCompact ((WithLp.equiv 2 (Euclidean d)).symm ⁻¹' _)
  rw [← Equiv.image_symm_eq_preimage]
  exact (isCompact_closedBall _ _).image (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))

private theorem ball_volume {d m : ℕ} (hd : d = 2 * m) (hm : 1 ≤ m) :
    volume.real (closedUnitBall d) = Real.pi ^ m / (m ! : ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [Measure.real, ball_preimage, (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (measurableSet_closedBall.nullMeasurableSet)]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = 2 * m := by simp [hd]
  rw [InnerProductSpace.volume_closedBall_of_dim_even hdim]
  simp [ENNReal.toReal_ofReal (show 0 ≤ Real.pi ^ m / (m ! : ℝ) by positivity)]

private theorem radial_divergence {d : ℕ} {D : Set (Euclidean d)}
    (hu : UniqueDiffOn ℝ D) (x : D) :
    divergenceWithin D (extendVector D Subtype.val) x.val = (d : ℝ) := by
  have hder : HasFDerivWithinAt (extendVector D Subtype.val)
      (ContinuousLinearMap.id ℝ (Euclidean d)) D x.val :=
    (hasFDerivAt_id x.val).hasFDerivWithinAt.congr
      (fun z hz => extendVector_coe D Subtype.val ⟨z, hz⟩) (extendVector_coe D Subtype.val x)
  simp [divergenceWithin, partialWithin, hder.fderivWithin (hu x.val x.property), frame]

theorem sphere_area : SphereArea := by
  classical
  intro m hm
  let n := 2 * m - 1
  let D := closedUnitBall (n + 1)
  change ∃ (T : SmoothManifold (n + 1) .euclidean (Euclidean (n + 1)))
    (S : SmoothManifold (n + 1) .halfSpace D) (G : DomainGeometry T D S)
    (β : CompactTopForm G.boundary), _
  obtain ⟨T, hT⟩ := Geo06.ClassicalStokesFormulas.standard_ambient_exists (n + 1)
  obtain ⟨R, hR⟩ := SmoothManifolds.RegularDomains.standard_real_structure
  have ⟨hfs, hfr⟩ := definingFunction_regular T R hT hR
  have hD : sublevel (definingFunction (d := n + 1)) = D := by
    ext x
    exact sub_nonpos (a := x ⬝ᵥ x) (b := (1 : ℝ))
  have hSphere : (definingFunction (d := n + 1)) ⁻¹' {0} = unitSphere (n + 1) := by
    ext x
    exact sub_eq_zero
  have hsublevel := SmoothManifolds.RegularDomains.regular_sublevel T R definingFunction
    (intrinsicBoundary_euclidean T) hR hfs hfr
  change ∃ S : SmoothManifold (n + 1) .halfSpace (sublevel definingFunction),
    IsRegularDomain T (sublevel definingFunction) S ∧
    Subtype.val '' manifoldInterior S = {x | definingFunction x < 0} ∧
    Subtype.val '' intrinsicBoundary S = definingFunction ⁻¹' {0} ∧
    interior (sublevel definingFunction) = {x | definingFunction x < 0} ∧
    frontier (sublevel definingFunction) = definingFunction ⁻¹' {0} at hsublevel
  rw [hD] at hsublevel
  obtain ⟨S, hreg, _, hB, _, _⟩ := hsublevel
  obtain ⟨C⟩ := Geo06.CotangentBundles.exists_cotangent S
  have hX : LocallyContDiffOn 1 D (Subtype.val : D → Euclidean (n + 1)) :=
    fun x => ⟨univ, isOpen_univ, mem_univ _, id, contDiff_id.contDiffOn, fun _ _ => rfl⟩
  obtain ⟨G, _, hflux, _, hstokes⟩ :=
    SmoothManifolds.ClassicalResults.divergence_theorem T hT D S hreg C Subtype.val hX
      (Or.inl (ball_compact (n + 1)))
  obtain ⟨η, β, _, hβ, _, hβint, _⟩ := hstokes _ _
    (Geo06.OrientedIntegration.integral_spec G.orientation)
    (Geo06.OrientedIntegration.integral_spec G.boundaryOrientation)
  refine ⟨T, S, G, β, hT, hreg, hB.trans hSphere, hβ.trans hflux.symm, ?_⟩
  have hu := SmoothManifolds.ClassicalResults.regular_domain_uniqueDiffOn T hT D S hreg
  have hd : n + 1 = 2 * m := by dsimp [n]; omega
  have hi : (∫ x in D, extendScalar D
        (fun p => divergenceWithin D (extendVector D Subtype.val) p.val) x) =
      ((n + 1 : ℕ) : ℝ) * volume.real D := by
    calc
      _ = ∫ _ in D, ((n + 1 : ℕ) : ℝ) := by
        apply setIntegral_congr_fun hreg.1.measurableSet
        intro x hx
        rw [show extendScalar D _ x = divergenceWithin D (extendVector D Subtype.val) x by
          exact dite_eq_left hx, radial_divergence hu ⟨x, hx⟩]
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hval : Specs.Geo06.OrientedIntegration.integralValue G.boundaryOrientation β =
      2 * Real.pi ^ m / ((m - 1)! : ℝ) := by
    rw [← hβint, hi, ball_volume hd hm, hd]
    have hmf : (m ! : ℝ) = m * ((m - 1)! : ℝ) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ]
      rw [Nat.sub_add_cancel hm, Nat.cast_mul]
    rw [hmf]
    push_cast
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    field_simp
  exact ⟨hval, by simpa only [hval] using coefficient_mul_area m hm⟩

end Geo0702.Euler.SphereNormalization
