import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DensityPullback
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DensityLine
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentDifferential
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Integration.Densities
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.RegularDomains

namespace Geo06.DensityPullback

open SmoothManifolds (ModelKind SmoothManifold)
open SmoothManifolds.ModelData SmoothManifolds.MapData SmoothManifolds.TangentData
  SmoothManifolds.DifferentialData SmoothManifolds.TangentBundleData
  SmoothManifolds.MetricVolumeData SmoothManifolds.MetricVolumeResults
  SmoothManifolds.OrientationData SmoothManifolds.DensityIntegrationData
  SmoothManifolds.FiniteRegularityData SmoothManifolds.RegularDomainData
  SmoothManifolds.FrameData
open Specs.Geo06.DensityPullback
open Module Set Filter
open scoped Topology

universe u
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

def pullback : pullbackType.{u} := @pullbackValue.{u}

theorem pullback_evaluation : pullback_evaluationType.{u} := by
  intro n a b M N _ _ S T f hf ρ p v
  have he := SmoothManifolds.DensityIntegrationResults.fiber_pullback
    (Specs.Geo06.TangentDifferential.differentialValue S T f hf p) (ρ (f p)) v
  exact ⟨he, fun hd => he.trans (SmoothManifolds.DensityIntegrationResults.tuple_dependent _ _ hd)⟩

theorem pullback_unique : pullback_uniqueType.{u} := by
  intro n a b M N _ _ S T f hf ρ σ hσ
  obtain ⟨K⟩ := Geo06.TangentBundleStructure.fiberCoordinates_exists S
  funext p
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
  let basis := coordinateBasis K c hc ⟨p, hp⟩
  apply (densityCoefficient_bijective K c hc ⟨p, hp⟩).1
  change tupleEvaluation (σ p) basis = tupleEvaluation (pullbackValue S T f hf ρ p) basis
  exact (hσ p basis).trans (pullback_evaluation S T f hf ρ p basis).1.symm

theorem pullback_chart_coefficient : pullback_chart_coefficientType.{u} := by
  intro n a b M N _ _ S T f hf ρ K J c d hc hd p hp hq
  exact SmoothManifolds.DensityIntegrationResults.pullback_chart_coefficient f hf
    (Specs.Geo06.TangentDifferential.differentialValue S T f hf)
    (Geo06.TangentDifferential.differential_spec S T f hf)
    K J c d hc hd p hp hq ρ

theorem pullback_compatible_chart_coefficient :
    pullback_compatible_chart_coefficientType.{u} := by
  intro n a b M N _ _ S T f hf ρ a' b' p c d hc hd
  obtain ⟨hchart, xs, ys, E, J, hxs, hys, hE, hJ, hderiv⟩ :=
    Geo06.TangentDifferential.differential_jacobian_of_compatible_charts S T f hf p c d hc hd
  refine ⟨hchart, xs, ys, E, J, hxs, hys, hE, hJ, ?_⟩
  intro U H hU hp hH he
  let L := Specs.Geo06.TangentDifferential.differentialValue S T f hf p
  let basis := (Pi.basisFun ℝ (Fin n)).map E.symm
  let targetBasis := (Pi.basisFun ℝ (Fin n)).map J.symm
  have hmat : targetBasis.det (L ∘ basis) =
      (Matrix.of (fun i j : Fin n => fderiv ℝ H (c p).val (Pi.single j 1) i)).det := by
    rw [Basis.det_apply]
    congr 1
    ext i j
    change J (L (E.symm ((Pi.basisFun ℝ (Fin n)) j))) i =
      fderiv ℝ H (c p).val (Pi.single j 1) i
    simpa only [LinearEquiv.apply_symm_apply, Pi.basisFun_apply] using congrFun
      (hderiv U H hU hp hH he (E.symm ((Pi.basisFun ℝ (Fin n)) j))) i
  change tupleEvaluation (fiberPullback L (ρ (f p))) basis = _
  rw [SmoothManifolds.DensityIntegrationResults.fiberPullback_basis, hmat, mul_comm]

theorem pullback_continuous : pullback_continuousType.{u} := by
  intro n a b M N _ _ S T f hf ρ hρ
  exact SmoothManifolds.DensityIntegrationResults.pullback_continuous S T f hf
    (Specs.Geo06.TangentDifferential.differentialValue S T f hf)
    (Geo06.TangentDifferential.differential_spec S T f hf) ρ hρ

theorem pullback_smooth : pullback_smoothType.{u} := by
  intro n a b M N _ _ S T f ρ h hρ
  exact SmoothManifolds.DensityIntegrationResults.pullback_smooth S T f h
    (Specs.Geo06.TangentDifferential.differentialValue S T f h.1)
    (Geo06.TangentDifferential.differential_spec S T f h.1) ρ hρ

theorem pullback_support : pullback_supportType.{u} := by
  intro n a b M N _ _ S T f hf ρ
  have hf' : Continuous f := continuous_iff_continuousAt.mpr (fun p => (hf p).1)
  exact SmoothManifolds.DensityIntegralResults.pullback_support (S := S) (T := T) f hf'
    (Specs.Geo06.TangentDifferential.differentialValue S T f hf) ρ

theorem pullback_compact_support : pullback_compact_supportType.{u} := by
  intro n a b M N _ _ S T f hf ρ hproper hcompact
  exact (hproper (sectionSupport ρ) hcompact).of_isClosed_subset isClosed_closure
    (pullback_support S T f hf ρ)

private theorem realSquare_smooth (R : SmoothManifold 1 .euclidean ℝ)
    (hc : realChart ∈ R.smoothStructure.val) :
    IsSmoothMap R R (fun x : ℝ => x ^ 2) := by
  intro x
  apply (Geo06.ManifoldMaps.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞)
    R.smoothStructure.val R.smoothStructure.val R.smoothStructure.property.1
    R.smoothStructure.property.1 (fun x : ℝ => x ^ 2) x).2
  refine ⟨(continuous_id.pow 2).continuousAt, realChart, hc, realChart, hc,
    mem_univ _, mem_univ _, ?_⟩
  refine ⟨univ, isOpen_univ, mem_univ _,
    (fun z : Euclidean 1 => fun _ : Fin 1 => (z 0) ^ 2), ?_, EventuallyEq.rfl⟩
  exact (contDiff_pi.mpr fun _ => ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 1 => ℝ) 0).contDiff.pow 2)).contDiffOn

private theorem realSquare_jacobian (x : ℝ) :
    (Matrix.of (fun i j : Fin 1 =>
      chartDerivative realChart realChart (fun y : ℝ => y ^ 2) x (Pi.single j 1) i)).det =
      2 * x := by
  let P : Euclidean 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let L : Euclidean 1 →L[ℝ] Euclidean 1 :=
    ContinuousLinearMap.pi (fun _ : Fin 1 => (2 * x) • P)
  have hd : HasCoordinateDerivative realChart (fun y : ℝ => (realChart (y ^ 2)).val) x L := by
    refine ⟨(fun z : Euclidean 1 => fun _ : Fin 1 => (z 0) ^ 2), ?_, EventuallyEq.rfl⟩
    apply hasFDerivAt_pi.mpr
    intro i
    change HasFDerivAt ((fun y : ℝ => y ^ 2) ∘ P) ((2 * x) • P) (realChart x).val
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      (hasDerivAt_pow 2 x).comp_hasFDerivAt (realChart x).val P.hasFDerivAt
  have hL : chartDerivative realChart realChart (fun y : ℝ => y ^ 2) x = L :=
    SmoothManifolds.FiniteRegularity.coordinateDerivative_eq realChart
      (fun y : ℝ => (realChart (y ^ 2)).val) x (mem_univ _) L hd
  simp [hL, L, P]

private theorem coordinateEquiv_eq {R : SmoothManifold 1 .euclidean ℝ}
    (K J : FiberCoordinates R) (hc : realChart ∈ R.smoothStructure.val) (x : ℝ) :
    K.equiv realChart hc x (mem_univ x) = J.equiv realChart hc x (mem_univ x) := by
  obtain ⟨k, hk, hK⟩ := K.isCoordinates realChart hc x (mem_univ x)
  obtain ⟨j, hj, hJ⟩ := J.isCoordinates realChart hc x (mem_univ x)
  ext v i
  rw [hK, hJ, show k i = j i from Subtype.ext ((hk i).trans (hj i).symm)]

private theorem realUnitDensity (R : SmoothManifold 1 .euclidean ℝ)
    (hc : realChart ∈ R.smoothStructure.val) (K : FiberCoordinates R) :
    ∃ ρ : DensityField R, IsSmoothDensity ρ ∧
      ∀ x : ℝ, densityCoefficient K realChart hc ⟨x, mem_univ x⟩ (ρ x) = 1 := by
  have hsurj (x : ℝ) := (densityCoefficient_bijective K realChart hc ⟨x, mem_univ x⟩).2 1
  choose ρ hρ using hsurj
  refine ⟨ρ, ?_, hρ⟩
  have hunit (J : FiberCoordinates R) (x : ℝ) :
      densityCoefficient J realChart hc ⟨x, mem_univ x⟩ (ρ x) = 1 := by
    change (ρ x).val (coordinateVector J realChart hc ⟨x, mem_univ x⟩) = 1
    unfold coordinateVector
    rw [← coordinateEquiv_eq K J hc x]
    exact hρ x
  intro J c hchart
  let g : c.source → ℝ := fun p => densityCoefficient J c hchart p (ρ p.val)
  change VectorSmooth (openSubsetAtlas R.smoothStructure.val c.source c.open_source) g
  let U := realChart.source ∩ c.source
  have hU : IsOpen U := realChart.open_source.inter c.open_source
  let factor : U → ℝ := fun p =>
    |transitionDeterminant J c realChart hchart hc ⟨p.val, p.property.2, p.property.1⟩|
  have htransition := Geo06.DensityLine.density_transition R J realChart c hc hchart
  have hs : SmoothManifolds.BundleData.SmoothOnBase R (totalize g) c.source := by
    intro p hp
    have hfactor : VectorSmoothAt R.smoothStructure.val (totalize factor) p :=
      (htransition.1 ⟨p, mem_univ _, hp⟩).totalize hU
    apply hfactor.congr
    filter_upwards [c.open_source.mem_nhds hp] with y hy
    rw [totalize_of_mem g y hy, totalize_of_mem factor y (show y ∈ U from ⟨mem_univ _, hy⟩)]
    let q : U := ⟨y, mem_univ _, hy⟩
    have he : g ⟨y, hy⟩ = factor q *
        densityCoefficient J realChart hc ⟨y, mem_univ y⟩ (ρ y) :=
      (htransition.2 q (ρ y)).2
    exact (he.trans ((congrArg (fun t : ℝ => factor q * t) (hunit J y)).trans
      (mul_one (factor q)))).symm
  simpa only [totalize_of_mem g _ (Subtype.property _)] using
    smoothOnBase_restrict c.source c.open_source (totalize g) hs

theorem square_counterexample : square_counterexampleType := by
  obtain ⟨R, hc⟩ := SmoothManifolds.RegularDomains.standard_real_structure
  obtain ⟨K⟩ := Geo06.TangentBundleStructure.fiberCoordinates_exists R
  obtain ⟨ρ, hρ, hone⟩ := realUnitDensity R hc K
  let h := realSquare_smooth R hc
  have hformula (x : ℝ) :
      densityCoefficient K realChart hc ⟨x, mem_univ x⟩
        (pullbackValue R R (fun y : ℝ => y ^ 2) h ρ x) = 2 * |x| := by
    rw [pullback_chart_coefficient R R (fun y : ℝ => y ^ 2) h ρ
      K K realChart realChart hc hc x (mem_univ _) (mem_univ _),
      hone, one_mul, realSquare_jacobian, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hnd : ¬ DifferentiableAt ℝ
      (fun x : ℝ => densityCoefficient K realChart hc ⟨x, mem_univ x⟩
        (pullbackValue R R (fun y : ℝ => y ^ 2) h ρ x)) 0 := by
    rw [show (fun x : ℝ => densityCoefficient K realChart hc ⟨x, mem_univ x⟩
      (pullbackValue R R (fun y : ℝ => y ^ 2) h ρ x)) = (fun x : ℝ => 2 * |x|)
        from funext hformula]
    exact SmoothManifolds.DensityIntegrationResults.square_nondifferentiable
  refine ⟨R, hc, K, h, ρ, hρ, hone, ?_, hformula, hnd, ?_⟩
  · exact pullback_continuous R R _ h ρ
      (SmoothManifolds.DensityIntegrationResults.smooth_density_continuous ρ hρ)
  · intro hσ
    let g : realChart.source → ℝ := fun p => densityCoefficient K realChart hc p
      (pullbackValue R R (fun y : ℝ => y ^ 2) h ρ p.val)
    have hs : VectorSmoothAt R.smoothStructure.val (totalize g) (0 : ℝ) :=
      (hσ K realChart hc ⟨0, mem_univ _⟩).totalize realChart.open_source
    obtain ⟨W, hW, h0, F, hF, he⟩ := hs.2 realChart hc (mem_univ _)
    have hlin : DifferentiableAt ℝ (fun x : ℝ => (realChart x).val) 0 :=
      differentiableAt_pi.mpr fun _ => differentiableAt_id
    have hd := ((hF.contDiffAt (hW.mem_nhds h0)).differentiableAt (by simp)).comp 0 hlin
    apply hnd
    apply hd.congr_of_eventuallyEq
    filter_upwards [he] with x hx
    exact ((totalize_of_mem g x (mem_univ x)).symm.trans hx.symm : _)

end

end Geo06.DensityPullback
