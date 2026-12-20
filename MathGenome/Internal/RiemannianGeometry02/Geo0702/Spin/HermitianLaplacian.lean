import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.RoughLaplacian
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.HermitianLaplacian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

noncomputable section

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.BundleData SmoothManifolds.BundleMetricData SmoothManifolds.BoundaryData
open SmoothManifolds.ModelData (Euclidean sectionSupport)
open P202.ConnectionData P202.MetricData P202.LeviCivitaData
open P202.Geometry.ConnectionForms (pointDerivative_global section_neg_apply)
open P202.Geometry.CurvatureAlgebra (fieldLift fieldLift_value)
open P202.Geometry.RicciScalarBianchi (exists_orthonormal_basis)
open P202.ScalarData (divergence)
open P202.RicciData (IsOrthonormalBasis)
open Geo0702.BundleData (ComplexStructure HermitianMetric IsHermitianConnection IsMetricCompatible)
open Geo0702.RoughData
open Specs.Geo0702.Spin.HermitianLaplacian
open MeasureTheory
open scoped ComplexConjugate

namespace Geo0702

universe u v w

def hermitianOneFormPairing : FormPairingType.{u,v,w} := @formPairingValue

variable {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
  {B : SmoothVectorBundle S (k + k) ι E} {J : ComplexStructure B}

private def realMetric (h : HermitianMetric J) : SmoothFiberMetric B where
  form p := ((h.form p).compr₂ Complex.reLm)
  symmetric p x y := by
    have he := congrArg Complex.re (h.conjugate_symm p x y)
    exact he
  positive := h.positive
  smooth i j l p hp := by
    have hs := h.smooth i j l p hp
    refine ⟨Complex.continuous_re.continuousAt.comp hs.1, ?_⟩
    intro c hc hpc
    obtain ⟨U, hU, hx, F, hF, hEq⟩ := hs.2 c hc hpc
    refine ⟨U, hU, hx, fun x => (F x).re, ?_, ?_⟩
    · exact Complex.reCLM.contDiff.contDiffOn.comp hF (Set.mapsTo_univ _ _)
    · exact hEq.fun_comp Complex.re

private theorem realMetric_compatible (h : HermitianMetric J) (C : Connection B)
    (hC : IsHermitianConnection J h C) : IsMetricCompatible C (realMetric h).form := by
  intro X s t p
  exact (hC.2 X s t p).1

private def imaginaryTest (s : Section B) : Section B := -J.mulISection s

private theorem imaginaryTest_support (s : Section B) :
    sectionSupport (imaginaryTest (J := J) s).val = sectionSupport s.val := by
  unfold sectionSupport
  congr 1
  ext p
  change (-(J.mulI p (s.val p)) ≠ 0) ↔ s.val p ≠ 0
  rw [neg_ne_zero]
  apply not_congr
  constructor
  · intro hz
    have hh := J.square p (s.val p)
    rw [hz, map_zero] at hh
    exact neg_eq_zero.mp hh.symm
  · intro hz
    rw [hz, map_zero]

private theorem imaginaryTest_derivative (C : Connection B) (h : HermitianMetric J)
    (hC : IsHermitianConnection J h C) (s : Section B) (p : M) (x : TangentSpace S p) :
    (sectionDerivative C (imaginaryTest (J := J) s)).val p x =
      -J.mulI p ((sectionDerivative C s).val p x) := by
  let X := fieldLift (S := S) p x
  have hx : X.val p = x := fieldLift_value p x
  change pointDerivative C (imaginaryTest (J := J) s).val p x =
    -J.mulI p (pointDerivative C s.val p x)
  rw [← hx, pointDerivative_global B C, pointDerivative_global B C]
  change (C.cov X (-J.mulISection s)).val p = -J.mulI p ((C.cov X s).val p)
  rw [map_neg, hC.1 X s, section_neg_apply]
  rfl

private theorem realMetric_imaginary (h : HermitianMetric J) (p : M) (x y : E p) :
    (realMetric h).form p (-J.mulI p x) y = (h.form p x y).im := by
  change (h.form p (-J.mulI p x) y).re = _
  simp [h.linear_i]

private theorem hermitianPairing_frame (g : RiemannianMetric S) (h : HermitianMetric J) (p : M)
    (T U : TangentSpace S p →ₗ[ℝ] E p)
    (b : Module.Basis (Fin n) ℝ (TangentSpace S p)) (hb : IsOrthonormalBasis g p b) :
    formPairingValue g h p T U = ∑ i, h.form p (T (b i)) (U (b i)) := by
  exact bundleMetricTrace_orthonormal g p ((h.form p).compl₁₂ T U) b hb

private theorem formPairing_parts (g : RiemannianMetric S) (h : HermitianMetric J)
    (C : Connection B) (hC : IsHermitianConnection J h C)
    (s : Section B) (T : BundleOneForm B) (p : M) :
    (formPairingValue g h p ((sectionDerivative C s).val p) (T.val p)).re =
        oneFormPairing g (realMetric h) p ((sectionDerivative C s).val p) (T.val p) ∧
    (formPairingValue g h p ((sectionDerivative C s).val p) (T.val p)).im =
        oneFormPairing g (realMetric h) p
          ((sectionDerivative C (imaginaryTest (J := J) s)).val p) (T.val p) := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g p
  rw [hermitianPairing_frame g h p _ _ b hb,
    bundleOneFormPairing_frame g (realMetric h) (sectionDerivative C s) T p b hb,
    bundleOneFormPairing_frame g (realMetric h)
      (sectionDerivative C (imaginaryTest (J := J) s)) T p b hb]
  constructor
  · rw [Complex.re_sum]
    rfl
  · rw [Complex.im_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [imaginaryTest_derivative C h hC, realMetric_imaginary]

theorem hermitianPairing_divergence : DivergenceIdentityType.{u,v,w} := by
  intro n k a M _ S ι E _ _ _ B J g h L C s T hL hC
  have hR := realMetric_compatible h C hC
  obtain ⟨V, hV, dV⟩ := pairing_divergence g (realMetric h) L C s T hL hR
  obtain ⟨W, hW, dW⟩ :=
    pairing_divergence g (realMetric h) L C (imaginaryTest (J := J) s) T hL hR
  refine ⟨V, W, ?_, ?_⟩
  · intro p x
    apply Complex.ext
    · exact hV p x
    · exact (hW p x).trans (realMetric_imaginary h p _ _)
  · intro p
    obtain ⟨hr, hi⟩ := formPairing_parts g h C hC s T p
    apply Complex.ext
    · change divergence L V p = _
      rw [Complex.add_re, hr, dV p]
      rw [show RoughData.connectionCodifferential g L C T p =
        -metricTrace g p (derivativeAt L C T p) from rfl, map_neg, sub_neg_eq_add]
      rfl
    · change divergence L W p = _
      rw [Complex.add_im, hi, dW p]
      rw [show RoughData.connectionCodifferential g L C T p =
        -metricTrace g p (derivativeAt L C T p) from rfl, map_neg, sub_neg_eq_add]
      exact congrArg (_ + ·) (realMetric_imaginary h p _ _)

theorem hermitianTrace_formulas : TraceFormulasType.{u,v,w} := by
  intro n k a M _ S ι E _ _ _ B g L C s T
  refine ⟨connectionCodifferential_smooth g L C T, roughLaplacian_smooth g L C s, ?_⟩
  intro p b e hb he
  exact ⟨connectionCodifferential_frame g L C T p b e hb he,
    roughLaplacian_frame g L C s p b e hb he⟩

theorem hermitianConnection_formalAdjoint : FormalAdjointType.{u,v,w} := by
  intro n k a M _ S ι E _ _ _ B J g h L C s T hL hC hCompact hInterior
  letI : MeasurableSpace M := borel M
  have hR := realMetric_compatible h C hC
  obtain ⟨fr, jr, er⟩ :=
    connection_formalAdjoint g (realMetric h) L C s T hL hR hCompact hInterior
  have hs := imaginaryTest_support (J := J) s
  obtain ⟨fi, ji, ei⟩ := connection_formalAdjoint g (realMetric h) L C
    (imaginaryTest (J := J) s) T hL hR (hs.symm ▸ hCompact) (hs.symm ▸ hInterior)
  let f := fun p => formPairingValue g h p ((sectionDerivative C s).val p) (T.val p)
  let j := fun p => h.form p (s.val p) (connectionCodifferential g L C T p)
  have hfr : (fun p => (f p).re) =
      fun p => oneFormPairing g (realMetric h) p ((sectionDerivative C s).val p) (T.val p) :=
    funext fun p => (formPairing_parts g h C hC s T p).1
  have hfi : (fun p => (f p).im) =
      fun p => oneFormPairing g (realMetric h) p
        ((sectionDerivative C (imaginaryTest (J := J) s)).val p) (T.val p) :=
    funext fun p => (formPairing_parts g h C hC s T p).2
  have hjr : (fun p => (j p).re) =
      fun p => (realMetric h).form p (s.val p) (connectionCodifferential g L C T p) := rfl
  have hji : (fun p => (j p).im) =
      fun p => (realMetric h).form p ((imaginaryTest (J := J) s).val p)
        (connectionCodifferential g L C T p) :=
    funext fun p => (realMetric_imaginary h p _ _).symm
  have hf : Integrable f (Specs.Geo0702.Core.Volume.measureValue g) :=
    Integrable.re_im_iff.mp ⟨hfr.symm ▸ fr, hfi.symm ▸ fi⟩
  have hj : Integrable j (Specs.Geo0702.Core.Volume.measureValue g) :=
    Integrable.re_im_iff.mp ⟨hjr.symm ▸ jr, hji.symm ▸ ji⟩
  refine ⟨hf, hj, Complex.ext ?_ ?_⟩
  · change RCLike.re (∫ p, f p ∂Specs.Geo0702.Core.Volume.measureValue g) =
      RCLike.re (∫ p, j p ∂Specs.Geo0702.Core.Volume.measureValue g)
    rw [← integral_re hf, ← integral_re hj]
    exact hfr.symm ▸ hjr.symm ▸ er
  · change RCLike.im (∫ p, f p ∂Specs.Geo0702.Core.Volume.measureValue g) =
      RCLike.im (∫ p, j p ∂Specs.Geo0702.Core.Volume.measureValue g)
    rw [← integral_im hf, ← integral_im hj]
    exact hfi.symm ▸ hji.symm ▸ ei

theorem hermitianConnection_compactTestAdjoint : CompactTestAdjointType.{u,v,w} := by
  intro n k a M _ S ι E _ _ _ B J g h L C s T hL hC hs hi
  exact hermitianConnection_formalAdjoint g h L C s T hL hC
    (hs.of_isClosed_subset (isClosed_closure.inter isClosed_closure) Set.inter_subset_left)
    (Set.inter_subset_left.trans hi)

private theorem hermitianDiagonal (h : HermitianMetric J) (p : M) (x : E p) :
    0 ≤ (h.form p x x).re ∧ (h.form p x x).im = 0 := by
  constructor
  · by_cases hz : x = 0
    · simp [hz]
    · exact (h.positive p x hz).le
  · have hh : (h.form p x x).im = -(h.form p x x).im :=
      congrArg Complex.im (h.conjugate_symm p x x)
    linarith

theorem hermitianLaplacian_energy : EnergyType.{u,v,w} := by
  intro n k a M _ S ι E _ _ _ B J g h L C s hL hC hs hi
  letI : MeasurableSpace M := borel M
  let μ := Specs.Geo0702.Core.Volume.measureValue g
  let T := sectionDerivative C s
  let f := fun p => formPairingValue g h p (T.val p) (T.val p)
  let j := fun p => h.form p (s.val p) (roughLaplacian g L C s p)
  let j' := fun p => h.form p (roughLaplacian g L C s p) (s.val p)
  obtain ⟨hf, hj, he⟩ := hermitianConnection_compactTestAdjoint g h L C s T hL hC hs hi
  change Integrable f μ at hf
  change Integrable j μ at hj
  change (∫ p, f p ∂μ) = ∫ p, j p ∂μ at he
  have hj' : j' = fun p => conj (j p) := funext fun p => h.conjugate_symm p _ _
  have hpos (p : M) : 0 ≤ (f p).re ∧ (f p).im = 0 := by
    obtain ⟨b, hb⟩ := exists_orthonormal_basis g p
    unfold f
    rw [hermitianPairing_frame g h p _ _ b hb, Complex.re_sum, Complex.im_sum]
    exact ⟨Finset.sum_nonneg fun i _ => (hermitianDiagonal h p (T.val p (b i))).1,
      Finset.sum_eq_zero fun i _ => (hermitianDiagonal h p (T.val p (b i))).2⟩
  have hnonneg : 0 ≤ (∫ p, f p ∂μ).re := by
    change 0 ≤ RCLike.re (∫ p, f p ∂μ)
    rw [← integral_re hf]
    exact integral_nonneg fun p => (hpos p).1
  have him : (∫ p, f p ∂μ).im = 0 := by
    change RCLike.im (∫ p, f p ∂μ) = 0
    rw [← integral_im hf]
    have hz : (fun p => (f p).im) = 0 := funext fun p => (hpos p).2
    change (∫ p, (f p).im ∂μ) = 0
    rw [hz]
    exact integral_zero M ℝ
  have he' : (∫ p, j' p ∂μ) = ∫ p, f p ∂μ := by
    rw [hj', integral_conj, ← he]
    exact Complex.ext (Complex.conj_re _) (by rw [Complex.conj_im, him, neg_zero])
  change Integrable f μ ∧ Integrable j' μ ∧ _ ∧ _ ∧ _
  refine ⟨hf, ?_, he', he'.symm ▸ hnonneg, he'.symm ▸ him⟩
  rw [hj']
  exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hj

end Geo0702
