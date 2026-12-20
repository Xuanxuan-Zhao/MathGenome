import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Curvature.C0515
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Curvature.OneFormWeitzenbock
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.PeriodCriterion
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option linter.style.haveILetI false

noncomputable section

namespace Geo0702.C0515

open SmoothManifolds (ModelKind scalarContDiffAt_iff)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.CurvatureData
open P202.RicciData (ricci)
open P202.Geometry.RicciScalarBianchi (exists_orthonormal_basis)
open P202.Geometry.CurvatureAlgebra (fieldLift fieldLift_value)
open P202.Geometry.ConnectionForms (pointDerivative_global section_ext section_zero_apply)
open P202.Geometry.SmoothMetrics (pairing_self_nonneg)
open Geo0702.RoughData (sectionDerivative oneFormPairing derivativeEvaluation
  roughLaplacian)
open Specs.Geo0702.Curvature.FormData
open Specs.Geo0702.Curvature.OneFormWeitzenbock (covectorValue)
open Specs.Geo0702.Curvature.C0515
open Geo0702.FormData (toCovector)
open MeasureTheory
open scoped BigOperators Topology

open private raisedOneForm raisedOneForm_pairing from MathGenome.Internal.RiemannianGeometry02.Geo0702.Curvature.FormAdjoint
open private raised_derivative_pairing raised_hessian_pairing
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Curvature.OneFormWeitzenbock
open private metric_pair_smooth oneFormPairing_smooth from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.RoughLaplacian

universe u

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

private theorem rough_pairing (g : RiemannianMetric S) (L : Connection (tangentBundle S))
    (hL : IsLeviCivita g L) (α : FormValue S 1) (p : M) (Z : Field S) :
    pairing g p (roughLaplacian g L L (raisedOneForm g α) p) (Z.val p) =
      roughOneFormValue g L (toCovector α) p (Z.val p) := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g p
  let e := fun i => fieldLift p (b i)
  have he (i : Fin n) : (e i).val p = b i := fieldLift_value p _
  change pairing g p (Geo0702.RoughData.connectionCodifferential g L L
    (sectionDerivative L (raisedOneForm g α)) p) (Z.val p) = _
  rw [Geo0702.connectionCodifferential_frame g L L
    (sectionDerivative L (raisedOneForm g α)) p b e hb he,
    Geo0702.FormAdjoint.roughOneFormTrace g L (toCovector α) p b e hb he]
  let ℓ := (g.form p).flip (Z.val p)
  change ℓ (-∑ i,
    (derivativeEvaluation L L (sectionDerivative L (raisedOneForm g α)) (e i) (e i)).val p) = _
  rw [map_neg ℓ, map_sum ℓ]
  simp only [LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.sub_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact raised_hessian_pairing g L hL α (e i) (e i) Z p

private theorem zero_of_self_pairing (g : RiemannianMetric S) (p : M) (v : TangentSpace S p)
    (hv : pairing g p v v = 0) : v = 0 := by
  by_contra hn
  exact (ne_of_gt (g.positive p v hn)) hv

private theorem self_pairing_locallyConstant (g : RiemannianMetric S)
    (L : Connection (tangentBundle S)) (hL : IsLeviCivita g L) (V : Field S)
    (hV : ∀ X : Field S, L.cov X V = 0) :
    IsLocallyConstant (fun p => pairing g p (V.val p) (V.val p)) := by
  let f : M → ℝ := fun p => pairing g p (V.val p) (V.val p)
  have hf : SmoothManifolds.PartitionData.ScalarSmooth S.smoothStructure.val f :=
    fun p => (scalarContDiffAt_iff _ _ _ _).mpr (metric_pair_smooth g V V p)
  apply SmoothManifolds.PeriodCriterion.locally_constant_of_dFunction_zero S
    (P202.VolumeData.cotangentBundle S) f hf
  funext p
  apply LinearMap.ext
  intro v
  let X := fieldLift p v
  rw [← fieldLift_value p v]
  have hd := hL.2 X V V p
  rw [hV X, section_zero_apply] at hd
  change SmoothManifolds.CovectorData.dFunction S f hf p (X.val p) = 0
  change scalarDerivative S f p (X.val p) = _ at hd
  unfold scalarDerivative scalarGerm at hd
  rw [dite_eq_left (hf p)] at hd
  simpa [pairing, SmoothManifolds.CovectorData.dFunction,
    SmoothManifolds.CovectorData.functionGerm] using hd

/-- Bochner vanishing for smooth harmonic one-forms on a closed manifold. -/
theorem bochner_vanishing : BochnerVanishing.{u} := by
  intro n a M _ S g L hL R hR hClosed hRic α hα
  let V := raisedOneForm g α
  let T := sectionDerivative L V
  let E (p : M) := oneFormPairing g g p (T.val p) (T.val p)
  let K (p : M) := pairing g p (roughLaplacian g L L V p) (V.val p)
  let Q (p : M) := ricci R p (V.val p) (V.val p)
  have hsum (p : M) : K p + Q p = 0 := by
    obtain ⟨s, hs, hw⟩ := Geo0702.OneFormWeitzenbock.formula g L hL R hR α p
    have hst : s = toCovector α := section_ext (fun q => congrFun hs q)
    rw [hst, hα p] at hw
    have hzero : covectorValue p (0 : Fiber (S := S) p 1) = 0 := by
      apply LinearMap.ext
      intro v
      change evaluationEquiv p 1 (0 : Fiber (S := S) p 1) (fun _ => v) = 0
      rw [map_zero, zero_apply]
    rw [hzero] at hw
    have hz := LinearMap.congr_fun hw.symm (V.val p)
    change K p + Q p = 0
    unfold K Q
    rw [rough_pairing g L hL]
    rw [LinearMap.add_apply, LinearMap.zero_apply] at hz
    exact hz
  have hEn (p : M) : 0 ≤ E p := by
    obtain ⟨b, hb⟩ := exists_orthonormal_basis g p
    unfold E
    rw [Geo0702.bundleOneFormPairing_frame g g T T p b hb]
    exact Finset.sum_nonneg fun i _ => pairing_self_nonneg g p _
  have hQn (p : M) : 0 ≤ Q p := hRic p _
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  letI : IsFiniteMeasureOnCompacts (Volume.measure g) :=
    ⟨fun C hC => (Volume.measure_regular g).2.1 C hC⟩
  let W : Field S := ⟨roughLaplacian g L L V, Geo0702.roughLaplacian_smooth g L L V⟩
  have hKc : Continuous K :=
    continuous_iff_continuousAt.mpr (fun p => (metric_pair_smooth g W V p).1)
  have hEc : Continuous E :=
    continuous_iff_continuousAt.mpr (fun p => (oneFormPairing_smooth g g T T p).1)
  have hQeq : Q = fun p => -K p := funext fun p => eq_neg_of_add_eq_zero_right (hsum p)
  have hQc : Continuous Q := hQeq ▸ hKc.neg
  have hcompact (f : M → ℝ) : HasCompactSupport f :=
    hClosed.1.of_isClosed_subset isClosed_closure (Set.subset_univ _)
  have hEi := hEc.integrable_of_hasCompactSupport (μ := Volume.measure g) (hcompact E)
  have hQi := hQc.integrable_of_hasCompactSupport (μ := Volume.measure g) (hcompact Q)
  have henergy : (∫ p, K p ∂Volume.measure g) = ∫ p, E p ∂Volume.measure g :=
    Geo0702.roughLaplacian_energy g g L L V hL hL.2 hClosed
  have htotal : (∫ p, E p ∂Volume.measure g) + (∫ p, Q p ∂Volume.measure g) = 0 := by
    rw [← henergy, hQeq, integral_neg, add_neg_cancel]
  have hEint := integral_nonneg (μ := Volume.measure g) (f := E) hEn
  have hQint := integral_nonneg (μ := Volume.measure g) (f := Q) hQn
  have hE0 : ∀ p, E p = 0 :=
    Volume.eq_zero_of_integral_eq_zero g E hEc hEn hEi
      (le_antisymm (by linarith) hEint)
  have hQ0 : ∀ p, Q p = 0 :=
    Volume.eq_zero_of_integral_eq_zero g Q hQc hQn hQi
      (le_antisymm (by linarith) hQint)
  have hT (p : M) : T.val p = 0 := by
    obtain ⟨b, hb⟩ := exists_orthonormal_basis g p
    have he := hE0 p
    unfold E at he
    rw [Geo0702.bundleOneFormPairing_frame g g T T p b hb] at he
    apply b.ext
    intro i
    change T.val p (b i) = 0
    apply zero_of_self_pairing g p
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) => pairing_self_nonneg g p (T.val p (b j)))).mp he
      i (Finset.mem_univ i)
  have hV (X : Field S) : L.cov X V = 0 := by
    apply section_ext
    intro p
    rw [section_zero_apply, ← pointDerivative_global (tangentBundle S) L V p X]
    change T.val p (X.val p) = 0
    rw [hT p, LinearMap.zero_apply]
  constructor
  · refine ⟨toCovector α, rfl, ?_⟩
    intro X
    apply section_ext
    intro p
    rw [section_zero_apply]
    apply LinearMap.ext
    intro v
    rw [← raised_derivative_pairing g L hL, hV X, section_zero_apply]
    simp [pairing]
  · intro p hpos q hq
    have hp0 : V.val p = 0 := by
      by_contra hn
      exact (ne_of_gt (hpos (V.val p) hn)) (hQ0 p)
    have hconst := (self_pairing_locallyConstant g L hL V hV).apply_eq_of_isPreconnected
      isPreconnected_connectedComponent hq (mem_connectedComponent (x := p))
    have hq0 : V.val q = 0 :=
      zero_of_self_pairing g q _ (hconst.trans (by simp [hp0, pairing]))
    apply (evaluationEquiv q 1).injective
    apply AlternatingMap.ext
    intro v
    rw [map_zero, zero_apply]
    change evaluationEquiv q 1 (α.val q) v = 0
    have hv := raisedOneForm_pairing g α q (v 0)
    change pairing g q (V.val q) (v 0) =
      evaluationEquiv q 1 (α.val q) (fun _ => v 0) at hv
    have hv' : (fun _ : Fin 1 => v 0) = v := funext fun i => congrArg v (Subsingleton.elim 0 i)
    rw [hv', hq0] at hv
    simpa [pairing] using hv.symm

end Geo0702.C0515
