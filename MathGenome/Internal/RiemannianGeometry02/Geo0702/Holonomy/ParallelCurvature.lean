import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Metric
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.ParallelCurvature

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Geo0702

open Set Filter
open scoped Topology
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
  SmoothManifolds.BundleData
open P202.ConnectionData P202.CurveData P202.CurveConnectionData P202.ParallelData
  P202.SecondBianchiData
open P202.Geometry P202.Geometry.ParallelTransport

universe u

variable {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n kind M}

private theorem pointDerivative_tensorSection
    (C : Connection (tangentBundle S)) (R : CurvatureTensor S)
    (hR : ∀ p, covariantDerivative C R p = 0) (X Y Z : Field S)
    (p : M) (V : TangentSpace S p) :
    pointDerivative C (tensorSection R X Y Z).val p V =
      R.val p (pointDerivative C X.val p V) (Y.val p) (Z.val p) +
      R.val p (X.val p) (pointDerivative C Y.val p V) (Z.val p) +
      R.val p (X.val p) (Y.val p) (pointDerivative C Z.val p V) := by
  obtain ⟨W, hW⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p V
  have h := (SecondBianchi.derivative_rule C R p).1 W X Y Z
  rw [hR p] at h
  simp only [LinearMap.zero_apply, tensorDerivativeField, ConnectionForms.section_add_apply,
    ConnectionForms.section_smul_apply, SecondBianchi.tensorSection_apply] at h
  rw [← hW]
  simp only [ConnectionForms.pointDerivative_global]
  simp only [neg_one_smul] at h
  linear_combination (norm := abel) h.symm

private theorem expand_trilinear {F : Type*} [AddCommGroup F] [Module ℝ F]
    (A : F →ₗ[ℝ] F →ₗ[ℝ] F →ₗ[ℝ] F)
    (e f g : Fin n → F) (v w z : Euclidean n) :
    A (∑ i, v i • e i) (∑ j, w j • f j) (∑ k, z k • g k) =
      ∑ i, ∑ j, ∑ k, (v i * (w j * z k)) • A (e i) (f j) (g k) := by
  rw [map_sum A]
  simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_sum (A (e i))]
  simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]

private theorem trilinear_derivative_algebra {F : Type*} [AddCommGroup F] [Module ℝ F]
    (A : F →ₗ[ℝ] F →ₗ[ℝ] F →ₗ[ℝ] F) (e de : Fin n → F)
    (v w z dv dw dz : Euclidean n) :
    (∑ i, ∑ j, ∑ k, (
      (dv i * (w j * z k) + v i * (dw j * z k + w j * dz k)) • A (e i) (e j) (e k) +
        (v i * (w j * z k)) • (A (de i) (e j) (e k) +
          A (e i) (de j) (e k) + A (e i) (e j) (de k)))) =
    A (∑ i, (dv i • e i + v i • de i)) (∑ j, w j • e j) (∑ k, z k • e k) +
      A (∑ i, v i • e i) (∑ j, (dw j • e j + w j • de j)) (∑ k, z k • e k) +
      A (∑ i, v i • e i) (∑ j, w j • e j) (∑ k, (dz k • e k + z k • de k)) := by
  simp_rw [Finset.sum_add_distrib, map_add, LinearMap.add_apply, expand_trilinear]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun k _ => ?_)))
  module

private theorem tensor_evaluation_expansion_derivative
    (C : Connection (tangentBundle S)) (R : CurvatureTensor S)
    (hR : ∀ p, covariantDerivative C R p = 0)
    {c : ℝ → M} {J : Set ℝ} {t : ℝ} (ht : t ∈ J) (hJ : UniqueDiffWithinAt ℝ J t)
    {V : TangentSpace S (c t)} (hV : HasVelocityWithinAt S c J t V)
    (e : Fin n → Field S)
    {v w z : ℝ → Euclidean n} {dv dw dz : Euclidean n}
    (hv : HasDerivWithinAt v dv J t) (hw : HasDerivWithinAt w dw J t)
    (hz : HasDerivWithinAt z dz J t) :
    let F (a : ℝ → Euclidean n) (s : ℝ) := ∑ i, a s i • (e i).val (c s)
    let D (a : ℝ → Euclidean n) (da : Euclidean n) :=
      ∑ i, (da i • (e i).val (c t) + a t i • pointDerivative C (e i).val (c t) V)
    HasCovariantDerivativeWithinAt C c
      (fun s => R.val (c s) (F v s) (F w s) (F z s)) J t
      (R.val _ (D v dv) (F w t) (F z t) + R.val _ (F v t) (D w dw) (F z t) +
        R.val _ (F v t) (F w t) (D z dz)) := by
  intro F D
  let E (i j k : Fin n) := tensorSection R (e i) (e j) (e k)
  let L (i j k : Fin n) (s : ℝ) := (v s i * (w s j * z s k)) • (E i j k).val (c s)
  let DL (i j k : Fin n) :=
    (dv i * (w t j * z t k) + v t i * (dw j * z t k + w t j * dz k)) • (E i j k).val (c t) +
      (v t i * (w t j * z t k)) • pointDerivative C (E i j k).val (c t) V
  have hL (i j k : Fin n) : HasCovariantDerivativeWithinAt C c (L i j k) J t (DL i j k) :=
    CurveCovariantDerivative.derivative_smul C
      (CurveCovariantDerivative.derivative_section C (E i j k) ht hV)
      ((hasDerivWithinAt_pi.mp hv i).mul
        ((hasDerivWithinAt_pi.mp hw j).mul (hasDerivWithinAt_pi.mp hz k)))
  have hsum : HasCovariantDerivativeWithinAt C c (fun s => ∑ i, ∑ j, ∑ k, L i j k s)
      J t (∑ i, ∑ j, ∑ k, DL i j k) :=
    derivative_field_finset_sum C ht hJ hV Finset.univ (fun i s => ∑ j, ∑ k, L i j k s)
      (fun i => ∑ j, ∑ k, DL i j k) (fun i _ =>
        derivative_field_finset_sum C ht hJ hV Finset.univ (fun j s => ∑ k, L i j k s)
          (fun j => ∑ k, DL i j k) (fun j _ =>
            derivative_field_finset_sum C ht hJ hV Finset.univ (L i j) (DL i j)
              (fun k _ => hL i j k)))
  have hexpand : (fun s => ∑ i, ∑ j, ∑ k, L i j k s) =
      (fun s => R.val (c s) (F v s) (F w s) (F z s)) := by
    funext s
    dsimp only [L, E, F, SecondBianchi.tensorSection_apply]
    let basis : Fin n → TangentSpace S (c s) := fun i => (e i).val (c s)
    have heq := (expand_trilinear (R.val (c s)) basis basis basis (v s) (w s) (z s)).symm
    simpa only [basis] using heq
  have hDsum : (∑ i, ∑ j, ∑ k, DL i j k) =
      R.val _ (D v dv) (F w t) (F z t) + R.val _ (F v t) (D w dw) (F z t) +
        R.val _ (F v t) (F w t) (D z dz) := by
    dsimp only [DL, E, D, F, SecondBianchi.tensorSection_apply]
    simp only [pointDerivative_tensorSection C R hR]
    have heq := trilinear_derivative_algebra (R.val (c t)) (fun i => (e i).val (c t))
      (fun i => pointDerivative C (e i).val (c t) V) (v t) (w t) (z t) dv dw dz
    exact heq
  rw [hexpand, hDsum] at hsum
  exact hsum

private theorem tensor_evaluation_parallel
    (C : Connection (tangentBundle S)) (R : CurvatureTensor S)
    (hR : ∀ p, covariantDerivative C R p = 0)
    {c : ℝ → M} {J : Set ℝ} {t : ℝ} (ht : t ∈ J) (hJ : UniqueDiffWithinAt ℝ J t)
    {f g h : (s : ℝ) → TangentSpace S (c s)}
    (hf : HasCovariantDerivativeWithinAt C c f J t 0)
    (hg : HasCovariantDerivativeWithinAt C c g J t 0)
    (hh : HasCovariantDerivativeWithinAt C c h J t 0) :
    HasCovariantDerivativeWithinAt C c (fun s => R.val (c s) (f s) (g s) (h s)) J t 0 := by
  have hfCopy := hf
  obtain ⟨V, hV, U, hU, b, hp, dv, hv, _⟩ := hfCopy
  obtain ⟨dw, hw⟩ := CurveCovariantDerivative.exists_coefficients_deriv C ht hg b hp
  obtain ⟨dz, hz⟩ := CurveCovariantDerivative.exists_coefficients_deriv C ht hh b hp
  obtain ⟨e, he⟩ := local_frame_global_expansion b hp hV.1
  let v := coefficientsAlong b c f
  let w := coefficientsAlong b c g
  let z := coefficientsAlong b c h
  let F (a : ℝ → Euclidean n) (s : ℝ) := ∑ i, a s i • (e i).val (c s)
  let D (a : ℝ → Euclidean n) (da : Euclidean n) :=
    ∑ i, (da i • (e i).val (c t) + a t i • pointDerivative C (e i).val (c t) V)
  have hD (a : (s : ℝ) → TangentSpace S (c s)) (da : Euclidean n)
      (ha : HasCovariantDerivativeWithinAt C c a J t 0)
      (hda : HasDerivWithinAt (coefficientsAlong b c a) da J t) :
      (0 : TangentSpace S (c t)) = D (coefficientsAlong b c a) da :=
    CurveCovariantDerivative.covariantDerivative_unique C ht hJ ha
      (derivative_field_congr C ht ((he a).mono (fun _ hx => hx.symm))
        (derivative_section_expansion C e ht hJ hV hda))
  have hDv : (0 : TangentSpace S (c t)) = D v dv := hD f dv hf hv
  have hDw : (0 : TangentSpace S (c t)) = D w dw := hD g dw hg hw
  have hDz : (0 : TangentSpace S (c t)) = D z dz := hD h dz hh hz
  have hsum := tensor_evaluation_expansion_derivative C R hR ht hJ hV e hv hw hz
  change HasCovariantDerivativeWithinAt C c (fun s => R.val (c s) (F v s) (F w s) (F z s)) J t
    (R.val _ (D v dv) (F w t) (F z t) + R.val _ (F v t) (D w dw) (F z t) +
      R.val _ (F v t) (F w t) (D z dz)) at hsum
  rw [← hDv, ← hDw, ← hDz] at hsum
  simp only [map_zero, LinearMap.zero_apply, add_zero] at hsum
  refine derivative_field_congr C ht ?_ hsum
  filter_upwards [he f, he g, he h] with s hfs hgs hhs
  change f s = F v s at hfs
  change g s = F w s at hgs
  change h s = F z s at hhs
  rw [hfs, hgs, hhs]

private theorem transport_preserves_parallel_tensor
    (C : Connection (tangentBundle S)) (R : CurvatureTensor S)
    (hR : ∀ p, covariantDerivative C R p = 0)
    {a b : ℝ} (c : PiecewiseC1Curve S a b) (s t : Icc a b)
    (X Y Z : TangentSpace S (c s)) :
    transport C c s t (R.val (c s) X Y Z) =
      R.val (c t) (transport C c s t X) (transport C c s t Y) (transport C c s t Z) := by
  let f := selectedField C c s X
  let g := selectedField C c s Y
  let h := selectedField C c s Z
  let k := selectedField C c s (R.val (c s) X Y Z)
  let r (x : ℝ) := R.val (c x) (f x) (g x) (h x)
  have hf := (Geo0701.C0104.selectedField_parallel C c s X).1
  have hg := (Geo0701.C0104.selectedField_parallel C c s Y).1
  have hh := (Geo0701.C0104.selectedField_parallel C c s Z).1
  have hk := (Geo0701.C0104.selectedField_parallel C c s (R.val (c s) X Y Z)).1
  have hp (i : Fin c.pieces) (hi : c.node i.castSucc < c.node i.succ) :
      ∀ x ∈ Icc (c.node i.castSucc) (c.node i.succ),
        HasCovariantDerivativeWithinAt C c r (Icc (c.node i.castSucc) (c.node i.succ)) x 0 :=
    fun x hx => tensor_evaluation_parallel C R hR hx (uniqueDiffOn_Icc hi x hx)
      (hf.2.2 i hi x hx) (hg.2.2 i hi x hx) (hh.2.2 i hi x hx)
  have hinit : k s = r s := by simp only [k, r, f, g, h, selectedField_initial]
  change k t = r t
  refine propagate_on_partition c.node c.monotone_node (fun x => k x = r x) ?_ ?_ hinit t ?_
  · intro i x hx heq y hy
    rcases lt_or_eq_of_le (c.monotone_node (Fin.castSucc_le_succ i)) with hi | hi
    · have hsub : Icc (c.node i.castSucc) (c.node i.succ) ⊆ Icc a b :=
        fun _ hz => ⟨(PiecewiseCurves.node_mem c i.castSucc).1.trans hz.1,
          hz.2.trans (PiecewiseCurves.node_mem c i.succ).2⟩
      have hr : ContinuousOn (fun z => (⟨c z, r z⟩ :
          Bundle.TotalSpace (Euclidean n) (TangentSpace S)))
          (Icc (c.node i.castSucc) (c.node i.succ)) := by
        intro z hz
        obtain ⟨_, hV, _, _, frame, hframe, _, hcoeff, _⟩ := hp i hi z hz
        exact field_continuousWithinAt_of_coefficients frame hframe hV.1 hcoeff.continuousWithinAt
      exact parallel_unique_on_piece C hi.le (c.regular i) (c.continuousOn.mono hsub)
        (hk.1.mono hsub) hr (hk.2.2 i hi) (hp i hi) hx heq y hy
    · rw [hi, Icc_self] at hx hy
      rw [show y = x from hy.trans hx.symm]
      exact heq
  · simpa only [c.first_node, c.last_node] using s.property
  · simpa only [c.first_node, c.last_node] using t.property

private theorem fiberCast_tensor (R : CurvatureTensor S) {p q : M} (hpq : p = q)
    (X Y Z : TangentSpace S p) :
    fiberCast hpq (R.val p X Y Z) =
      R.val q (fiberCast hpq X) (fiberCast hpq Y) (fiberCast hpq Z) := by
  cases hpq
  rfl

/-- A parallel smooth trilinear tensor is intertwined by the transport
between any two times in a piecewise smooth path. -/
theorem parallelTransportAt_preserves_parallel_tensor
    (C : Connection (tangentBundle S)) (R : CurvatureTensor S)
    (hR : ∀ p, covariantDerivative C R p = 0)
    {a b : ℝ} (γ : PiecewiseSmoothPath S a b) (s t : Icc a b)
    (X Y Z : TangentSpace S (γ s)) :
    parallelTransportAt C γ s t (R.val (γ s) X Y Z) =
      R.val (γ t) (parallelTransportAt C γ s t X) (parallelTransportAt C γ s t Y)
        (parallelTransportAt C γ s t Z) := by
  simp only [parallelTransportAt, fiberCast_tensor,
    transport_preserves_parallel_tensor C R hR]

theorem parallelTransport_preserves_curvature :
    Specs.Geo0702.Holonomy.ParallelCurvature.TransportPreservesCurvature.{u} := by
  intro n M _ S g C _ R _ hR a b p q γ X Y Z
  change BasedPath.parallelTransport C γ (R.val p X Y Z) =
    R.val q (BasedPath.parallelTransport C γ X) (BasedPath.parallelTransport C γ Y)
      (BasedPath.parallelTransport C γ Z)
  let δ := γ.val
  let s : Icc a b := ⟨a, left_mem_Icc.mpr δ.ordered⟩
  let t : Icc a b := ⟨b, right_mem_Icc.mpr δ.ordered⟩
  have h := parallelTransportAt_preserves_parallel_tensor C R hR δ s t
    (fiberCast γ.property.1.symm X) (fiberCast γ.property.1.symm Y)
    (fiberCast γ.property.1.symm Z)
  have hcast := fiberCast_tensor R γ.property.1.symm X Y Z
  change fiberCast γ.property.1.symm (R.val p X Y Z) =
    R.val (δ s) (fiberCast γ.property.1.symm X) (fiberCast γ.property.1.symm Y)
      (fiberCast γ.property.1.symm Z) at hcast
  rw [← hcast] at h
  exact (congrArg (fiberCast γ.property.2) h).trans (fiberCast_tensor R γ.property.2 _ _ _)

end Geo0702
