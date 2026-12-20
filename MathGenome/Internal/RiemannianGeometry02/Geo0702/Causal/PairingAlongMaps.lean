import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.PairingAlongMaps
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoDuality
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.TorsionAndMetric

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

namespace Geo0702.Causal.PairingAlongMaps

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MapData SmoothManifolds.BundleData SmoothManifolds.FrameData
  SmoothManifolds.BundleOperationsData
open P202.ConnectionData P202.CurveConnectionData P202.GeodesicData
  P202.InducedConnectionData P202.TorsionMetricData P202.Geometry
open Geo0701.PseudoMetricData.Specs (PseudoMetric IsLeviCivita IsMetricCompatible)
open Specs.Geo0702.Causal.PairingAlongMaps
open Set Filter

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private noncomputable def pairingFunctional (g : PseudoMetric S) (p : M) :
    Module.Dual ℝ (TensorProduct ℝ (TangentSpace S p) (TangentSpace S p)) :=
  TensorProduct.lift (g.form p)

@[simp] private theorem pairingFunctional_tmul (g : PseudoMetric S) (p : M)
    (x y : TangentSpace S p) :
    pairingFunctional g p (TensorProduct.tmul ℝ x y) = g.form p x y := rfl

private noncomputable def pairingSection (g : PseudoMetric S)
    (T : TensorBundle (tangentBundle S) (tangentBundle S))
    (D : letI := T.space.topology; DualBundle T.space.bundle) :
    letI := T.space.topology
    letI := D.space.topology
    Section D.space.bundle := by
  letI := T.space.topology
  letI := D.space.topology
  refine ⟨pairingFunctional g, ?_⟩
  apply InducedConnections.dual_smooth_of_evaluations T.space.bundle D
  intro s p
  obtain ⟨x, hx⟩ := InducedConnections.exists_tensorPresentation
    (tangentBundle S) (tangentBundle S) T s p
  have hs (x : InducedConnections.TensorPresentation (tangentBundle S) (tangentBundle S)) :
      VectorSmoothAt S.smoothStructure.val
        (fun q => pairingFunctional g q
          ((InducedConnections.tensorPresentationValue
            (tangentBundle S) (tangentBundle S) T x).val q)) p := by
    induction x using TensorProduct.inductionOn with
    | tmul v w =>
      exact (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
        ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp
          (Geo0701.PseudoDuality.pairing_smooth g v w) p)
    | add x y hx hy =>
      simpa only [map_add, ConnectionForms.section_add_apply] using
        (hx.prod hy).postcomp (contDiff_fst.add contDiff_snd)
  apply (hs x).congr
  filter_upwards [hx] with q hq
  rw [hq]

private theorem pairingSection_cov_tmul (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hC : IsMetricCompatible g C)
    (T : TensorBundle (tangentBundle S) (tangentBundle S)) :
    letI := T.space.topology
    ∀ (N : Connection T.space.bundle), TensorRule C C T N →
    ∀ (D : DualBundle T.space.bundle),
    letI := D.space.topology
    ∀ (K : Connection D.space.bundle), DualRule N D K →
      ∀ (X V W : Field S) (p : M),
        (K.cov X (pairingSection g T D)).val p
          (TensorProduct.tmul ℝ (V.val p) (W.val p)) = 0 := by
  letI := T.space.topology
  intro N hN D
  letI := D.space.topology
  intro K hK X V W p
  let VW := InducedConnections.tensorSection (tangentBundle S) (tangentBundle S) T V W
  have hd := hK X (pairingSection g T D) VW p
  rw [hN X V W VW (fun _ => rfl) p] at hd
  change (K.cov X (pairingSection g T D)).val p
    (TensorProduct.tmul ℝ (V.val p) (W.val p)) =
      scalarDerivative S (fun q => pairingFunctional g q
        (TensorProduct.tmul ℝ (V.val q) (W.val q))) p (X.val p) -
      pairingFunctional g p
        (TensorProduct.tmul ℝ ((C.cov X V).val p) (W.val p) +
          TensorProduct.tmul ℝ (V.val p) ((C.cov X W).val p)) at hd
  simp only [map_add, pairingFunctional_tmul, hC X V W p, sub_self] at hd
  exact hd

/-- Compatibility makes the functional on the tangent tensor square parallel. -/
private theorem pairingSection_parallel (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hC : IsMetricCompatible g C)
    (T : TensorBundle (tangentBundle S) (tangentBundle S)) :
    letI := T.space.topology
    ∀ (N : Connection T.space.bundle), TensorRule C C T N →
    ∀ (D : DualBundle T.space.bundle),
    letI := D.space.topology
    ∀ (K : Connection D.space.bundle), DualRule N D K →
      ∀ X : Field S, K.cov X (pairingSection g T D) = 0 := by
  letI := T.space.topology
  intro N hN D
  letI := D.space.topology
  intro K hK X
  apply Subtype.ext
  funext p
  change (K.cov X (pairingSection g T D)).val p = 0
  apply TensorProduct.ext'
  intro x y
  obtain ⟨V, hV⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p x
  obtain ⟨W, hW⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p y
  rw [← hV, ← hW]
  exact pairingSection_cov_tmul g C hC T N hN D K hK X V W p

theorem curve_pairing : CurvePairingType.{u} := by
  intro n M inst S g C hC c V W J t ht hJ DV DW hV hW
  let B := tangentBundle S
  let T := Classical.choice (SmoothManifolds.BundleOperations.exists_tensor B B)
  letI := T.space.topology
  let D := Classical.choice (SmoothManifolds.BundleOperations.exists_dual T.space.bundle)
  letI := D.space.topology
  let N := InducedConnections.tensorConnection B B T C C
  let K := InducedConnections.dualConnection T.space.bundle D N
  have hN := InducedConnections.tensorConnection_rule B B T C C
  have hK := InducedConnections.dualConnection_rule T.space.bundle D N
  have hparallel := pairingSection_parallel g C hC.2 T N hN D K hK
  have hvelocity := hV
  obtain ⟨v, hv, _⟩ := hvelocity
  obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective B (c t) v
  have hvX : HasVelocityWithinAt S c J t (X.val (c t)) := hX ▸ hv
  have hg := CurveCovariantDerivative.derivative_section_field K (pairingSection g T D) X ht hvX
  rw [hparallel X] at hg
  have hVW := InducedConnections.curve_tensor_product B B C C T N hN ht hJ hV hW
  have hd := InducedConnections.curve_dual_contraction T.space.bundle N D K hK ht hJ hg hVW
  simpa only [pairingSection, ConnectionForms.section_zero_apply, LinearMap.zero_apply,
    zero_add, map_add, pairingFunctional_tmul] using hd

/-- On a smooth piece the fields' covariant derivatives are supplied by the
curve calculus, including at endpoints with unique one-sided derivatives. -/
theorem curve_pairing_c1 (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) {c : ℝ → M} {V W : (s : ℝ) → TangentSpace S (c s)}
    {J : Set ℝ} {t : ℝ} (ht : t ∈ J) (hJ : UniqueDiffWithinAt ℝ J t)
    (hc : P202.CurveData.CoordinateC1On S c J) (hc' : ContinuousOn c J)
    (hV : C1FieldOn (B := tangentBundle S) c V J)
    (hW : C1FieldOn (B := tangentBundle S) c W J) :
    HasDerivWithinAt (fun s => g.form (c s) (V s) (W s))
      (g.form (c t) (covariantDerivativeWithin C c V J t) (W t) +
        g.form (c t) (V t) (covariantDerivativeWithin C c W J t)) J t :=
  curve_pairing g C hC ht hJ
    (CurveCovariantDerivative.covariantDerivativeWithin_spec C
      (CurveCovariantDerivative.exists_covariantDerivative C ht hc hc' hV))
    (CurveCovariantDerivative.covariantDerivativeWithin_spec C
      (CurveCovariantDerivative.exists_covariantDerivative C ht hc hc' hW))

theorem map_pairing : MapPairingType.{u} := by
  intro n m M N instM instN S R g C hC F hF P
  letI := P.space.topology
  intro CP hCP X V W q
  let B := tangentBundle S
  let T := Classical.choice (SmoothManifolds.BundleOperations.exists_tensor B B)
  letI := T.space.topology
  let D := Classical.choice (SmoothManifolds.BundleOperations.exists_dual T.space.bundle)
  letI := D.space.topology
  let Q := P202.PullbackData.bundle T.space.bundle R F hF
  letI := Q.space.topology
  let H := P202.PullbackData.bundle D.space.bundle R F hF
  letI := H.space.topology
  let TP := InducedConnections.pullbackTensorBundle B B F P P T Q
  let A := InducedConnections.tensorConnection B B T C C
  let K := InducedConnections.dualConnection T.space.bundle D A
  let AP := PullbackConnections.pullback T.space.bundle F hF Q A
  let KP := PullbackConnections.pullback D.space.bundle F hF H K
  let G := pairingSection g T D
  let GP := PullbackConnections.pullSection D.space.bundle F hF H G
  let VW := InducedConnections.tensorSection P.space.bundle P.space.bundle TP V W
  have hA := InducedConnections.tensorConnection_rule B B T C C
  have hK := InducedConnections.dualConnection_rule T.space.bundle D A
  have hparallel := pairingSection_parallel g C hC.2 T A hA D K hK
  have hAP := PullbackConnections.pullback_isPullback T.space.bundle F hF Q A
  have hKP := PullbackConnections.pullback_isPullback D.space.bundle F hF H K
  have htensor := (InducedConnections.tensor_pullback_compatibility B B C C T F hF P P Q
    CP CP A AP hCP hCP hA hAP).2
  have hdual := (InducedConnections.dual_pullback_compatibility T.space.bundle A D F hF Q H
    AP K KP hAP hK hKP).2
  have hzero : (KP.cov X GP).val q = 0 := by
    rw [hKP X G GP (fun _ => rfl) q]
    obtain ⟨Y, hY⟩ := ConnectionForms.section_evaluation_surjective B (F q)
      (SmoothManifolds.differential R S F hF q (X.val q))
    rw [← hY, ConnectionForms.pointDerivative_global D.space.bundle K G (F q) Y]
    exact congrArg (fun z : Section D.space.bundle => z.val (F q)) (hparallel Y)
  have hd := hdual X GP VW q
  rw [hzero, htensor X V W VW (fun _ => rfl) q] at hd
  change (0 : Module.Dual ℝ (TensorProduct ℝ (TangentSpace S (F q)) (TangentSpace S (F q))))
      (TensorProduct.tmul ℝ (V.val q) (W.val q)) =
    scalarDerivative R (fun z => pairingFunctional g (F z)
      (TensorProduct.tmul ℝ (V.val z) (W.val z))) q (X.val q) -
      pairingFunctional g (F q)
        (TensorProduct.tmul ℝ ((CP.cov X V).val q) (W.val q) +
          TensorProduct.tmul ℝ (V.val q) ((CP.cov X W).val q)) at hd
  simp only [LinearMap.zero_apply, map_add, pairingFunctional_tmul] at hd
  exact sub_eq_zero.mp hd.symm

theorem mixed_partials : MixedPartialsType.{u} := by
  intro n M N instM instN S R e he hfull g C hC F hF P
  letI := P.space.topology
  intro D hD
  let ds := fullChartConstantField e he hfull (Pi.single (0 : Fin 2) 1)
  let dt := fullChartConstantField e he hfull (Pi.single (1 : Fin 2) 1)
  let V := TorsionAndMetric.differentialAlong F hF P ds
  let W := TorsionAndMetric.differentialAlong F hF P dt
  refine ⟨V, W, fun _ => rfl, fun _ => rfl, ?_⟩
  exact TorsionAndMetric.two_parameter_torsion_free e he hfull C hC.1 F hF P D hD V W
    (fun _ => rfl) (fun _ => rfl)

theorem constant_pairing : ConstantPairingType.{u} := by
  intro n M inst S g C hC I q hq s hs t ht
  let f (r : ℝ) := g.form (q r).1 (q r).2 (q r).2
  have hd (r : ℝ) (hr : r ∈ I.carrier) : HasDerivAt f 0 r := by
    have h := curve_pairing g C hC (mem_univ r) uniqueDiffWithinAt_univ
      (hq r hr).2 (hq r hr).2
    simpa only [f, hasDerivWithinAt_univ, map_zero, LinearMap.zero_apply, add_zero] using h
  exact I.isOpen.is_const_of_deriv_eq_zero I.ordConnected.isPreconnected
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) hs ht

end Geo0702.Causal.PairingAlongMaps
