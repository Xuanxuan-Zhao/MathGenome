import MathGenome.Internal.RiemannianGeometry02.Geo0702.Curvature.FormAdjoint
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Curvature.OneFormWeitzenbock
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0201
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0202
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section

namespace Geo0702.OneFormWeitzenbock

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.CurvatureData
open P202.TorsionMetricData (bracket)
open P202.Geometry.ConnectionForms (pointDerivative_global scalarDerivative_global
  section_ext section_add_apply section_smul_apply)
open P202.Geometry.CurvatureAlgebra (fieldLift fieldLift_value)
open P202.Geometry.RicciScalarBianchi (exists_orthonormal_basis trace_basis
  orthonormal_repr sharp_pairing trace_derivative)
open P202.Geometry.CurvatureTensorCommutators (commutator_apply tangent_commutator)
open P202.TensorCommutatorData (commutator)
open Geo0702.RoughData (derivativeAt derivativeEvaluation sectionDerivative)
open Specs.Geo0702.Curvature.FormData
open Specs.Geo0702.Curvature.OneFormWeitzenbock (covectorValue)
open Geo0702.FormData (toCovector ofCovector toFunction ofFunction)
open private evalOn exterior_alternation_evaluation raisedOneForm raisedOneForm_pairing
  torsionFree_bracket ofFunction_toFunction from MathGenome.Internal.RiemannianGeometry02.Geo0702.Curvature.FormAdjoint

universe u

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

private theorem covector_eval (p : M) (ω : Fiber (S := S) p 1) (v : TangentSpace S p) :
    covectorValue p ω v = evaluationEquiv p 1 ω (fun _ => v) := rfl

private theorem dual_rule (L : Connection (tangentBundle S)) (X : Field S)
    (s : CovectorSection S) (Y : Field S) (p : M) :
    ((dualConnectionValue L).cov X s).val p (Y.val p) =
      scalarDerivative S (fun q => s.val q (Y.val q)) p (X.val p) -
        s.val p ((L.cov X Y).val p) :=
  P202.Geometry.InducedConnections.dualConnection_rule
    (tangentBundle S) (cotangentDual S) L X s Y p

private def hess (L : Connection (tangentBundle S)) (s : CovectorSection S)
    (X Y Z : Field S) (p : M) : ℝ :=
  let K := dualConnectionValue L
  (K.cov X (K.cov Y s)).val p (Z.val p) - (K.cov (L.cov X Y) s).val p (Z.val p)

private theorem exterior_zero_eval (α : FormValue S 0) (p : M) (v : TangentSpace S p) :
    covectorValue p ((exteriorDerivativeValue S 0 α).val p) v =
      scalarDerivative S (toFunction α).val p v := by
  have h := Geo0702.FormData.differential_eq_exteriorDerivative (toFunction α)
  rw [ofFunction_toFunction] at h
  change toCovector (exteriorDerivativeValue S 0 α) = differentialValue (toFunction α) at h
  change (toCovector (exteriorDerivativeValue S 0 α)).val p v = _
  rw [h]
  unfold differentialValue scalarDerivative scalarGerm
  rw [dite_eq_left (((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp
    (toFunction α).property) p)]
  rfl

private theorem covariant_one_eval (L : Connection (tangentBundle S)) (α : FormValue S 1)
    (X Y : Field S) (p : M) :
    covariantEvaluation L α X (fun _ => Y) p =
      ((dualConnectionValue L).cov X (toCovector α)).val p (Y.val p) := by
  rw [← Geo0702.FormData.covariantAt_rule, show covariantAtValue L α p (X.val p) =
    (ofCovector ((dualConnectionValue L).cov X (toCovector α))).val p from
    Geo0702.FormData.covariantAt_oneForm L α X p]
  simp only [ofCovector, LinearEquiv.apply_symm_apply]
  rfl

private theorem exterior_one_eval (L : Connection (tangentBundle S)) (hL : IsTorsionFree L)
    (α : FormValue S 1) (Y Z : Field S) (p : M) :
    evaluationEquiv p 2 ((exteriorDerivativeValue S 1 α).val p)
      (Fin.cons (Y.val p) (fun _ => Z.val p)) =
      ((dualConnectionValue L).cov Y (toCovector α)).val p (Z.val p) -
        ((dualConnectionValue L).cov Z (toCovector α)).val p (Y.val p) := by
  let U : Fin 2 → Field S := Fin.cons Y (fun _ => Z)
  have h := exterior_alternation_evaluation L hL 1 α U p
  have hU : (fun i => (U i).val p) = Fin.cons (Y.val p) (fun _ => Z.val p) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have h0 : (0 : Fin 2).removeNth U = fun _ => Z := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  have h1 : (1 : Fin 2).removeNth U = fun _ => Y := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [evalOn, hU, Fin.sum_univ_two, h0, h1] at h
  change _ = (-1 : ℝ)^0 * covariantEvaluation L α Y (fun _ => Z) p +
    (-1 : ℝ)^1 * covariantEvaluation L α Z (fun _ => Y) p at h
  simpa only [pow_zero, pow_one, one_mul, neg_one_mul, ← sub_eq_add_neg,
    covariant_one_eval] using h

private def evaluationFunction (s : CovectorSection S) (Y : Field S) : GlobalSmooth S :=
  ⟨fun p => s.val p (Y.val p),
    (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).2
      (fun p => (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
        (P202.Geometry.InducedConnections.pairing_smooth (tangentBundle S) (cotangentDual S) s Y p))⟩

private theorem scalarDerivative_sub (f h : GlobalSmooth S) (X : Field S) (p : M) :
    scalarDerivative S (fun q => f.val q - h.val q) p (X.val p) =
      scalarDerivative S f.val p (X.val p) - scalarDerivative S h.val p (X.val p) := by
  change scalarDerivative S (f - h).val p (X.val p) = _
  rw [scalarDerivative_global (f - h), scalarDerivative_global f, scalarDerivative_global h,
    map_sub]
  rfl

private theorem covariant_exterior_one (L : Connection (tangentBundle S))
    (hL : IsTorsionFree L) (α : FormValue S 1) (X Y Z : Field S) (p : M) :
    evaluationEquiv p 2 (covariantAtValue L (exteriorDerivativeValue S 1 α) p (X.val p))
      (Fin.cons (Y.val p) (fun _ => Z.val p)) =
        hess L (toCovector α) X Y Z p - hess L (toCovector α) X Z Y p := by
  let U (Y Z : Field S) : Fin 2 → Field S := Fin.cons Y (fun _ => Z)
  have hU (Y Z : Field S) (q : M) :
      (fun i => (U Y Z i).val q) = Fin.cons (Y.val q) (fun _ => Z.val q) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have h0 : Function.update (U Y Z) 0 (L.cov X (U Y Z 0)) = U (L.cov X Y) Z := by
    funext i
    fin_cases i <;> simp [U]
  have h1 : Function.update (U Y Z) 1 (L.cov X (U Y Z 1)) = U Y (L.cov X Z) := by
    funext i
    fin_cases i <;> simp [U, Fin.cons]
  rw [← hU, Geo0702.FormData.covariantAt_rule]
  unfold covariantEvaluation
  rw [Fin.sum_univ_two, h0, h1]
  simp only [hU, exterior_one_eval L hL]
  let s := toCovector α
  let K := dualConnectionValue L
  have hsub := scalarDerivative_sub (evaluationFunction (K.cov Y s) Z)
    (evaluationFunction (K.cov Z s) Y) X p
  dsimp only [evaluationFunction, K, s] at hsub
  rw [hsub]
  have hy := dual_rule L X (K.cov Y s) Z p
  have hz := dual_rule L X (K.cov Z s) Y p
  unfold hess
  linear_combination -hy + hz

private theorem codifferential_exterior_one (g : RiemannianMetric S)
    (L : Connection (tangentBundle S)) (hL : IsLeviCivita g L) (α : FormValue S 1)
    (p : M) (b : Module.Basis (Fin n) ℝ (TangentSpace S p))
    (hb : P202.RicciData.IsOrthonormalBasis g p b) (e : Fin n → Field S)
    (he : ∀ i, (e i).val p = b i) (Z : Field S) :
    covectorValue p ((codifferentialValue g L 1 (exteriorDerivativeValue S 1 α)).val p) (Z.val p) =
      -∑ i, (hess L (toCovector α) (e i) (e i) Z p -
        hess L (toCovector α) (e i) Z (e i) p) := by
  rw [congrFun (Geo0702.FormData.codifferential_apply g L hL 1 _) p,
    Geo0702.FormData.codifferential_orthonormal g L 1 _ p b hb, covector_eval]
  simp only [map_neg, map_sum, neg_apply, sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← he i, insertValue, LinearEquiv.apply_symm_apply, AlternatingMap.curryLeft_apply_apply]
  exact covariant_exterior_one L hL.1 α (e i) (e i) Z p

private theorem raised_derivative_pairing (g : RiemannianMetric S)
    (L : Connection (tangentBundle S)) (hL : IsLeviCivita g L)
    (α : FormValue S 1) (Y : Field S) (p : M) (v : TangentSpace S p) :
    pairing g p ((L.cov Y (raisedOneForm g α)).val p) v =
      ((dualConnectionValue L).cov Y (toCovector α)).val p v := by
  let Z := fieldLift p v
  rw [← fieldLift_value p v]
  rw [dual_rule]
  have h := hL.2 Y (raisedOneForm g α) Z p
  simp_rw [raisedOneForm_pairing] at h
  linarith

private theorem raised_hessian_pairing (g : RiemannianMetric S)
    (L : Connection (tangentBundle S)) (hL : IsLeviCivita g L)
    (α : FormValue S 1) (X Y Z : Field S) (p : M) :
    pairing g p ((derivativeEvaluation L L (sectionDerivative L (raisedOneForm g α)) X Y).val p)
      (Z.val p) = hess L (toCovector α) X Y Z p := by
  let V := raisedOneForm g α
  have hT (U : Field S) : (sectionDerivative L V).evaluate U = L.cov U V := by
    apply section_ext
    intro q
    exact pointDerivative_global (tangentBundle S) L V q U
  unfold derivativeEvaluation
  rw [hT, hT]
  change pairing g p ((L.cov X (L.cov Y V)).val p - (L.cov (L.cov X Y) V).val p) (Z.val p) = _
  rw [P202.Geometry.LeviCivita.tangent_sub_as_add]
  simp only [pairing, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  change pairing g p ((L.cov X (L.cov Y V)).val p) (Z.val p) + (-1 : ℝ) *
    pairing g p ((L.cov (L.cov X Y) (raisedOneForm g α)).val p) (Z.val p) = _
  rw [raised_derivative_pairing g L hL]
  have hm := hL.2 X (L.cov Y V) Z p
  have hd := dual_rule L X ((dualConnectionValue L).cov Y (toCovector α)) Z p
  change scalarDerivative S (fun q => pairing g q ((L.cov Y (raisedOneForm g α)).val q)
      (Z.val q)) p (X.val p) = _ at hm
  simp_rw [raised_derivative_pairing g L hL] at hm
  have hp : pairing g p ((L.cov Y V).val p) ((L.cov X Z).val p) =
      ((dualConnectionValue L).cov Y (toCovector α)).val p ((L.cov X Z).val p) :=
    raised_derivative_pairing g L hL α Y p _
  rw [hp] at hm
  dsimp only [hess]
  linear_combination -hm - hd

private theorem exterior_codifferential_one (g : RiemannianMetric S)
    (L : Connection (tangentBundle S)) (hL : IsLeviCivita g L) (α : FormValue S 1)
    (p : M) (b : Module.Basis (Fin n) ℝ (TangentSpace S p))
    (hb : P202.RicciData.IsOrthonormalBasis g p b) (e : Fin n → Field S)
    (he : ∀ i, (e i).val p = b i) (X : Field S) :
    covectorValue p ((exteriorDerivativeValue S 0 (codifferentialValue g L 0 α)).val p)
        (X.val p) = -∑ i, hess L (toCovector α) X (e i) (e i) p := by
  let V := raisedOneForm g α
  let T := sectionDerivative L V
  let A (q : M) := T.val q
  let D (q : M) := derivativeAt L L T q (X.val q)
  let f : GlobalSmooth S := ⟨fun q => LinearMap.trace ℝ (TangentSpace S q) (A q),
    P202.Geometry.RicciScalarBianchi.trace_smooth A T.smooth⟩
  have hD (Y : Field S) (q : M) : D q (Y.val q) =
      (L.cov X (T.evaluate Y)).val q - A q ((L.cov X Y).val q) :=
    Geo0702.bundleFormDerivativeAt_rule L L T q X Y
  have hδ : toFunction (codifferentialValue g L 0 α) = -f := by
    apply Subtype.ext
    funext q
    exact Geo0702.FormAdjoint.codifferentialOne_eq_neg_divergence g L hL α q
  rw [exterior_zero_eval, hδ, scalarDerivative_global]
  have hd := trace_derivative L X A T.smooth D hD p
  change scalarDerivative S f.val p (X.val p) = _ at hd
  rw [scalarDerivative_global] at hd
  simp only [map_neg, Subalgebra.coe_neg, Pi.neg_apply, hd]
  rw [trace_basis b]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hsym : pairing g p (b i) (D p (b i)) = pairing g p (D p (b i)) (b i) :=
    g.symmetric p _ _
  rw [orthonormal_repr g p b hb, hsym, ← he i]
  change pairing g p (derivativeAt L L T p (X.val p) ((e i).val p)) ((e i).val p) = _
  rw [Geo0702.bundleFormDerivativeAt_rule, raised_hessian_pairing g L hL]

private theorem hess_commutator (L : Connection (tangentBundle S)) (hL : IsTorsionFree L)
    (R : CurvatureTensor S) (hR : RepresentsCurvature L R) (s : CovectorSection S)
    (X Y Z : Field S) (p : M) :
    hess L s X Y Z p - hess L s Y X Z p =
      -s.val p (R.val p (X.val p) (Y.val p) (Z.val p)) := by
  have h := Geo0701.C0201.dual_commutator_evaluation (tangentBundle S) L (cotangentDual S)
    (dualConnectionValue L)
    (P202.Geometry.InducedConnections.dualConnection_rule (tangentBundle S) (cotangentDual S) L)
    X Y s Z p
  rw [tangent_commutator, ← hR, commutator_apply, torsionFree_bracket L hL] at h
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    section_add_apply, section_smul_apply, LinearMap.sub_apply,
    smul_eq_mul, neg_one_mul] at h
  unfold hess
  linear_combination h

private theorem ricci_contraction (g : RiemannianMetric S)
    (L : Connection (tangentBundle S)) (hL : IsLeviCivita g L)
    (R : CurvatureTensor S) (hR : RepresentsCurvature L R)
    (p : M) (b : Module.Basis (Fin n) ℝ (TangentSpace S p))
    (hb : P202.RicciData.IsOrthonormalBasis g p b)
    (s : Module.Dual ℝ (TangentSpace S p)) (z : TangentSpace S p) :
    (∑ i, -s (R.val p (b i) z (b i))) = ricciActionValue g R p s z := by
  let w := (P202.ScalarData.musical g p).symm s
  change _ = P202.RicciData.ricci R p w z
  rw [Geo0701.C0202.ricciSymmetric g L hL R hR,
    (Geo0701.C0202.orthonormalContractions g R p b hb).1]
  apply Finset.sum_congr rfl
  intro i _
  have h := (P202.Geometry.CurvatureAlgebra.symmetries g L hL R hR p (b i) z (b i) w).2.1
  change pairing g p (R.val p (b i) z (b i)) w = -curvatureForm g R p (b i) z w (b i) at h
  have hw : pairing g p w (R.val p (b i) z (b i)) = s (R.val p (b i) z (b i)) :=
    sharp_pairing g p s _
  have hsym : pairing g p w (R.val p (b i) z (b i)) =
      pairing g p (R.val p (b i) z (b i)) w := g.symmetric p _ _
  rw [← hw, hsym, h, neg_neg]

/-- The Hodge Laplacian equals the dual connection Laplacian plus the Ricci action. -/
theorem formula : Specs.Geo0702.Curvature.OneFormWeitzenbock.OneFormWeitzenbock.{u} := by
  intro n a M _ S g L hL R hR α p
  refine ⟨toCovector α, rfl, ?_⟩
  apply LinearMap.ext
  intro z
  let Z := fieldLift p z
  rw [← fieldLift_value p z]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g p
  let e := fun i => fieldLift p (b i)
  have he (i : Fin n) : (e i).val p = b i := fieldLift_value p _
  change covectorValue p
    ((exteriorDerivativeValue S 0 (codifferentialValue g L 0 α)).val p +
      (codifferentialValue g L 1 (exteriorDerivativeValue S 1 α)).val p) (Z.val p) = _
  have hadd (ω η : Fiber (S := S) p 1) :
      covectorValue p (ω + η) = covectorValue p ω + covectorValue p η := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.add_apply, covector_eval, map_add, add_apply]
  rw [hadd, LinearMap.add_apply, LinearMap.add_apply,
    exterior_codifferential_one g L hL α p b hb e he,
    codifferential_exterior_one g L hL α p b hb e he,
    Geo0702.FormAdjoint.roughOneFormTrace g L (toCovector α) p b e hb he,
    ← ricci_contraction g L hL R hR p b hb]
  simp only [LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.sub_apply]
  rw [← sub_eq_add_neg]
  change -(∑ i, hess L (toCovector α) Z (e i) (e i) p) -
      (∑ i, (hess L (toCovector α) (e i) (e i) Z p -
        hess L (toCovector α) (e i) Z (e i) p)) =
    -(∑ i, hess L (toCovector α) (e i) (e i) Z p) +
      ∑ i, -((toCovector α).val p) (R.val p (b i) (Z.val p) (b i))
  have hc (i : Fin n) := hess_commutator L hL.1 R hR (toCovector α) (e i) Z (e i) p
  simp only [he] at hc
  simp_rw [← hc, Finset.sum_sub_distrib]
  ring

end Geo0702.OneFormWeitzenbock
