import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Curvature.FormAdjoint
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Curvature.FormData
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.RoughLaplacian
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.DivergenceGreen

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Geo0702.FormAdjoint

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData
open P202.Geometry.CurvatureAlgebra (fieldLift fieldLift_value)
open P202.Geometry.RicciScalarBianchi (exists_orthonormal_basis metricTrace_orthonormal trace_basis)
open Specs.Geo0702.Curvature.FormData
open Specs.Geo0702.Curvature.FormAdjoint
open scoped BigOperators

universe u

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

theorem roughOneFormTrace : RoughOneFormTrace.{u} := by
  intro n a M _ S g L α p b e hb he
  exact Geo0702.roughLaplacian_frame g L (dualConnectionValue L) α p b e hb he

theorem codifferentialDifferential : CodifferentialDifferential.{u} := by
  classical
  intro n a M _ S g L hL f p
  let α := exteriorDerivativeValue S 0 (Geo0702.FormData.ofFunction f)
  change evaluationEquiv p 0 ((codifferentialValue g L 0 α).val p) Fin.elim0 =
    -scalarLaplacianValue g L f p
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g p
  have hδ := congrFun (Geo0702.FormData.codifferential_apply g L hL 0 α) p
  rw [hδ, Geo0702.FormData.codifferential_orthonormal g L 0 α p b hb]
  simp only [map_neg, map_sum, neg_apply, sum_apply, neg_inj]
  change (∑ i, evaluationEquiv p 0 (insertValue p 0 (b i)
    (covariantAtValue L α p (b i))) Fin.elim0) = P202.ScalarData.laplacian g L f p
  rw [P202.Geometry.ScalarCalculus.laplacian_metric_trace]
  change _ = P202.RicciData.metricTrace g p (P202.ScalarData.hessian g L f p)
  rw [metricTrace_orthonormal g p b hb]
  apply Finset.sum_congr rfl
  intro i _
  let X := fieldLift p (b i)
  have hX : X.val p = b i := fieldLift_value p (b i)
  rw [← hX, insertValue, LinearEquiv.apply_symm_apply, AlternatingMap.curryLeft_apply_apply]
  change evaluationEquiv p 1 (Geo0702.FormData.covariantAt L α p (X.val p)) _ = _
  rw [Geo0702.FormData.covariantAt_oneForm L α X p]
  have hα : Geo0702.FormData.toCovector α = differentialValue f :=
    Geo0702.FormData.differential_eq_exteriorDerivative f
  rw [hα, Geo0702.FormData.hessian_covariant g L hL f X X p]
  change evaluationEquiv p 1 ((Geo0702.FormData.ofCovector
    ((dualConnectionValue L).cov X (differentialValue f))).val p) _ = _
  simp only [Geo0702.FormData.ofCovector, LinearEquiv.apply_symm_apply]
  rfl

private def regrade {V : Type u} [AddCommGroup V] [Module ℝ V]
    {j l : ℕ} (h : j = l) : (⋀[ℝ]^j V) →ₗ[ℝ] (⋀[ℝ]^l V) := by
  subst l
  exact LinearMap.id

private theorem regrade_apply {V : Type u} [AddCommGroup V] [Module ℝ V]
    {j l : ℕ} (h : j = l) (ω : ⋀[ℝ]^j V) :
    regrade h ω = Eq.ndrec (motive := fun d => ⋀[ℝ]^d V) ω h := by
  subst l
  rfl

private theorem wedgeCovector_decomposable (p : M) (k : ℕ)
    (η : Module.Dual ℝ (TangentSpace S p)) (ω : Fin k → Module.Dual ℝ (TangentSpace S p)) :
    wedgeCovector p k η (exteriorPower.ιMulti ℝ k ω) =
      exteriorPower.ιMulti ℝ (k+1) (Matrix.vecCons η ω) := by
  apply Subtype.ext
  unfold wedgeCovector
  rw [SmoothManifolds.CartanResults.exterior_regrade_coe]
  exact SmoothManifolds.CartanResults.wedge_one_cons k η ω

/-- Pairing a decomposable covector with a form evaluates that form on the raised factors. -/
theorem formPairing_decomposable (g : RiemannianMetric S) (p : M) (k : ℕ)
    (η : Fin k → Module.Dual ℝ (TangentSpace S p)) (β : Fiber (S := S) p k) :
    formPairingValue g p k (exteriorPower.ιMulti ℝ k η) β =
      evaluationEquiv p k β (fun i => (P202.ScalarData.musical g p).symm (η i)) := by
  let sharp := (P202.ScalarData.musical g p).symm
  let A : Fiber (S := S) p k →ₗ[ℝ] ℝ :=
    { toFun := fun β => evaluationEquiv p k β (fun i => sharp (η i))
      map_add' := by intro α β; simp
      map_smul' := by intro r β; simp }
  change formPairingValue g p k (exteriorPower.ιMulti ℝ k η) β = A β
  congr 1
  apply LinearMap.ext_on (exteriorPower.ιMulti_span ℝ k _)
  rintro _ ⟨θ, rfl⟩
  let metric : LinearMap.BilinForm ℝ (Module.Dual ℝ (TangentSpace S p)) :=
    (pairing g p).compl₁₂ sharp.toLinearMap sharp.toLinearMap
  change metric.exteriorPower k (exteriorPower.ιMulti ℝ k η)
    (exteriorPower.ιMulti ℝ k θ) = _
  unfold LinearMap.BilinForm.exteriorPower
  rw [LinearMap.comp_apply, exteriorPower.map_apply_ιMulti, exteriorPower.pairingDual_ιMulti_ιMulti]
  change (Matrix.of fun i j => pairing g p (sharp (η j)) (sharp (θ i))).det =
    SmoothManifolds.ExteriorData.evaluate (TangentSpace S p) k
      (exteriorPower.ιMulti ℝ k θ) (fun i => sharp (η i))
  rw [SmoothManifolds.ExteriorAlgebraResults.determinant_normalization _ _ _ _]
  congr 1
  ext i j
  change pairing g p (sharp (η j)) (sharp (θ i)) = θ i (sharp (η j))
  rw [show pairing g p (sharp (η j)) (sharp (θ i)) =
    pairing g p (sharp (θ i)) (sharp (η j)) from g.symmetric p _ _,
    ← P202.Geometry.ScalarCalculus.musical_apply,
    LinearEquiv.apply_symm_apply]

theorem wedgeInsertionAdjoint : WedgeInsertionAdjoint.{u} := by
  intro n a M _ S g p k v α β
  let η := P202.ScalarData.musical g p v
  let W := (regrade (Nat.add_comm 1 k)).comp
    (exteriorPower.wedge ℝ _ 1 k ((exteriorPower.oneEquiv ℝ _).symm η))
  have hW (ω : Fiber (S := S) p k) : W ω = wedgeCovector p k η ω :=
    regrade_apply _ _
  let A := ((formPairingValue g p (k+1)).flip β).comp W
  let B := (formPairingValue g p k).flip (insertValue p k v β)
  change formPairingValue g p (k+1) (wedgeCovector p k η α) β = B α
  rw [← hW]
  change A α = B α
  congr 1
  apply LinearMap.ext_on (exteriorPower.ιMulti_span ℝ k _)
  rintro _ ⟨θ, rfl⟩
  change formPairingValue g p (k+1) (W (exteriorPower.ιMulti ℝ k θ)) β =
    formPairingValue g p k (exteriorPower.ιMulti ℝ k θ) (insertValue p k v β)
  rw [hW, wedgeCovector_decomposable, formPairing_decomposable, formPairing_decomposable,
    insertValue, LinearEquiv.apply_symm_apply, AlternatingMap.curryLeft_apply_apply]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change (P202.ScalarData.musical g p).symm (P202.ScalarData.musical g p v) = v
    exact LinearEquiv.symm_apply_apply _ _
  · rfl

private def wedgeCovectorLinear (p : M) (k : ℕ) (η : Module.Dual ℝ (TangentSpace S p)) :
    Fiber (S := S) p k →ₗ[ℝ] Fiber (S := S) p (k+1) :=
  (regrade (Nat.add_comm 1 k)).comp
    (exteriorPower.wedge ℝ _ 1 k ((exteriorPower.oneEquiv ℝ _).symm η))

private theorem wedgeCovectorLinear_apply (p : M) (k : ℕ)
    (η : Module.Dual ℝ (TangentSpace S p)) (ω : Fiber (S := S) p k) :
    wedgeCovectorLinear p k η ω = wedgeCovector p k η ω :=
  regrade_apply _ _

theorem wedgeCovector_evaluation (p : M) (k : ℕ) (η : Module.Dual ℝ (TangentSpace S p))
    (ω : Fiber (S := S) p k) (v : Fin (k+1) → TangentSpace S p) :
    evaluationEquiv p (k+1) (wedgeCovector p k η ω) v =
      ∑ i, (-1 : ℝ) ^ i.val * η (v i) * evaluationEquiv p k ω (i.removeNth v) := by
  let ev {l : ℕ} (w : Fin l → TangentSpace S p) : Fiber (S := S) p l →ₗ[ℝ] ℝ :=
    { toFun := fun τ => evaluationEquiv p l τ w
      map_add' := by intro τ σ; simp
      map_smul' := by intro r τ; simp }
  let A := (ev v).comp (wedgeCovectorLinear p k η)
  let B := ∑ i : Fin (k+1), ((-1 : ℝ) ^ i.val * η (v i)) • ev (i.removeNth v)
  have h : A = B := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℝ k _)
    rintro _ ⟨θ, rfl⟩
    simp only [A, B, LinearMap.comp_apply, wedgeCovectorLinear_apply, wedgeCovector_decomposable,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    change SmoothManifolds.ExteriorData.evaluate (TangentSpace S p) (k+1)
      (exteriorPower.ιMulti ℝ (k+1) (Matrix.vecCons η θ)) v =
      ∑ i, (-1 : ℝ) ^ i.val * η (v i) * (SmoothManifolds.ExteriorData.evaluate
        (TangentSpace S p) k (exteriorPower.ιMulti ℝ k θ)) (i.removeNth v)
    simp_rw [SmoothManifolds.ExteriorAlgebraResults.determinant_normalization _ _ _ _]
    rw [Matrix.det_succ_row_zero]
    rfl
  have hω := LinearMap.congr_fun h ω
  simpa only [A, B, LinearMap.comp_apply, wedgeCovectorLinear_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, ev, LinearMap.coe_mk, AddHom.coe_mk] using hω

/-- Evaluation of the wedge sum in a tangent basis is the signed alternation. -/
theorem wedge_sum_evaluation (L : Connection (tangentBundle S)) (k : ℕ) (α : FormValue S k)
    (p : M) (b : Module.Basis (Fin n) ℝ (TangentSpace S p)) (v : Fin (k+1) → TangentSpace S p) :
    evaluationEquiv p (k+1)
      (∑ j, wedgeCovector p k (b.dualBasis j) (covariantAtValue L α p (b j))) v =
      ∑ i, (-1 : ℝ) ^ i.val * evaluationEquiv p k (covariantAtValue L α p (v i))
        (i.removeNth v) := by
  simp only [map_sum, sum_apply, wedgeCovector_evaluation]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  conv_rhs => rw [← b.sum_repr (v i)]
  rw [← Geo0702.FormData.covariantAtLinear_apply L α p]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    Module.Basis.dualBasis_apply, Geo0702.FormData.covariantAtLinear_apply]

open private evaluation_smooth realization_independence scalarAction_eq_scalarDerivative
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Curvature.FormData

open SmoothManifolds.BundleOperationsData (CotangentBundle)
open SmoothManifolds.ExteriorData (FormBundle IsForm)
open SmoothManifolds.CartanData (contraction lieDerivative)
open P202.TorsionMetricData (bracket originalBracket)

private abbrev cartanCotangent (S : SmoothManifold n a M) := P202.VolumeData.cotangentBundle S

private def cartanBundle (S : SmoothManifold n a M) (k : ℕ) : FormBundle (cartanCotangent S) k :=
  Classical.choice (SmoothManifolds.ExteriorAlgebraResults.exists_formBundle (cartanCotangent S) k)

private theorem cartanForm {k : ℕ} (α : FormValue S k) :
    IsForm (cartanBundle S k) α.val :=
  realization_independence (cartanBundle S k) _ _
    (((Specs.Geo0702.Euler.ExteriorCalculus.canonicalCalculusValue S).val.mem_forms k _).1 α.property)

private theorem cartanDerivative {k : ℕ} (α : FormValue S k) :
    SmoothManifolds.CartanData.exteriorDerivative (cartanCotangent S) k α.val =
      (exteriorDerivativeValue S k α).val := by
  let C := cartanCotangent S
  let D := Specs.Geo0702.Euler.ExteriorCalculus.cotangentValue S
  let B := Specs.Geo0702.Euler.ExteriorCalculus.formBundleValue S k
  have hα := ((Specs.Geo0702.Euler.ExteriorCalculus.canonicalCalculusValue S).val.mem_forms k _).1
    α.property
  have hid : SmoothManifolds.MapData.IsSmoothMap S S id :=
    SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) S.smoothStructure.val S.smoothStructure.property.1
  have h := (Geo06.ExteriorDerivative.smooth_naturality C D id hid k α.val (cartanBundle S k) B hα).2
  have hp (l : ℕ) (ω : SmoothManifolds.ExteriorData.Field S l) :
      Specs.Geo06.FormPullback.smoothPullbackValue S S id hid ω = ω := by
    unfold Specs.Geo06.FormPullback.smoothPullbackValue
    exact SmoothManifolds.FormPullbackResults.pullback_id S _
      (Geo06.TangentDifferential.differential_spec S S id hid) l ω
  rw [hp, hp] at h
  refine Eq.trans ?_ h.symm
  exact SmoothManifolds.CartanResults.exteriorDerivative_eq C k α.val _
    (Geo06.ExteriorDerivative.chart_formula C k α.val
      (SmoothManifolds.ExteriorDerivativeResults.smooth_regular C k (cartanBundle S k)
        α.val 1 (cartanForm α)))

private def contractForm {k : ℕ} (X : Field S) (α : FormValue S (k+1)) : FormValue S k :=
  ⟨contraction (cartanCotangent S) X.val (k+1) α.val,
    ((Specs.Geo0702.Euler.ExteriorCalculus.canonicalCalculusValue S).val.mem_forms k _).2
      (realization_independence _ (cartanBundle S k) _
        ((SmoothManifolds.CartanResults.operators_smooth (cartanCotangent S) (cartanBundle S)
          (originalField S X) (k+1) α.val (cartanForm α)).2.2.1))⟩

private theorem contract_evaluation (k : ℕ) (X : Field S)
    (ω : SmoothManifolds.ExteriorData.Field S (k+1)) (p : M)
    (v : Fin k → TangentSpace S p) :
    evaluationEquiv p k (contraction (cartanCotangent S) X.val (k+1) ω p) v =
      evaluationEquiv p (k+1) (ω p) (Fin.cons (X.val p) v) :=
  SmoothManifolds.CartanResults.contraction_apply (cartanCotangent S) X.val k ω p v

private theorem cartan_evaluation (k : ℕ) (α : FormValue S k) (X : Field S)
    (Y : Fin k → Field S) (p : M) :
    evaluationEquiv p k (lieDerivative (cartanCotangent S) X.val k α.val p)
        (fun i => (Y i).val p) =
      scalarDerivative S (fun q => evaluationEquiv q k (α.val q) (fun i => (Y i).val q)) p (X.val p) -
        ∑ j, evaluationEquiv p k (α.val p)
          (fun i => (Function.update Y j (bracket X (Y j)) i).val p) := by
  let C := cartanCotangent S
  have hb : SmoothManifolds.LieBracketData.BracketOperation (originalBracket (S := S)) :=
    (Classical.choose_spec (SmoothManifolds.LieBrackets.bracket_exists S
      (P202.MetricData.tangentStructure S))).1
  have h := (SmoothManifolds.CartanResults.lie_evaluation C (cartanBundle S) originalBracket hb
    (originalField S X) k α.val (fun i => originalField S (Y i)) (cartanForm α)).2 p
  let f : GlobalSmooth S := ⟨_, evaluation_smooth (cartanForm α) Y⟩
  rw [show SmoothManifolds.CartanData.scalarAction (originalField S X).val
    (SmoothManifolds.CartanData.fieldEvaluation k α.val (fun i => (originalField S (Y i)).val)) p =
    scalarDerivative S f.val p (X.val p) from scalarAction_eq_scalarDerivative f p X] at h
  change evaluationEquiv p k (lieDerivative (cartanCotangent S) X.val k α.val p)
    (fun i => (Y i).val p) = _ at h
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (evaluationEquiv p k (α.val p))
  funext i
  by_cases hi : i = j
  · subst i
    simp only [Function.update_self]
    rfl
  · simp only [Function.update_of_ne hi]
    rfl

private def evalOn {k : ℕ} (ω : SmoothManifolds.ExteriorData.Field S k)
    (Y : Fin k → Field S) (p : M) : ℝ :=
  evaluationEquiv p k (ω p) (fun i => (Y i).val p)

private theorem evalOn_update_sub {k : ℕ} (ω : SmoothManifolds.ExteriorData.Field S k)
    (Y : Fin k → Field S) (p : M) (i : Fin k) (U V : Field S) :
    evalOn ω (Function.update Y i (U + (-1 : ℝ) • V)) p =
      evalOn ω (Function.update Y i U) p - evalOn ω (Function.update Y i V) p := by
  let z := fun j => (Y j).val p
  have he (W : Field S) :
      (fun j => (Function.update Y i W j).val p) = Function.update z i (W.val p) := by
    funext j
    exact Function.apply_update (fun _ (W : Field S) => W.val p) Y i W j
  unfold evalOn
  simp only [he, P202.Geometry.ConnectionForms.section_add_apply,
    P202.Geometry.ConnectionForms.section_smul_apply, neg_one_smul, ← sub_eq_add_neg]
  exact AlternatingMap.map_update_sub (evaluationEquiv p k (ω p)) z i (U.val p) (V.val p)

private theorem torsionFree_bracket (L : Connection (tangentBundle S))
    (hL : IsTorsionFree L) (X Y : Field S) :
    bracket X Y = L.cov X Y + (-1 : ℝ) • L.cov Y X := by
  apply P202.Geometry.ConnectionForms.section_ext
  intro p
  have h := congrArg (fun Z : Field S => Z.val p) (hL X Y)
  change (L.cov X Y + (-1 : ℝ) • L.cov Y X + (-1 : ℝ) • bracket X Y).val p = 0 at h
  simp only [P202.Geometry.ConnectionForms.section_add_apply,
    P202.Geometry.ConnectionForms.section_smul_apply, neg_one_smul, ← sub_eq_add_neg] at h ⊢
  exact (sub_eq_zero.mp h).symm

private theorem lie_covariant {k : ℕ} (L : Connection (tangentBundle S)) (hL : IsTorsionFree L)
    (α : FormValue S k) (X : Field S) (Y : Fin k → Field S) (p : M) :
    evalOn (lieDerivative (cartanCotangent S) X.val k α.val) Y p =
      covariantEvaluation L α X Y p +
        ∑ j, evalOn α.val (Function.update Y j (L.cov (Y j) X)) p := by
  rw [evalOn, cartan_evaluation]
  simp_rw [torsionFree_bracket L hL X]
  change _ - (∑ j, evalOn α.val (Function.update Y j (L.cov X (Y j) + (-1 : ℝ) • L.cov (Y j) X)) p) = _
  simp_rw [evalOn_update_sub]
  rw [Finset.sum_sub_distrib]
  exact (show ∀ a b c : ℝ, a - (b - c) = a - b + c from fun a b c => by ring) _ _ _

private theorem evalOn_contract {k : ℕ} (α : FormValue S (k+1)) (X : Field S)
    (Y : Fin k → Field S) (p : M) :
    evalOn (contractForm X α).val Y p = evalOn α.val (Fin.cons X Y) p := by
  unfold evalOn
  rw [show (contractForm X α).val p = contraction (cartanCotangent S) X.val (k+1) α.val p from rfl,
    contract_evaluation]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem covariantEvaluation_eq {k : ℕ} (L : Connection (tangentBundle S))
    (α : FormValue S k) (X : Field S) (Y : Fin k → Field S) (p : M) :
    covariantEvaluation L α X Y p =
      scalarDerivative S (evalOn α.val Y) p (X.val p) -
        ∑ j, evalOn α.val (Function.update Y j (L.cov X (Y j))) p := rfl

private theorem covariantEvaluation_contract {k : ℕ} (L : Connection (tangentBundle S))
    (α : FormValue S (k+1)) (X Z : Field S) (Y : Fin k → Field S) (p : M) :
    covariantEvaluation L (contractForm X α) Z Y p =
      covariantEvaluation L α Z (Fin.cons X Y) p + evalOn α.val (Fin.cons (L.cov Z X) Y) p := by
  rw [covariantEvaluation_eq L (contractForm X α) Z Y p,
    covariantEvaluation_eq L α Z (Fin.cons X Y) p]
  rw [show evalOn (contractForm X α).val Y = evalOn α.val (Fin.cons X Y) from
    funext (evalOn_contract α X Y)]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update,
    evalOn_contract]
  abel

private theorem evalOn_update_sign {k : ℕ} (ω : SmoothManifolds.ExteriorData.Field S (k+1))
    (Y : Fin (k+1) → Field S) (W : Field S) (i : Fin (k+1)) (p : M) :
    evalOn ω (Function.update Y i W) p = (-1 : ℝ) ^ i.val *
      evalOn ω (Fin.cons W (i.removeNth Y)) p := by
  let z := fun j => (Y j).val p
  have hu : (fun j => (Function.update Y i W j).val p) = Function.update z i (W.val p) := by
    funext j
    exact Function.apply_update (fun _ (W : Field S) => W.val p) Y i W j
  unfold evalOn
  rw [hu, ← Fin.insertNth_removeNth]
  have hcons : (fun j : Fin (k+1) => (Fin.cons (α := fun _ => Field S) W (i.removeNth Y) j).val p) =
      Matrix.vecCons (W.val p) (i.removeNth z) := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · rfl
    · rfl
  rw [hcons]
  simpa only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one,
    smul_eq_mul] using AlternatingMap.map_insertNth (evaluationEquiv p (k+1) (ω p)) i (W.val p) (i.removeNth z)

private theorem exterior_alternation_evaluation (L : Connection (tangentBundle S)) (hL : IsTorsionFree L)
    (k : ℕ) (α : FormValue S k) (Y : Fin (k+1) → Field S) (p : M) :
    evalOn (exteriorDerivativeValue S k α).val Y p =
      ∑ i, (-1 : ℝ) ^ i.val * covariantEvaluation L α (Y i) (i.removeNth Y) p := by
  induction k with
  | zero =>
    let X := Y 0
    have hY : Fin.cons X ((0 : Fin 1).removeNth Y) = Y := Fin.cons_self_tail Y
    have h := lie_covariant L hL α X ((0 : Fin 1).removeNth Y) p
    change evalOn (contraction (cartanCotangent S) X.val 1
      (SmoothManifolds.CartanData.exteriorDerivative (cartanCotangent S) 0 α.val)) _ p = _ at h
    rw [cartanDerivative] at h
    change evalOn (contractForm X (exteriorDerivativeValue S 0 α)).val _ p = _ at h
    rw [evalOn_contract, hY] at h
    simpa [X, Fin.sum_univ_one] using h
  | succ k ih =>
    let X := Y 0
    let Z := Fin.tail Y
    have hY : Fin.cons X Z = Y := Fin.cons_self_tail Y
    have h := lie_covariant L hL α X Z p
    change evalOn (SmoothManifolds.CartanData.exteriorDerivative (cartanCotangent S) k
        (contractForm X α).val +
        (show SmoothManifolds.ExteriorData.Field S (k+1) from
          contraction (cartanCotangent S) X.val (k+2)
            (SmoothManifolds.CartanData.exteriorDerivative (cartanCotangent S) (k+1) α.val))) Z p =
      _ at h
    rw [cartanDerivative (contractForm X α), cartanDerivative α] at h
    have hsum :
        evalOn (exteriorDerivativeValue S k (contractForm X α)).val Z p +
          evalOn (exteriorDerivativeValue S (k+1) α).val Y p =
          covariantEvaluation L α X Z p +
            ∑ j, evalOn α.val (Function.update Z j (L.cov (Z j) X)) p := by
      rw [← hY]
      rw [← evalOn_contract]
      change evalOn ((exteriorDerivativeValue S k (contractForm X α)).val +
        (contractForm X (exteriorDerivativeValue S (k+1) α)).val) Z p = _ at h
      simpa only [evalOn, Pi.add_apply, map_add, add_apply] using h
    rw [ih (contractForm X α) Z] at hsum
    rw [Fin.sum_univ_succ]
    simp_rw [covariantEvaluation_contract, evalOn_update_sign] at hsum
    have htail (i : Fin (k+1)) : i.succ.removeNth Y = Fin.cons X (i.removeNth Z) := by
      conv_lhs => rw [← hY]
      exact Fin.cons_comp_succ_succAbove X Z i
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.removeNth_zero, htail, Fin.val_succ, pow_succ]
    change _ = covariantEvaluation L α X Z p +
      ∑ i : Fin (k+1), ((-1 : ℝ) ^ i.val * -1) *
        covariantEvaluation L α (Z i) (Fin.cons X (i.removeNth Z)) p
    simp only [mul_add, Finset.sum_add_distrib] at hsum
    simp only [mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib]
    linarith

theorem exteriorAlternation : ExteriorAlternation.{u} := by
  intro n a M _ S g L hL k α p b
  apply (evaluationEquiv p (k+1)).injective
  ext v
  rw [wedge_sum_evaluation]
  let Y := fun i => fieldLift p (v i)
  have hY : (fun i => (Y i).val p) = v := funext fun i => fieldLift_value p (v i)
  rw [← hY]
  rw [show evaluationEquiv p (k+1) ((exteriorDerivativeValue S k α).val p)
    (fun i => (Y i).val p) = evalOn (exteriorDerivativeValue S k α).val Y p from rfl]
  rw [exterior_alternation_evaluation L hL.1]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Geo0702.FormData.covariantAt_rule L k α (Y i) (i.removeNth Y) p]
  rfl

/-- The pointwise form pairing with d is the pairing with the contracted test form. -/
theorem exteriorPairing_frame (g : RiemannianMetric S) (L : Connection (tangentBundle S))
    (hL : IsLeviCivita g L) (k : ℕ) (α : FormValue S k) (β : FormValue S (k+1))
    (p : M) (b : Module.Basis (Fin n) ℝ (TangentSpace S p))
    (hb : P202.RicciData.IsOrthonormalBasis g p b) :
    formPairingValue g p (k+1) ((exteriorDerivativeValue S k α).val p) (β.val p) =
      ∑ i, formPairingValue g p k (covariantAtValue L α p (b i)) (insertValue p k (b i) (β.val p)) := by
  classical
  rw [exteriorAlternation g L hL k α p b, map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hmusical : P202.ScalarData.musical g p (b i) = b.dualBasis i := by
    apply b.ext
    intro j
    rw [P202.Geometry.ScalarCalculus.musical_apply, hb i j]
    simp [Finsupp.single_apply, eq_comm]
  rw [← hmusical]
  exact wedgeInsertionAdjoint g p k (b i) _ _

private theorem zeroForm_pairing (g : RiemannianMetric S) (p : M) (α β : Fiber (S := S) p 0) :
    formPairingValue g p 0 α β =
      evaluationEquiv p 0 α Fin.elim0 * evaluationEquiv p 0 β Fin.elim0 := by
  let A := (formPairingValue g p 0).flip β
  let ev : Fiber (S := S) p 0 →ₗ[ℝ] ℝ :=
    { toFun := fun γ => evaluationEquiv p 0 γ Fin.elim0
      map_add' := by intro γ τ; simp
      map_smul' := by intro r τ; simp }
  let B := ev (β) • ev
  have h : A = B := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℝ 0 _)
    rintro _ ⟨θ, rfl⟩
    change formPairingValue g p 0 (exteriorPower.ιMulti ℝ 0 θ) β =
      evaluationEquiv p 0 β Fin.elim0 * evaluationEquiv p 0 (exteriorPower.ιMulti ℝ 0 θ) Fin.elim0
    rw [formPairing_decomposable]
    change SmoothManifolds.ExteriorData.evaluate (TangentSpace S p) 0 β _ =
      _ * SmoothManifolds.ExteriorData.evaluate (TangentSpace S p) 0
        (exteriorPower.ιMulti ℝ 0 θ) Fin.elim0
    rw [SmoothManifolds.ExteriorAlgebraResults.determinant_normalization _ _ _ _, Matrix.det_fin_zero,
      mul_one]
    rfl
  have hα : A α = B α := LinearMap.congr_fun h α
  exact hα.trans (mul_comm _ _)

open private oneForm_eval from MathGenome.Internal.RiemannianGeometry02.Geo0702.Curvature.FormData
open P202.Geometry.ConnectionForms (pointDerivative_global scalarDerivative_global)

private def raisedOneForm (g : RiemannianMetric S) (β : FormValue S 1) : Field S := by
  let D := P202.ConnectionData.cotangentDual S
  let e := SmoothManifolds.MetricSplittings.metricIso (tangentBundle S) g D
  let covectorβ := Geo0702.FormData.toCovector β
  exact ⟨fun p => (P202.ScalarData.musical g p).symm (covectorβ.val p), fun p =>
    SmoothManifolds.manifoldContDiffAt_comp
      (P202.ConnectionData.cotangentBundle S).totalManifold.smoothStructure.property.1.1
      (covectorβ.property p) (e.inverse_smooth ⟨p, covectorβ.val p⟩)⟩

private theorem raisedOneForm_pairing (g : RiemannianMetric S) (β : FormValue S 1)
    (p : M) (v : TangentSpace S p) :
    pairing g p ((raisedOneForm g β).val p) v = (Geo0702.FormData.toCovector β).val p v :=
  P202.Geometry.RicciScalarBianchi.sharp_pairing g p _ v

theorem codifferentialOne_eq_neg_divergence (g : RiemannianMetric S)
    (L : Connection (tangentBundle S)) (hL : IsLeviCivita g L) (β : FormValue S 1) (p : M) :
    evaluationEquiv p 0 ((codifferentialValue g L 0 β).val p) Fin.elim0 =
      -P202.ScalarData.divergence L (raisedOneForm g β) p := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g p
  rw [congrFun (Geo0702.FormData.codifferential_apply g L hL 0 β) p,
    Geo0702.FormData.codifferential_orthonormal g L 0 β p b hb]
  unfold P202.ScalarData.divergence
  rw [trace_basis b]
  simp only [map_neg, map_sum, neg_apply, sum_apply, neg_inj,
    P202.Geometry.RicciScalarBianchi.orthonormal_repr g p b hb]
  apply Finset.sum_congr rfl
  intro i _
  let X := fieldLift p (b i)
  have hXp : X.val p = b i := fieldLift_value p _
  rw [← hXp, pointDerivative_global (tangentBundle S) L]
  rw [insertValue, LinearEquiv.apply_symm_apply, AlternatingMap.curryLeft_apply_apply]
  change evaluationEquiv p 1 (Geo0702.FormData.covariantAt L β p (X.val p)) _ = _
  rw [Geo0702.FormData.covariantAt_oneForm L β X p]
  change evaluationEquiv p 1 ((Geo0702.FormData.ofCovector
    ((dualConnectionValue L).cov X (Geo0702.FormData.toCovector β))).val p) _ = _
  simp only [Geo0702.FormData.ofCovector, LinearEquiv.apply_symm_apply]
  change ((dualConnectionValue L).cov X (Geo0702.FormData.toCovector β)).val p (X.val p) =
    pairing g p (X.val p) ((L.cov X (raisedOneForm g β)).val p)
  have h := P202.Geometry.InducedConnections.dualConnection_rule
    (tangentBundle S) (cotangentDual S) L X (Geo0702.FormData.toCovector β) X p
  change _ = scalarDerivative S (fun q => (Geo0702.FormData.toCovector β).val q (X.val q)) p
    (X.val p) - (Geo0702.FormData.toCovector β).val p ((L.cov X X).val p) at h
  change ((dualConnectionValue L).cov X (Geo0702.FormData.toCovector β)).val p (X.val p) = _ at h
  rw [h, show (fun q => (Geo0702.FormData.toCovector β).val q (X.val q)) =
    (fun q => pairing g q ((raisedOneForm g β).val q) (X.val q)) from
      funext fun q => (raisedOneForm_pairing g β q _).symm, hL.2,
    raisedOneForm_pairing, add_sub_cancel_right]
  exact g.symmetric p _ _

open SmoothManifolds.ModelData (sectionSupport)
open SmoothManifolds.BoundaryData (intrinsicBoundary)
open MeasureTheory
open scoped Topology

private theorem ofFunction_toFunction (α : FormValue S 0) :
    Geo0702.FormData.ofFunction (Geo0702.FormData.toFunction α) = α := by
  apply Subtype.ext
  funext p
  apply (evaluationEquiv p 0).injective
  apply AlternatingMap.ext
  intro v
  have hv : v = Fin.elim0 := Subsingleton.elim _ _
  subst v
  exact congrFun (congrArg Subtype.val
    (Geo0702.FormData.toFunction_ofFunction (Geo0702.FormData.toFunction α))) p

private theorem differential_pairing (g : RiemannianMetric S) (f : GlobalSmooth S)
    (β : FormValue S 1) (p : M) :
    formPairingValue g p 1 ((exteriorDerivativeValue S 0 (Geo0702.FormData.ofFunction f)).val p) (β.val p) =
      scalarDerivative S f.val p ((raisedOneForm g β).val p) := by
  let K := (Specs.Geo0702.Euler.ExteriorCalculus.canonicalCalculusValue S).val
  have hf := (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp f.property
  have hd := K.axioms.function_rule f.val hf p
  change (exteriorDerivativeValue S 0 (Geo0702.FormData.ofFunction f)).val p =
    (exteriorPower.oneEquiv ℝ _).symm (SmoothManifolds.CovectorData.dFunction S f.val hf p) at hd
  rw [hd]
  let η := SmoothManifolds.CovectorData.dFunction S f.val hf p
  rw [show (exteriorPower.oneEquiv ℝ _).symm η = exteriorPower.ιMulti ℝ 1 (fun _ => η) by
    apply (exteriorPower.oneEquiv ℝ _).injective
    rw [LinearEquiv.apply_symm_apply]
    simp]
  rw [formPairing_decomposable, Geo0702.FormData.evaluationEquiv_apply, oneForm_eval]
  change (Geo0702.FormData.toCovector β).val p ((P202.ScalarData.musical g p).symm η) = _
  rw [← raisedOneForm_pairing g β]
  change g.form p ((raisedOneForm g β).val p) ((P202.ScalarData.musical g p).symm η) = _
  rw [g.symmetric p]
  refine (P202.Geometry.RicciScalarBianchi.sharp_pairing g p η
    ((raisedOneForm g β).val p)).trans ?_
  unfold scalarDerivative scalarGerm
  rw [dite_eq_left (hf p)]
  rfl

theorem exteriorFormalAdjoint_zero (g : RiemannianMetric S) (L : Connection (tangentBundle S))
    (hL : IsLeviCivita g L) (α : FormValue S 0) (β : FormValue S 1)
    (hCompact : IsCompact (sectionSupport α.val ∩ sectionSupport β.val))
    (hInterior : sectionSupport α.val ∩ sectionSupport β.val ⊆ (intrinsicBoundary S)ᶜ) :
    letI : MeasurableSpace M := borel M
    let f := fun p => formPairingValue g p 1 ((exteriorDerivativeValue S 0 α).val p) (β.val p)
    let h := fun p => formPairingValue g p 0 (α.val p) ((codifferentialValue g L 0 β).val p)
    Integrable f (Specs.Geo0702.Core.Volume.measureValue g) ∧
      Integrable h (Specs.Geo0702.Core.Volume.measureValue g) ∧
      (∫ p, f p ∂Specs.Geo0702.Core.Volume.measureValue g) =
        ∫ p, h p ∂Specs.Geo0702.Core.Volume.measureValue g := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  letI : IsFiniteMeasureOnCompacts (Specs.Geo0702.Core.Volume.measureValue g) :=
    ⟨fun K hK => (Geo0702.Volume.measure_regular g).2.1 K hK⟩
  let u := Geo0702.FormData.toFunction α
  let X := raisedOneForm g β
  let W := mulSection u X
  let dα := exteriorDerivativeValue S 0 α
  let μ := Specs.Geo0702.Core.Volume.measureValue g
  let f (p : M) := formPairingValue g p 1 (dα.val p) (β.val p)
  let h (p : M) := formPairingValue g p 0 (α.val p) ((codifferentialValue g L 0 β).val p)
  let K := sectionSupport α.val ∩ sectionSupport β.val
  have hK : IsClosed K := isClosed_closure.inter isClosed_closure
  change Integrable f μ ∧ Integrable h μ ∧ (∫ p, f p ∂μ) = ∫ p, h p ∂μ
  have hf (p : M) : f p = scalarDerivative S u.val p (X.val p) := by
    have he := differential_pairing g u β p
    rwa [ofFunction_toFunction] at he
  have hh (p : M) : h p = -(u.val p * P202.ScalarData.divergence L X p) := by
    unfold h
    rw [zeroForm_pairing, codifferentialOne_eq_neg_divergence g L hL]
    change u.val p * _ = _
    rw [mul_neg]
  have hXzero (p : M) (hp : β.val p = 0) : X.val p = 0 := by
    change (P202.ScalarData.musical g p).symm
      ((AlternatingMap.ofSubsingleton ℝ (TangentSpace S p) ℝ (0 : Fin 1)).symm
        (evaluationEquiv p 1 (β.val p))) = 0
    rw [hp, map_zero]
    have hz : (AlternatingMap.ofSubsingleton ℝ (TangentSpace S p) ℝ (0 : Fin 1)).symm 0 = 0 := by
      ext v
      rfl
    rw [hz, map_zero]
  have huZero (p : M) (hp : α.val p = 0) : u.val p = 0 := by
    change evaluationEquiv p 0 (α.val p) Fin.elim0 = _
    simp [hp]
  have hsuppX : sectionSupport X.val ⊆ sectionSupport β.val := by
    apply closure_minimal _ isClosed_closure
    exact fun p hp => subset_closure (fun hz => hp (hXzero p hz))
  have hsuppα : sectionSupport dα.val ⊆ sectionSupport α.val :=
    SmoothManifolds.ExteriorDerivativeResults.derivative_support (cartanCotangent S) 0 α.val _ (by
      rw [← cartanDerivative α]
      exact (SmoothManifolds.CartanResults.operators_smooth (cartanCotangent S) (cartanBundle S)
        (originalField S X) 0 α.val (cartanForm α)).1)
  have hsuppf : tsupport f ⊆ K := by
    apply closure_minimal _ hK
    intro p hp
    exact ⟨hsuppα (subset_closure (fun hz => hp (by simp [f, hz]))),
      subset_closure (fun hz => hp (by simp [f, hz]))⟩
  have hsupph : tsupport h ⊆ K := by
    apply closure_minimal _ hK
    intro p hp
    exact ⟨subset_closure (fun hz => hp (by simp [h, hz])),
      hsuppX (P202.Geometry.DivergenceGreen.divergence_support L X
        (subset_closure (fun hz => hp (by simp [hh, hz]))))⟩
  have hsuppW : sectionSupport W.val ⊆ K := by
    apply closure_minimal _ hK
    intro p hp
    change u.val p • X.val p ≠ 0 at hp
    exact ⟨subset_closure (fun hz => hp (by simp [huZero p hz])),
      subset_closure (fun hz => hp (by simp [hXzero p hz]))⟩
  have hc (w : GlobalSmooth S) : Continuous w.val := by
    have hw := (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).1 w.property
    exact continuous_iff_continuousAt.mpr
      (fun p => ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).1 (hw p)).1)
  have cf : Continuous f := by
    have he : f = (act S X u).val := funext fun p => (hf p).trans (scalarDerivative_global u X p)
    rw [he]
    exact hc _
  have ch : Continuous h := by
    rw [show h = fun p => -(u.val p * P202.ScalarData.divergence L X p) from funext hh]
    exact ((hc u).mul (P202.Geometry.DivergenceGreen.divergence_continuous L X)).neg
  have fi := cf.integrable_of_hasCompactSupport (μ := μ)
    (hCompact.of_isClosed_subset isClosed_closure hsuppf)
  have hi := ch.integrable_of_hasCompactSupport (μ := μ)
    (hCompact.of_isClosed_subset isClosed_closure hsupph)
  have hdiv := (Geo0702.Divergence.integral_divergence_zero g L hL W
    (hCompact.of_isClosed_subset isClosed_closure hsuppW) (hsuppW.trans hInterior)).2
  have he : P202.ScalarData.divergence L W = fun p => f p - h p := by
    funext p
    rw [P202.Geometry.DivergenceGreen.divergence_product_apply, hf, hh, sub_neg_eq_add]
  rw [he, integral_sub fi hi] at hdiv
  exact ⟨fi, hi, sub_eq_zero.mp hdiv⟩

private def raiseFiber (g : RiemannianMetric S) (p : M) :
    Fiber (S := S) p 1 →ₗ[ℝ] TangentSpace S p :=
  ((P202.ScalarData.musical g p).symm.toLinearMap).comp
    (exteriorPower.oneEquiv ℝ _).toLinearMap

private theorem raiseFiber_pairing (g : RiemannianMetric S) (p : M)
    (α : Fiber (S := S) p 1) (v : TangentSpace S p) :
    pairing g p (raiseFiber g p α) v = evaluationEquiv p 1 α (fun _ => v) := by
  change pairing g p ((P202.ScalarData.musical g p).symm
    (exteriorPower.oneEquiv ℝ _ α)) v = _
  refine (P202.Geometry.RicciScalarBianchi.sharp_pairing g p
    (exteriorPower.oneEquiv ℝ _ α) v).trans ?_
  rw [Geo0702.FormData.evaluationEquiv_apply,
    SmoothManifolds.CartanResults.evaluate_degree_one (V := TangentSpace S p)]

private theorem raiseFiber_raised (g : RiemannianMetric S) (α : FormValue S 1) (p : M) :
    raiseFiber g p (α.val p) = (raisedOneForm g α).val p := by
  apply (P202.ScalarData.musical g p).injective
  ext v
  rw [P202.Geometry.ScalarCalculus.musical_apply, P202.Geometry.ScalarCalculus.musical_apply,
    raiseFiber_pairing, raisedOneForm_pairing, Geo0702.FormData.evaluationEquiv_apply,
    oneForm_eval α.val p (fun _ => v)]
  rfl

private theorem oneForm_pairing_raised (g : RiemannianMetric S) (p : M)
    (α β : Fiber (S := S) p 1) :
    formPairingValue g p 1 α β = pairing g p (raiseFiber g p α) (raiseFiber g p β) := by
  let η := exteriorPower.oneEquiv ℝ _ α
  have hα : α = exteriorPower.ιMulti ℝ 1 (fun _ => η) := by
    apply (exteriorPower.oneEquiv ℝ _).injective
    rw [exteriorPower.oneEquiv_ιMulti]
  rw [hα, formPairing_decomposable]
  change evaluationEquiv p 1 β (fun _ => (P202.ScalarData.musical g p).symm η) = _
  rw [← raiseFiber_pairing]
  have hh : raiseFiber g p (exteriorPower.ιMulti ℝ 1 (fun _ => η)) =
      (P202.ScalarData.musical g p).symm η := by
    change (P202.ScalarData.musical g p).symm (exteriorPower.oneEquiv ℝ _
      (exteriorPower.ιMulti ℝ 1 (fun _ => η))) = _
    rw [exteriorPower.oneEquiv_ιMulti]
  rw [hh]
  exact g.symmetric p _ _

private theorem covariant_raised (g : RiemannianMetric S) (L : Connection (tangentBundle S))
    (hL : IsLeviCivita g L) (α : FormValue S 1) (X : Field S) (p : M) :
    (L.cov X (raisedOneForm g α)).val p = raiseFiber g p (covariantAtValue L α p (X.val p)) := by
  apply (P202.ScalarData.musical g p).injective
  ext v
  let Y := fieldLift p v
  rw [← fieldLift_value p v]
  change pairing g p ((L.cov X (raisedOneForm g α)).val p) (Y.val p) =
    pairing g p (raiseFiber g p (covariantAtValue L α p (X.val p))) (Y.val p)
  rw [raiseFiber_pairing, ← show (fun i : Fin 1 => ((fun _ => Y) i).val p) =
    (fun _ => Y.val p) from rfl, Geo0702.FormData.covariantAt_rule]
  have h := hL.2 X (raisedOneForm g α) Y p
  have hf : (fun q => pairing g q ((raisedOneForm g α).val q) (Y.val q)) =
      (fun q => evaluationEquiv q 1 (α.val q) (fun _ => Y.val q)) := by
    funext q
    rw [← raiseFiber_raised, raiseFiber_pairing]
  rw [hf, ← raiseFiber_raised g α p, raiseFiber_pairing] at h
  have hu : Function.update (fun _ : Fin 1 => Y) 0 (L.cov X Y) =
      (fun _ => L.cov X Y) := by
    funext i
    rw [Subsingleton.elim i 0, Function.update_self]
  simpa only [covariantEvaluation, Fin.sum_univ_one, hu] using (eq_sub_of_add_eq h.symm)

open Geo0702.RoughData (BundleOneForm derivativeEvaluation derivativeAt sectionDerivative
  connectionCodifferential oneFormPairing)
open private insertionBilinear from MathGenome.Internal.RiemannianGeometry02.Geo0702.Curvature.FormData

private theorem contractForm_value {k : ℕ} (α : FormValue S (k+1)) (Y : Field S) (p : M) :
    (contractForm Y α).val p = insertValue p k (Y.val p) (α.val p) := by
  apply (evaluationEquiv p k).injective
  apply AlternatingMap.ext
  intro v
  change evaluationEquiv p k (contraction (cartanCotangent S) Y.val (k+1) α.val p) v = _
  rw [contract_evaluation, insertValue, LinearEquiv.apply_symm_apply]
  rfl

private def raisedInsertion (g : RiemannianMetric S) (β : FormValue S 2) :
    BundleOneForm (tangentBundle S) where
  val p := (raiseFiber g p).comp ((insertionBilinear (S := S) p 1).flip (β.val p))
  smooth Y := by
    have he (p : M) : raiseFiber g p
        (((insertionBilinear (S := S) p 1).flip (β.val p)) (Y.val p)) =
        (raisedOneForm g (contractForm Y β)).val p := by
      change raiseFiber g p (insertValue p 1 (Y.val p) (β.val p)) = _
      rw [← contractForm_value, raiseFiber_raised]
    simp_rw [LinearMap.comp_apply, he]
    exact (raisedOneForm g (contractForm Y β)).property

private theorem raisedInsertion_evaluate (g : RiemannianMetric S) (β : FormValue S 2)
    (Y : Field S) : (raisedInsertion g β).evaluate Y = raisedOneForm g (contractForm Y β) := by
  apply P202.Geometry.ConnectionForms.section_ext
  intro p
  change raiseFiber g p (insertValue p 1 (Y.val p) (β.val p)) = _
  rw [← contractForm_value, raiseFiber_raised]

private theorem derivative_raisedInsertion (g : RiemannianMetric S) (L : Connection (tangentBundle S))
    (hL : IsLeviCivita g L) (β : FormValue S 2) (X Y : Field S) (p : M) :
    (derivativeEvaluation L L (raisedInsertion g β) X Y).val p =
      raiseFiber g p (insertValue p 1 (Y.val p) (covariantAtValue L β p (X.val p))) := by
  letI : AddCommGroup (TangentSpace S p) := SmoothManifolds.BoundaryConeData.tangentSpaceAddCommGroup S p
  unfold derivativeEvaluation
  rw [raisedInsertion_evaluate, raisedInsertion_evaluate]
  change (L.cov X (raisedOneForm g (contractForm Y β))).val p -
    (raisedOneForm g (contractForm (L.cov X Y) β)).val p = _
  rw [covariant_raised g L hL, ← raiseFiber_raised]
  refine ((raiseFiber g p).map_sub
    (covariantAtValue L (contractForm Y β) p (X.val p))
    ((contractForm (L.cov X Y) β).val p)).symm.trans ?_
  apply congrArg (raiseFiber g p)
  apply (evaluationEquiv p 1).injective
  apply AlternatingMap.ext
  intro v
  let Z : Fin 1 → Field S := fun i => fieldLift p (v i)
  have hZ : (fun i => (Z i).val p) = v := funext fun i => fieldLift_value p _
  rw [← hZ, map_sub, sub_apply, Geo0702.FormData.covariantAt_rule, covariantEvaluation_contract]
  change covariantEvaluation L β X (Fin.cons Y Z) p +
    evalOn β.val (Fin.cons (L.cov X Y) Z) p -
      evalOn (contractForm (L.cov X Y) β).val Z p = _
  rw [evalOn_contract, add_sub_cancel_right, ← Geo0702.FormData.covariantAt_rule L 2 β,
    insertValue, LinearEquiv.apply_symm_apply, AlternatingMap.curryLeft_apply_apply]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem exteriorFormalAdjoint_one (g : RiemannianMetric S) (L : Connection (tangentBundle S))
    (hL : IsLeviCivita g L) (α : FormValue S 1) (β : FormValue S 2)
    (hCompact : IsCompact (sectionSupport α.val ∩ sectionSupport β.val))
    (hInterior : sectionSupport α.val ∩ sectionSupport β.val ⊆ (intrinsicBoundary S)ᶜ) :
    letI : MeasurableSpace M := borel M
    let f := fun p => formPairingValue g p 2 ((exteriorDerivativeValue S 1 α).val p) (β.val p)
    let h := fun p => formPairingValue g p 1 (α.val p) ((codifferentialValue g L 1 β).val p)
    Integrable f (Specs.Geo0702.Core.Volume.measureValue g) ∧
      Integrable h (Specs.Geo0702.Core.Volume.measureValue g) ∧
      (∫ p, f p ∂Specs.Geo0702.Core.Volume.measureValue g) =
        ∫ p, h p ∂Specs.Geo0702.Core.Volume.measureValue g := by
  letI : MeasurableSpace M := borel M
  let s := raisedOneForm g α
  let T := raisedInsertion g β
  have hs : sectionSupport s.val ⊆ sectionSupport α.val := by
    apply closure_minimal _ isClosed_closure
    intro p hp
    apply subset_closure
    exact fun hz => hp (by rw [show s.val p = raiseFiber g p (α.val p) from
      (raiseFiber_raised g α p).symm, hz, map_zero])
  have hT : Specs.Geo0702.Core.RoughLaplacian.formSupport T ⊆ sectionSupport β.val := by
    apply closure_minimal _ isClosed_closure
    intro p hp
    apply subset_closure
    intro hz
    apply hp
    apply LinearMap.ext
    intro v
    change raiseFiber g p (insertValue p 1 v (β.val p)) = 0
    rw [hz]
    simp [insertValue]
  have hS := Set.inter_subset_inter hs hT
  have hadj := Geo0702.connection_formalAdjoint g g L L s T hL hL.2
    (hCompact.of_isClosed_subset (isClosed_closure.inter isClosed_closure) hS)
    (hS.trans hInterior)
  have hf : (fun p => oneFormPairing g g p ((sectionDerivative L s).val p) (T.val p)) =
      (fun p => formPairingValue g p 2 ((exteriorDerivativeValue S 1 α).val p) (β.val p)) := by
    funext p
    obtain ⟨b, hb⟩ := exists_orthonormal_basis g p
    rw [Geo0702.bundleOneFormPairing_frame g g _ T p b hb, exteriorPairing_frame g L hL 1 α β p b hb]
    refine Finset.sum_congr rfl fun i _ => ?_
    let X := fieldLift p (b i)
    have hX : X.val p = b i := fieldLift_value p _
    rw [oneForm_pairing_raised, ← hX]
    change pairing g p (pointDerivative L s.val p (X.val p))
      (raiseFiber g p (insertValue p 1 (X.val p) (β.val p))) = _
    rw [pointDerivative_global (tangentBundle S) L s p X, covariant_raised g L hL]
  have hh : (fun p => g.form p (s.val p) (connectionCodifferential g L L T p)) =
      (fun p => formPairingValue g p 1 (α.val p) ((codifferentialValue g L 1 β).val p)) := by
    funext p
    rw [oneForm_pairing_raised, raiseFiber_raised, congrFun (Geo0702.FormData.codifferential_apply g L hL 1 β) p]
    obtain ⟨b, hb⟩ := exists_orthonormal_basis g p
    let e := fun i : Fin n => fieldLift p (b i)
    have he (i : Fin n) : (e i).val p = b i := fieldLift_value p _
    change pairing g p (s.val p) (Geo0702.RoughData.connectionCodifferential g L L T p) =
      pairing g p (s.val p) (raiseFiber g p (codifferentialFieldValue g L β p))
    apply congrArg (pairing g p (s.val p))
    rw [Geo0702.connectionCodifferential_frame g L L T p b e hb he,
      Geo0702.FormData.codifferential_orthonormal g L 1 β p b hb, map_neg, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [derivative_raisedInsertion g L hL β (e i) (e i) p, he]
  change Integrable _ _ ∧ Integrable _ _ ∧ _ at hadj
  simpa only [hf, hh] using hadj

theorem exteriorFormalAdjoint_above_dimension (g : RiemannianMetric S)
    (L : Connection (tangentBundle S)) (hL : IsLeviCivita g L) (k : ℕ) (hk : n ≤ k)
    (α : FormValue S k) (β : FormValue S (k+1)) :
    letI : MeasurableSpace M := borel M
    let f := fun p => formPairingValue g p (k+1) ((exteriorDerivativeValue S k α).val p) (β.val p)
    let h := fun p => formPairingValue g p k (α.val p) ((codifferentialValue g L k β).val p)
    Integrable f (Specs.Geo0702.Core.Volume.measureValue g) ∧
      Integrable h (Specs.Geo0702.Core.Volume.measureValue g) ∧
      (∫ p, f p ∂Specs.Geo0702.Core.Volume.measureValue g) =
        ∫ p, h p ∂Specs.Geo0702.Core.Volume.measureValue g := by
  letI : MeasurableSpace M := borel M
  have hz (p : M) (v : Fiber (S := S) p (k+1)) : v = 0 := by
    have hd := SmoothManifolds.tangent_dimension S p
    letI : FiniteDimensional ℝ (TangentSpace S p) := hd.1
    exact SmoothManifolds.ExteriorAlgebraResults.above_dimension (TangentSpace S p) (k+1)
      (hd.2.symm ▸ Nat.lt_succ_of_le hk) v
  have hδ : (codifferentialValue g L k β).val = 0 := by
    funext p
    rw [congrFun (Geo0702.FormData.codifferential_apply g L hL k β) p]
    unfold codifferentialFieldValue
    simp only [hz p, insertValue, map_zero, AlternatingMap.curryLeft_zero, LinearMap.zero_apply,
      Finset.sum_const_zero, neg_zero, Pi.zero_apply]
  simp only [hz, map_zero, hδ, Pi.zero_apply, integral_zero]
  exact ⟨integrable_zero M ℝ _, integrable_zero M ℝ _, trivial⟩

theorem exteriorFormalAdjoint : ExteriorFormalAdjoint.{u} := by
  intro n a M _ S g L hL k hk α β hCompact hInterior
  rcases k with _ | k
  · exact exteriorFormalAdjoint_zero g L hL α β hCompact hInterior
  rcases k with _ | k
  · exact exteriorFormalAdjoint_one g L hL α β hCompact hInterior
  · exact exteriorFormalAdjoint_above_dimension g L hL _ (by omega) α β

end Geo0702.FormAdjoint
