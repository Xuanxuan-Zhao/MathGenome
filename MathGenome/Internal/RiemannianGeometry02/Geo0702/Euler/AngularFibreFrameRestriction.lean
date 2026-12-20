import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularFibreFrameRestriction
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularFibreOrientedBasis
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.EulerPullbackNaturality
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.AngularFibreOrientedBasis
/-! Vertical calculations for the angular transgression. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Geo0702.Euler.AngularFibreFrameRestriction

universe u v

open Specs.Geo0702.Euler.PfaffianVariation

section PolynomialIntegral

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

private theorem polynomialIntegral_eval {d : ℕ} {f : ℝ → V} {I : V}
    (h : IsPolynomialIntegral d f I) (L : V →ₗ[ℝ] ℝ) :
    L I = ∫ t in (0 : ℝ)..1, L (f t) := by
  obtain ⟨c, hf, hI⟩ := h
  have heval (t : ℝ) : L (f t) = ∑ j : Fin d, t ^ j.val * L (c j) := by
    simp only [hf t, map_sum, map_smul, smul_eq_mul]
  simp only [heval, hI, map_sum, map_smul, smul_eq_mul]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_mul_const, integral_pow]
    simp [div_eq_mul_inv]
  · intro j _
    exact ((continuous_id.pow j.val).mul continuous_const).intervalIntegrable _ _

end PolynomialIntegral

/-- The endomorphism (u v^mathsf{T}-v u^mathsf{T}) in orthonormal coordinates. -/
def fibreCorrectionMatrix {r : ℕ} (u v : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => u i * v j - v i * u j

private theorem fibreCorrectionMatrix_mul {r : ℕ} (u v w : Fin r → ℝ)
    (hu : ∑ k, u k * u k = 1) (hv : ∑ k, u k * v k = 0) (hw : ∑ k, u k * w k = 0)
    (i j : Fin r) :
    (fibreCorrectionMatrix u v * fibreCorrectionMatrix u w) i j =
      -(u i * u j * (∑ k, v k * w k)) - v i * w j := by
  classical
  have ht (k : Fin r) :
      (u i * v k - v i * u k) * (u k * w j - w k * u j) =
        (u i * w j * (u k * v k) - u i * u j * (v k * w k)) -
          (v i * w j * (u k * u k) - v i * u j * (u k * w k)) := by ring
  simp only [Matrix.mul_apply, fibreCorrectionMatrix, Matrix.of_apply, ht, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hu, hv, hw, mul_zero, mul_one, zero_sub, sub_zero]

theorem fibreCorrectionMatrix_commutator {r : ℕ} (u v w : Fin r → ℝ)
    (hu : ∑ k, u k * u k = 1) (hv : ∑ k, u k * v k = 0) (hw : ∑ k, u k * w k = 0)
    (i j : Fin r) :
    (fibreCorrectionMatrix u v * fibreCorrectionMatrix u w -
        fibreCorrectionMatrix u w * fibreCorrectionMatrix u v) i j =
      -(v i * w j - w i * v j) := by
  rw [Matrix.sub_apply, fibreCorrectionMatrix_mul u v w hu hv hw,
    fibreCorrectionMatrix_mul u w v hu hw hv]
  have h : (∑ k, w k * v k) = ∑ k, v k * w k := by simp only [mul_comm (w _) (v _)]
  rw [h]
  ring

theorem fibreCurvature_linear_quadratic {r : ℕ} (u v w : Fin r → ℝ)
    (hu : ∑ k, u k * u k = 1) (hv : ∑ k, u k * v k = 0) (hw : ∑ k, u k * w k = 0)
    (t : ℝ) (i j : Fin r) :
    2 * t * (v i * w j - w i * v j) +
      t^2 * (fibreCorrectionMatrix u v * fibreCorrectionMatrix u w -
        fibreCorrectionMatrix u w * fibreCorrectionMatrix u v) i j =
      (2*t - t^2) * (v i * w j - w i * v j) := by
  rw [fibreCorrectionMatrix_commutator u v w hu hv hw]
  ring

/-- The number of Pfaffian summands with the distinguished index in the first
pair. The two choices of position each leave a free permutation of the tail. -/
theorem firstPair_card (n : ℕ) :
    Fintype.card {σ : Equiv.Perm (Fin (n+2)) // σ 0 = 0 ∨ σ 1 = 0} =
      2 * (n+1).factorial := by
  let E : Equiv.Perm (Fin (n+2)) ≃ Fin (n+2) × Equiv.Perm (Fin (n+1)) :=
    ({ toFun := Equiv.symm
       invFun := Equiv.symm
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } :
        Equiv.Perm (Fin (n+2)) ≃ Equiv.Perm (Fin (n+2))).trans Equiv.Perm.decomposeFin
  have hfst (σ : Equiv.Perm (Fin (n+2))) : (E σ).1 = σ.symm 0 := by
    change (Equiv.Perm.decomposeFin σ.symm).1 = _
    rw [← Equiv.Perm.decomposeFin_symm_apply_zero
      (Equiv.Perm.decomposeFin σ.symm).1 (Equiv.Perm.decomposeFin σ.symm).2]
    exact congrArg (fun τ : Equiv.Perm (Fin (n+2)) => τ 0)
      (Equiv.Perm.decomposeFin.symm_apply_apply σ.symm)
  let e := E.subtypeEquiv (p := fun σ => σ 0 = 0 ∨ σ 1 = 0)
    (q := fun z => z.1 = 0 ∨ z.1 = 1) (by
      intro σ
      rw [hfst]
      exact or_congr
        ⟨fun h => σ.symm_apply_eq.mpr h.symm, fun h => (σ.symm_apply_eq.mp h).symm⟩
        ⟨fun h => σ.symm_apply_eq.mpr h.symm, fun h => (σ.symm_apply_eq.mp h).symm⟩)
  let e' : {z : Fin (n+2) × Equiv.Perm (Fin (n+1)) // z.1 = 0 ∨ z.1 = 1} ≃
      {i : Fin (n+2) // i = 0 ∨ i = 1} × Equiv.Perm (Fin (n+1)) :=
    { toFun := fun z => (⟨z.val.1, z.property⟩, z.val.2)
      invFun := fun z => ⟨(z.1.val, z.2), z.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr (e.trans e'), Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  rw [Fintype.card_subtype_eq_or_eq_of_ne (show (0 : Fin (n+2)) ≠ 1 from Fin.zero_ne_one)]

/-- The count of first-pair permutation terms with the Pfaffian
normalization, before the Euler scaling and integration. -/
theorem normalized_firstPair_count (m : ℕ) (hm : 0 < m) :
    (m : ℝ) * (2 * ((2*m-1).factorial : ℝ)) / ((2 : ℝ)^m * (m.factorial : ℝ)) =
      (Nat.doubleFactorial (2*m-1) : ℝ) := by
  have hn : 2*m - 1 + 1 = 2*m := by omega
  have h : (2*m).factorial =
      Nat.doubleFactorial (2*m-1) * (2^m * m.factorial) := by
    have h' := Nat.factorial_eq_mul_doubleFactorial (2*m-1)
    rw [hn, Nat.doubleFactorial_two_mul] at h'
    exact h'.trans (Nat.mul_comm _ _)
  have h₁ : ((2*m).factorial : ℝ) =
      (Nat.doubleFactorial (2*m-1) : ℝ) * ((2 : ℝ)^m * (m.factorial : ℝ)) := by
    exact_mod_cast h
  have h₂ : ((2*m).factorial : ℝ) = 2 * (m : ℝ) * ((2*m-1).factorial : ℝ) := by
    conv_lhs => rw [← hn, Nat.factorial_succ, Nat.cast_mul, hn]
    push_cast
    rfl
  have hb : ((2 : ℝ)^m * (m.factorial : ℝ)) ≠ 0 := by positivity
  apply (div_eq_iff hb).mpr
  rw [← h₁, h₂]
  ring

open SmoothManifolds (ModelKind differential differential_spec)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MapData
open SmoothManifolds.ModelData SmoothManifolds.BundleData SmoothManifolds.ProductData
open SmoothManifolds.ExteriorData SmoothManifolds.FormPullbackData
open SmoothManifolds.CovectorData SmoothManifolds.BundleOperationsData
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.Pfaffian
open Specs.Geo0702.Euler.AngularForm
open Specs.Geo0702.Euler.PfaffianAlgebra (SquareForms)
open P202.ConnectionData
open P202.Geometry.PullbackConnections (pullFrame)
open Geo0702.Euler.EulerFrameComparison (pullback_comp_equality)

open private preimageMap preimageMap_smooth preimage_connectionMatrix from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.EulerPullbackNaturality

section ConstantPullback

variable {n l : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold l b N}

private theorem differential_eq_zero_of_constant {f : N → M} (hf : IsSmoothMap T S f)
    (q : M) (hq : ∀ p, f p = q) (p : N) :
    differential T S f hf p = 0 := by
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  apply LinearMap.ext
  intro s
  obtain ⟨r, _, hr⟩ := (SmoothManifolds.mem_smoothGermAlgebra_iff S (f p) s.val).mp s.property
  change (differential T S f hf p w).val s = 0
  have hconst : r ∘ f = fun _ => r q := funext fun x => congrArg r (hq x)
  have he : Filter.Germ.ofFun (r ∘ f) =
      (algebraMap ℝ (SmoothGerm T p) (r q)).val := by
    rw [hconst]
    rfl
  rw [differential_spec T S f hf p w s _ r hr.symm he]
  exact SmoothManifolds.derivation_kills_constants (germEvaluation T p) w (r q)

private theorem pullback_one_eq_zero_of_constant {f : N → M} (hf : IsSmoothMap T S f)
    (q : M) (hq : ∀ p, f p = q) (α : smoothFormValue S 1) :
    pullbackValue f hf 1 α = 0 := by
  apply Subtype.ext
  funext p
  apply (exteriorPower.oneEquiv ℝ (CotangentFiber T p)).injective
  change exteriorPower.oneEquiv ℝ (CotangentFiber T p)
    (pullbackField T S f (differential T S f hf) α.val p) = _
  rw [Geo06.FormPullback.pullback_one_conditional]
  rw [differential_eq_zero_of_constant hf q hq p, LinearMap.comp_zero]
  exact (map_zero (exteriorPower.oneEquiv ℝ (CotangentFiber T p))).symm

end ConstantPullback

section BaseConnection

variable {n l d r : ℕ} {a b c : ModelKind} {M N X : Type u}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X]
  {S : SmoothManifold n a M} {T : SmoothManifold l b N}
  {Q : SmoothManifold d c X}
  {ι : Type v} {E : M → Type u} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {f : N → M} (hf : IsSmoothMap T S f)
  {U : Set M} {hU : IsOpen U}

/-- Along a map into a pulled-back frame domain whose projection is constant,
the original pullback connection matrix vanishes entrywise. -/
theorem pullback_connectionMatrix_of_constant (C : Connection B) (e : LocalFrame B U hU)
    (p : U) :
    let P := P202.PullbackData.bundle B T f hf
    letI := P.space.topology
    let D := P202.Geometry.PullbackConnections.pullback B f hf P C
    let hW := hU.preimage (continuous_iff_continuousAt.mpr (fun z => (hf z).1))
    let W := (frameDomainValue T (f ⁻¹' U) hW).manifold
    ∀ (j : X → f ⁻¹' U) (hj : IsSmoothMap Q W j),
      (∀ x, f (j x).val = p.val) →
      ∀ i k, pullbackValue j hj 1 (connectionMatrixValue D (pullFrame B f hf P hU e) i k) = 0 := by
  dsimp only
  intro j hj hconst i k
  rw [← preimage_connectionMatrix f hf hU C e]
  change pullbackValue j hj 1 (pullbackValue (preimageMap f) (preimageMap_smooth f hf hU) 1
    (connectionMatrixValue C e i k)) = 0
  have hcomp := SmoothManifolds.manifoldContDiff_comp (⊤ : ENat) _ _ _
    ((frameDomainValue T (f ⁻¹' U)
      (hU.preimage (continuous_iff_continuousAt.mpr (fun z => (hf z).1)))).manifold.smoothStructure.property.1.1)
    _ _ hj (preimageMap_smooth f hf hU)
  rw [pullback_comp_equality _ _ hj (preimageMap_smooth f hf hU) hcomp]
  exact pullback_one_eq_zero_of_constant hcomp p (fun x => Subtype.ext (hconst x)) _

end BaseConnection

section ScalarForms

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

open SmoothManifolds.PartitionData (ScalarSmooth)

private def scalarForm (S : SmoothManifold n a M) (f : M → ℝ)
    (hf : ScalarSmooth S.smoothStructure.val f) : smoothFormValue S 0 := by
  refine ⟨scalarField S f, ((canonicalCalculusValue S).val.mem_forms _ _).mpr ?_⟩
  apply (Geo06.DifferentialForms.scalar_smooth (cotangentValue S) (formBundleValue S 0) _).mpr
  have he : _root_.Specs.Geo06.DifferentialForms.scalarEquivValue S (scalarField S f) = f := by
    funext p
    exact (exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TangentSpace S p))).apply_symm_apply (f p)
  rw [he]
  exact hf

private theorem d_scalarForm (f : M → ℝ) (hf : ScalarSmooth S.smoothStructure.val f) (p : M) :
    exteriorPower.oneEquiv ℝ (CotangentFiber S p)
      ((exteriorDerivativeValue S 0 (scalarForm S f hf)).val p) = scalarDerivative S f p := by
  have he := (canonicalCalculusValue S).val.axioms.function_rule f hf p
  change _ =
    SmoothManifolds.CovectorData.germDifferential S p (P202.ConnectionData.scalarGerm S f p)
  rw [show ((exteriorDerivativeValue S 0 (scalarForm S f hf)).val p) =
    (exteriorPower.oneEquiv ℝ (CotangentFiber S p)).symm (dFunction S f hf p) from he,
    LinearEquiv.apply_symm_apply]
  unfold dFunction P202.ConnectionData.scalarGerm
  rw [dite_eq_left (hf p)]
  exact congrArg (germDifferential S p) (Subtype.ext rfl)

open Geo0702.Euler.PfaffianLocalAlgebra (evalForm eval_injective)
open private eval_wedge eval_d_wedge from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.PfaffianLocalAlgebra

private theorem d_wedge_scalar_exact (f g : smoothFormValue S 0) :
    exteriorDerivativeValue S 1 (wedgeValue f (exteriorDerivativeValue S 0 g)) =
      wedgeValue (exteriorDerivativeValue S 0 f) (exteriorDerivativeValue S 0 g) := by
  have hsq : exteriorDerivativeValue S 1 (exteriorDerivativeValue S 0 g) = 0 :=
    _root_.Specs.Geo06.DeRhamComplex.square (canonicalCalculusValue S).val 0 g
  apply eval_injective
  intro p
  have hl := eval_d_wedge p f (exteriorDerivativeValue S 0 g)
  change evalForm p 2 (exteriorDerivativeValue S 1 (wedgeValue f (exteriorDerivativeValue S 0 g))) =
    _ at hl
  rw [hl, hsq, map_zero, mul_zero, smul_zero, add_zero]
  exact (eval_wedge p (exteriorDerivativeValue S 0 f) (exteriorDerivativeValue S 0 g)).symm

private def formEvaluation (p : M) (k : ℕ) (v : Fin k → TangentSpace S p) :
    smoothFormValue S k →ₗ[ℝ] ℝ where
  toFun ω := evaluate (TangentSpace S p) k (ω.val p) v
  map_add' α β := by
    change evaluate (TangentSpace S p) k (α.val p + β.val p) v = _
    rw [map_add]
    rfl
  map_smul' t α := by
    change evaluate (TangentSpace S p) k (t • α.val p) v = _
    rw [map_smul]
    rfl

private theorem evaluate_wedge_one {V : Type u} [AddCommGroup V] [Module ℝ V]
    (α β : Fiber V 1) (v : Fin 2 → V) :
    evaluate V 2 (wedge α β) v =
      (exteriorPower.oneEquiv ℝ (Module.Dual ℝ V) α) (v 0) *
        (exteriorPower.oneEquiv ℝ (Module.Dual ℝ V) β) (v 1) -
      (exteriorPower.oneEquiv ℝ (Module.Dual ℝ V) α) (v 1) *
        (exteriorPower.oneEquiv ℝ (Module.Dual ℝ V) β) (v 0) := by
  let A := exteriorPower.oneEquiv ℝ (Module.Dual ℝ V) α
  let B := exteriorPower.oneEquiv ℝ (Module.Dual ℝ V) β
  have hα : exteriorPower.ιMulti ℝ 1 (fun _ => A) = α :=
    (exteriorPower.oneEquiv ℝ (Module.Dual ℝ V)).injective (by simp [A])
  have hβ : exteriorPower.ιMulti ℝ 1 (fun _ => B) = β :=
    (exteriorPower.oneEquiv ℝ (Module.Dual ℝ V)).injective (by simp [B])
  conv_lhs => rw [← hα, ← hβ, Geo06.ExteriorAlgebra.wedge_decomposable]
  change Geo06.ExteriorAlgebra.evaluate V 2 _ v = _
  rw [Geo06.ExteriorAlgebra.determinant_normalization, Matrix.det_fin_two]
  rfl

private theorem formEvaluation_wedge_one (p : M) (v : Fin 2 → TangentSpace S p)
    (α β : smoothFormValue S 1) :
    formEvaluation p 2 v (wedgeValue α β) =
      (exteriorPower.oneEquiv ℝ (CotangentFiber S p) (α.val p)) (v 0) *
        (exteriorPower.oneEquiv ℝ (CotangentFiber S p) (β.val p)) (v 1) -
      (exteriorPower.oneEquiv ℝ (CotangentFiber S p) (α.val p)) (v 1) *
        (exteriorPower.oneEquiv ℝ (CotangentFiber S p) (β.val p)) (v 0) := by
  change evaluate (TangentSpace S p) 2
    (wedge (V := TangentSpace S p) (k := 1) (l := 1) (α.val p) (β.val p)) v = _
  have h := evaluate_wedge_one (V := TangentSpace S p) (α.val p) (β.val p) v
  with_reducible exact h

private def coordinateCorrection {r : ℕ} (f : Fin r → smoothFormValue S 0) :
    SquareForms S r 1 :=
  Matrix.of fun i j =>
    wedgeValue (f i) (exteriorDerivativeValue S 0 (f j)) -
      wedgeValue (f j) (exteriorDerivativeValue S 0 (f i))

/-- The linear term of the vertical curvature is twice the wedge of the
coordinate differentials. -/
theorem coordinateCorrection_derivative {r : ℕ} (f : Fin r → smoothFormValue S 0)
    (p : M) (v : Fin 2 → TangentSpace S p) (i j : Fin r) :
    formEvaluation p 2 v (exteriorDerivativeValue S 1 (coordinateCorrection f i j)) =
      2 * formEvaluation p 2 v
        (wedgeValue (exteriorDerivativeValue S 0 (f i)) (exteriorDerivativeValue S 0 (f j))) := by
  change formEvaluation p 2 v (exteriorDerivativeValue S 1
    (wedgeValue (f i) (exteriorDerivativeValue S 0 (f j)) -
      wedgeValue (f j) (exteriorDerivativeValue S 0 (f i)))) = _
  rw [map_sub (exteriorDerivativeValue S 1), d_wedge_scalar_exact, d_wedge_scalar_exact,
    map_sub (formEvaluation p 2 v)]
  simp only [formEvaluation_wedge_one]
  ring

private def oneFormEvaluation (p : M) (v : TangentSpace S p) : smoothFormValue S 1 →ₗ[ℝ] ℝ where
  toFun α := (exteriorPower.oneEquiv ℝ (CotangentFiber S p) (α.val p)) v
  map_add' α β := by
    change (exteriorPower.oneEquiv ℝ (CotangentFiber S p) (α.val p + β.val p)) v = _
    rw [map_add]
    rfl
  map_smul' t α := by
    change (exteriorPower.oneEquiv ℝ (CotangentFiber S p) (t • α.val p)) v = _
    rw [map_smul]
    rfl

private theorem scalar_wedge_apply (f : smoothFormValue S 0) (α : smoothFormValue S 1)
    (p : M) (v : TangentSpace S p) :
    oneFormEvaluation p v (wedgeValue f α) =
      exteriorPower.zeroEquiv ℝ (CotangentFiber S p) (f.val p) * oneFormEvaluation p v α := by
  let e := exteriorPower.zeroEquiv ℝ (CotangentFiber S p)
  have hw : (wedgeValue f α).val p = (e (f.val p)) • α.val p := by
    apply Subtype.ext
    change (f.val p).val * (α.val p).val = (e (f.val p)) • (α.val p).val
    conv_lhs => rw [← e.symm_apply_apply (f.val p)]
    simp only [e, exteriorPower.zeroEquiv_symm_apply, Submodule.coe_smul]
    change (_ • ExteriorAlgebra.ιMulti ℝ 0 _) * _ = _
    rw [ExteriorAlgebra.ιMulti_zero_apply, smul_mul_assoc, one_mul]
  change (exteriorPower.oneEquiv ℝ (CotangentFiber S p) ((wedgeValue f α).val p)) v = _
  rw [hw, map_smul]
  rfl

private theorem coordinateCorrection_apply {r : ℕ}
    (f : Fin r → M → ℝ) (hf : ∀ i, ScalarSmooth S.smoothStructure.val (f i))
    (p : M) (v : TangentSpace S p) (i j : Fin r) :
    oneFormEvaluation p v (coordinateCorrection (fun i => scalarForm S (f i) (hf i)) i j) =
      fibreCorrectionMatrix (fun i => f i p) (fun i => scalarDerivative S (f i) p v) i j := by
  change oneFormEvaluation p v (wedgeValue (scalarForm S (f i) (hf i))
      (exteriorDerivativeValue S 0 (scalarForm S (f j) (hf j))) -
    wedgeValue (scalarForm S (f j) (hf j))
      (exteriorDerivativeValue S 0 (scalarForm S (f i) (hf i)))) = _
  rw [map_sub (oneFormEvaluation p v), scalar_wedge_apply, scalar_wedge_apply]
  change _ = f i p * scalarDerivative S (f j) p v - scalarDerivative S (f i) p v * f j p
  have hval (k : Fin r) :
      exteriorPower.zeroEquiv ℝ (CotangentFiber S p) ((scalarForm S (f k) (hf k)).val p) = f k p :=
    (exteriorPower.zeroEquiv ℝ (CotangentFiber S p)).apply_symm_apply _
  rw [hval, hval]
  change f i p * (exteriorPower.oneEquiv ℝ (CotangentFiber S p)
      ((exteriorDerivativeValue S 0 (scalarForm S (f j) (hf j))).val p)) v -
    f j p * (exteriorPower.oneEquiv ℝ (CotangentFiber S p)
      ((exteriorDerivativeValue S 0 (scalarForm S (f i) (hf i))).val p)) v = _
  rw [d_scalarForm, d_scalarForm, mul_comm (f j p)]

/-- Curvature of the vertical affine path once the connection difference
is expressed in the sphere coordinates. -/
theorem coordinateCorrection_curvature {r : ℕ}
    (f : Fin r → M → ℝ) (hf : ∀ i, ScalarSmooth S.smoothStructure.val (f i))
    (p : M) (v : Fin 2 → TangentSpace S p)
    (hu : ∑ k, f k p * f k p = 1)
    (htan : ∀ l, ∑ k, f k p * scalarDerivative S (f k) p (v l) = 0)
    (t : ℝ) (i j : Fin r) :
    formEvaluation p 2 v
      (curvatureMatrixValue (t • coordinateCorrection (fun i => scalarForm S (f i) (hf i))) i j) =
      (2*t-t^2) * (scalarDerivative S (f i) p (v 0) * scalarDerivative S (f j) p (v 1) -
        scalarDerivative S (f i) p (v 1) * scalarDerivative S (f j) p (v 0)) := by
  let F (i : Fin r) := scalarForm S (f i) (hf i)
  let Δ := coordinateCorrection F
  let u (k : Fin r) := f k p
  let x (k : Fin r) := scalarDerivative S (f k) p (v 0)
  let y (k : Fin r) := scalarDerivative S (f k) p (v 1)
  change formEvaluation p 2 v (exteriorDerivativeValue S 1 (t • Δ i j) +
    ∑ k, wedgeValue (t • Δ i k) (t • Δ k j)) = (2*t-t^2) * (x i * y j - y i * x j)
  rw [map_add, map_smul, map_smul, map_sum]
  have hd := coordinateCorrection_derivative F p v i j
  change formEvaluation p 2 v (exteriorDerivativeValue S 1 (Δ i j)) = _ at hd
  rw [hd, formEvaluation_wedge_one]
  simp only [smul_eq_mul]
  dsimp only [F, x, y]
  rw [d_scalarForm, d_scalarForm]
  have hw (k : Fin r) :
      formEvaluation p 2 v (wedgeValue (t • Δ i k) (t • Δ k j)) =
        t^2 * (fibreCorrectionMatrix u x i k * fibreCorrectionMatrix u y k j -
          fibreCorrectionMatrix u y i k * fibreCorrectionMatrix u x k j) := by
    rw [formEvaluation_wedge_one]
    change oneFormEvaluation p (v 0) (t • Δ i k) * oneFormEvaluation p (v 1) (t • Δ k j) -
      oneFormEvaluation p (v 1) (t • Δ i k) * oneFormEvaluation p (v 0) (t • Δ k j) = _
    simp only [map_smul, smul_eq_mul, Δ, F, coordinateCorrection_apply]
    dsimp only [u, x, y]
    ring
  simp_rw [hw]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  change t * (2 * (x i * y j - y i * x j)) +
    t^2 * (fibreCorrectionMatrix u x * fibreCorrectionMatrix u y -
      fibreCorrectionMatrix u y * fibreCorrectionMatrix u x) i j = _
  rw [show t * (2 * (x i * y j - y i * x j)) = 2*t*(x i*y j-y i*x j) by ring]
  exact fibreCurvature_linear_quadratic u x y hu (htan 0) (htan 1) t i j

end ScalarForms

section Difference

open scoped Topology
open SmoothManifolds.BundleMetricData
open _root_.Geo0702.FrameData (BundleOrientation)
open P202.Geometry.ConnectionForms
  (local_frame_representative pointDerivative_congr pointDerivative_global
    section_evaluation_surjective)

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {U : Set M} {hU : IsOpen U}

/-- The one-form of the corrected connection has the expected column
(u_i	heta_j-	heta_i u_j) in a positive orthonormal frame. -/
theorem connectionMatrix_difference
    (pairing_basis : Specs.Geo0702.Euler.AngularFibreOrientedBasis.pairingBasisType.{u})
    (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (D D₁ : Connection B) (s : Section B) (b : LocalFrame B U hU)
    (hb : isPositiveOrthonormalValue g o b)
    (hD₁ : ∀ X f z, (D₁.cov X f).val z = (D.cov X f).val z +
      correction g D s X z (f.val z))
    (p : U) (v : TangentSpace (frameDomainValue S U hU).manifold p)
    (i j : Fin r) :
    let Xp := differential (frameDomainValue S U hU).manifold S Subtype.val
      (frameDomainValue S U hU).smooth_inclusion p v
    oneFormEvaluation p v (connectionMatrixValue D₁ b i j - connectionMatrixValue D b i j) =
      fibreCorrectionMatrix ((b.basis p).repr (s.val p.val))
        ((b.basis p).repr (pointDerivative D s.val p.val Xp)) i j := by
  let O := frameDomainValue S U hU
  let w := differential O.manifold S Subtype.val O.smooth_inclusion p v
  obtain ⟨X, hX⟩ := section_evaluation_surjective (tangentBundle S) p.val w
  obtain ⟨e, he⟩ := local_frame_representative B b p
  have hej : (e j).val p.val = b.basis p j := by
    have h : (e j).val p.val = SmoothManifolds.SectionExtension.totalSection (b.section_ j) p.val :=
      Filter.Eventually.self_of_nhds
        (p := fun q : M => (e j).val q = SmoothManifolds.SectionExtension.totalSection (b.section_ j) q)
        (x := p.val) (he j)
    rw [SmoothManifolds.SectionExtension.totalSection_of_mem _ _ p.property, ← b.basis_eq] at h
    exact h
  let f := SmoothManifolds.SectionExtension.totalSection (b.section_ j)
  have hcongr (C : Connection B) :
      pointDerivative C f p.val w = (C.cov X (e j)).val p.val := by
    calc
      _ = pointDerivative C (e j).val p.val w := congrArg (fun L => L w)
        (pointDerivative_congr B C (e j).val f p.val
          ⟨e j, Filter.Eventually.of_forall (fun _ => rfl)⟩ (he j)).symm
      _ = _ := hX ▸ pointDerivative_global B C (e j) p.val X
  have hθ : pointDerivative D s.val p.val w = (D.cov X s).val p.val :=
    hX ▸ pointDerivative_global B D s p.val X
  dsimp only
  rw [map_sub (oneFormEvaluation p v)]
  change (exteriorPower.oneEquiv ℝ _ ((connectionMatrixValue D₁ b i j).val p)) v -
    (exteriorPower.oneEquiv ℝ _ ((connectionMatrixValue D b i j).val p)) v = _
  rw [_root_.Geo0702.Euler.Pfaffian.connectionMatrix_apply (B := B) g o D₁ b hb p i j v,
    _root_.Geo0702.Euler.Pfaffian.connectionMatrix_apply (B := B) g o D b hb p i j v]
  change g.form p.val (pointDerivative D₁ f p.val w) (b.basis p i) -
    g.form p.val (pointDerivative D f p.val w) (b.basis p i) =
    fibreCorrectionMatrix ((b.basis p).repr (s.val p.val))
      ((b.basis p).repr (pointDerivative D s.val p.val w)) i j
  rw [hcongr, hcongr, hD₁, hej, hθ]
  simp only [map_add, LinearMap.add_apply, add_sub_cancel_left, correction, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, fibreCorrectionMatrix, Matrix.of_apply]
  simp only [pairing_basis (g.form p.val) (b.basis p) (hb p).1]
  ring

end Difference

section LocalDerivative

open P202.Geometry.ConnectionForms
  (local_coefficients_representative pointDerivative_congr local_frame_formula)
open SmoothManifolds.FrameData (coefficients totalize totalize_of_mem)
open SmoothManifolds.SectionExtension (totalSection totalSection_of_mem)
open P202.Geometry.PullbackConnections (scalar_chain_local)
open scoped Topology

variable {n d r : ℕ} {a b : ModelKind} {M X : Type u}
  [TopologicalSpace M] [TopologicalSpace X]
  {S : SmoothManifold n a M} {Q : SmoothManifold d b X}
  {ι : Type v} {E : M → Type u} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {U : Set M} {hU : IsOpen U}

private theorem oneFormEvaluation_pullback (j : X → U)
    (hj : IsSmoothMap Q (frameDomainValue S U hU).manifold j)
    (α : smoothFormValue (frameDomainValue S U hU).manifold 1)
    (x : X) (v : TangentSpace Q x) :
    oneFormEvaluation x v (pullbackValue j hj 1 α) =
      oneFormEvaluation (j x) (differential Q _ j hj x v) α := by
  change (exteriorPower.oneEquiv ℝ (CotangentFiber Q x)
    (pullbackField Q _ j (differential Q _ j hj) α.val x)) v = _
  rw [Geo06.FormPullback.pullback_one_conditional]
  rfl

/-- If a connection matrix restricts to zero, its covariant derivative along
the restriction is the ordinary derivative of each frame coefficient. -/
theorem derivative_coefficients_of_zero_pullback (D : Connection B) (c : LocalFrame B U hU)
    (s : Section B) (j : X → U)
    (hj : IsSmoothMap Q (frameDomainValue S U hU).manifold j)
    (hzero : ∀ i k, pullbackValue j hj 1 (connectionMatrixValue D c i k) = 0)
    (x : X) (v : TangentSpace Q x) (i : Fin r) :
    let O := frameDomainValue S U hU
    let w := differential Q O.manifold j hj x v
    let W := differential O.manifold S Subtype.val O.smooth_inclusion (j x) w
    (c.basis (j x)).repr (pointDerivative D s.val (j x).val W) i =
      scalarDerivative Q (fun z => (c.basis (j z)).repr (s.val (j z).val) i) x v := by
  let O := frameDomainValue S U hU
  let q := j x
  let w := differential Q O.manifold j hj x v
  let W := differential O.manifold S Subtype.val O.smooth_inclusion q w
  let sU := restrictGlobalSection s U hU
  have hs : ∀ᶠ (y : M) in 𝓝 q.val, s.val y = totalSection (E := E) (V := U) sU.val y := by
    filter_upwards [hU.mem_nhds q.property] with y hy
    rw [totalSection_of_mem _ _ hy]
    rfl
  have hD := pointDerivative_congr B D s.val (totalSection (E := E) (V := U) sU.val) q.val
    ⟨s, Filter.Eventually.of_forall (fun _ => rfl)⟩ hs
  change (c.basis q).equivFun (pointDerivative D s.val q.val W) i = _
  change pointDerivative D s.val q.val = pointDerivative D (totalSection sU.val) q.val at hD
  rw [hD]
  erw [local_frame_formula B D c sU q W i]
  have hA (k : Fin r) : connectionForm D c q i k W = 0 := by
    have h := congrArg (oneFormEvaluation x v) (hzero i k)
    rw [map_zero, oneFormEvaluation_pullback j hj] at h
    change (exteriorPower.oneEquiv ℝ (CotangentFiber O.manifold q)
        ((exteriorPower.oneEquiv ℝ (CotangentFiber O.manifold q)).symm
          ((connectionForm D c q i k).comp _))) w = 0 at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact h
  simp only [hA, zero_mul, Finset.sum_const_zero, add_zero]
  obtain ⟨f, hf⟩ := local_coefficients_representative B c sU.val sU.property q
  let k : M → ℝ := totalize (fun y : U => coefficients c sU.val y i)
  let j₀ : X → M := Subtype.val ∘ j
  have hc : IsSmoothMap Q S j₀ :=
    SmoothManifolds.manifoldContDiff_comp (⊤ : ENat) Q.smoothStructure.val
      O.manifold.smoothStructure.val S.smoothStructure.val O.manifold.smoothStructure.property.1.1
      j Subtype.val hj O.smooth_inclusion
  have hcomp := SmoothManifolds.differential_comp Q O.manifold S j Subtype.val hj
    O.smooth_inclusion x _ _ (differential_spec Q O.manifold j hj x)
    (differential_spec O.manifold S Subtype.val O.smooth_inclusion q)
  obtain ⟨L, hL, hu⟩ := SmoothManifolds.differential_exists Q S j₀ hc x
  have hW : differential Q S j₀ hc x v = W :=
    LinearMap.congr_fun ((hu _ (differential_spec Q S j₀ hc x)).trans (hu _ hcomp).symm) v
  have hf' : SmoothManifolds.PartitionData.ScalarContDiffAt (⊤ : ENat)
      S.smoothStructure.val k q.val := by
    have h := (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp (f i).property q.val
    have hvec : SmoothManifolds.FrameData.VectorSmoothAt S.smoothStructure.val (f i).val q.val :=
      (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp h
    exact (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr (hvec.congr (hf i))
  change scalarDerivative S k q.val W = _
  have hchain := scalar_chain_local j₀ hc k x hf' v
  change scalarDerivative Q (fun z => k (j₀ z)) x v =
    scalarDerivative S k q.val (differential Q S j₀ hc x v) at hchain
  rw [← hW, ← hchain]
  apply congrArg (fun a : X → ℝ => scalarDerivative Q a x v)
  funext z
  change totalize (fun y : U => coefficients c sU.val y i) (j z).val = _
  rw [totalize_of_mem _ _ (j z).property]
  rfl

end LocalDerivative

section Restriction

open SmoothManifolds.BundleMetricData
open SmoothManifolds.PartitionData (ScalarSmooth)
open _root_.Geo0702.FrameData (BundleOrientation)

variable {n d r : ℕ} {a b : ModelKind} {M X : Type u}
  [TopologicalSpace M] [TopologicalSpace X]
  {S : SmoothManifold n a M} {Q : SmoothManifold d b X}
  {ι : Type v} {E : M → Type u} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {U : Set M} {hU : IsOpen U}

/-- The restriction of the correction to a locus where the original connection
matrix vanishes is the matrix of scalar-form coordinate products. -/
theorem pullback_connectionMatrix_difference
    (pairing_basis : Specs.Geo0702.Euler.AngularFibreOrientedBasis.pairingBasisType.{u})
    (g : SmoothFiberMetric B)
    (o : BundleOrientation B) (D D₁ : Connection B) (s : Section B) (c : LocalFrame B U hU)
    (hc : isPositiveOrthonormalValue g o c)
    (hD₁ : ∀ X f z, (D₁.cov X f).val z = (D.cov X f).val z +
      correction g D s X z (f.val z))
    (j : X → U) (hj : IsSmoothMap Q (frameDomainValue S U hU).manifold j)
    (hzero : ∀ i k, pullbackValue j hj 1 (connectionMatrixValue D c i k) = 0)
    (f : Fin r → X → ℝ)
    (hf : ∀ i, ScalarSmooth Q.smoothStructure.val (f i))
    (hcoord : ∀ i z, (c.basis (j z)).repr (s.val (j z).val) i = f i z)
    (i k : Fin r) :
    pullbackValue j hj 1 (connectionMatrixValue D₁ c i k - connectionMatrixValue D c i k) =
      coordinateCorrection (fun i => scalarForm Q (f i) (hf i)) i k := by
  apply Subtype.ext
  funext x
  apply (exteriorPower.oneEquiv ℝ (CotangentFiber Q x)).injective
  apply LinearMap.ext
  intro v
  change oneFormEvaluation (S := Q) x v _ = oneFormEvaluation (S := Q) x v _
  rw [oneFormEvaluation_pullback j hj, connectionMatrix_difference pairing_basis g o D D₁ s c hc hD₁,
    coordinateCorrection_apply]
  unfold fibreCorrectionMatrix
  simp only [Matrix.of_apply]
  rw [hcoord, hcoord]
  have hd (l : Fin r) :=
    derivative_coefficients_of_zero_pullback D c s j hj hzero x v l
  simp_rw [hd]
  have hfe (l : Fin r) : (fun z => (c.basis (j z)).repr (s.val (j z).val) l) = f l :=
    funext (hcoord l)
  rw [hfe, hfe]

end Restriction

section CurvatureRestriction
open Geo0702.Euler.PfaffianLocalAlgebra (curvature_pullback)

variable {n d r : ℕ} {a b : ModelKind} {M X : Type u}
  [TopologicalSpace M] [TopologicalSpace X]
  {S : SmoothManifold n a M} {Q : SmoothManifold d b X}

/-- Entrywise pullback of the curvature of the affine path along a locus
where the original connection matrix vanishes. -/
theorem curvature_affine_of_zero_pullback
    (j : X → M) (hj : IsSmoothMap Q S j)
    (A₀ A₁ : SquareForms S r 1) (hzero : ∀ i k, pullbackValue j hj 1 (A₀ i k) = 0)
    (Δ : SquareForms Q r 1) (hΔ : ∀ i k, pullbackValue j hj 1 (A₁ i k - A₀ i k) = Δ i k)
    (t : ℝ) (i k : Fin r) :
    pullbackValue j hj 2 (curvatureMatrixValue (affineMatrix A₀ A₁ t) i k) =
      curvatureMatrixValue (t • Δ) i k := by
  have h := curvature_pullback j hj (affineMatrix A₀ A₁ t)
  have he : (Matrix.of fun i k => pullbackValue j hj 1 (affineMatrix A₀ A₁ t i k)) =
      t • Δ := by
    apply Matrix.ext
    intro i k
    change pullbackValue j hj 1 (A₀ i k + t • (A₁ i k - A₀ i k)) = t • Δ i k
    rw [map_add, hzero, zero_add, map_smul, hΔ]
  rw [he] at h
  exact congrArg (fun A : SquareForms Q r 2 => A i k) h

end CurvatureRestriction

/-- Testing the polynomial integral against a tangent evaluation gives
the prescribed scalar coefficient once the pointwise integrand is known. -/
theorem angularCoefficient_of_integrand_evaluation
    {V : Type u} [AddCommGroup V] [Module ℝ V] {m : ℕ} (hm : 0 < m)
    {f : ℝ → V} {I : V} (hI : IsPolynomialIntegral (2*m-1) f I)
    (L : V →ₗ[ℝ] ℝ) (A : ℝ)
    (hL : ∀ t, L (f t) =
      (m : ℝ) * (((2 * Real.pi)^m)⁻¹) *
        (2 * ((2*m-1).factorial : ℝ)) / ((2 : ℝ)^m * (m.factorial : ℝ)) *
        (2*t-t^2)^(m-1) * A) :
    L I = angularCoefficient m * A := by
  have hn := normalized_firstPair_count m hm
  have hscalar :
      (m : ℝ) * (((2 * Real.pi)^m)⁻¹) *
        (2 * ((2*m-1).factorial : ℝ)) / ((2 : ℝ)^m * (m.factorial : ℝ)) =
      (((2 * Real.pi)^m)⁻¹) * (Nat.doubleFactorial (2*m-1) : ℝ) := by
    rw [← hn, div_eq_mul_inv, div_eq_mul_inv]
    ring
  simp only [polynomialIntegral_eval hI L, hL, hscalar, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, angularCoefficient]

section DeterminantSign

/-- Laplace expansion down the outward column of an adapted area matrix. -/
private theorem det_of_first_column {r : ℕ} (A : Matrix (Fin (r+1)) (Fin (r+1)) ℝ)
    (hA : ∀ i, A i 0 = if i = 0 then 1 else 0) :
    A.det = (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [hA, Fin.val_zero, pow_zero, ite_true, mul_one, one_mul,
    Fin.succAbove_zero, Fin.succ_ne_zero, ite_false, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero]

/-- A surviving Pfaffian term with its first index equal to the outward
index has the same signed determinant as the outward-first area matrix. -/
theorem signed_det_tail_of_fixed_first {r : ℕ} (A : Matrix (Fin (r+1)) (Fin (r+1)) ℝ)
    (hA : ∀ i, A i 0 = if i = 0 then 1 else 0)
    (σ : Equiv.Perm (Fin (r+1))) (hσ : σ 0 = 0) :
    (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) *
      (A.submatrix (fun i : Fin r => σ i.succ) Fin.succ).det = A.det := by
  let B := A.submatrix σ id
  have hB (i : Fin (r+1)) : B i 0 = if i = 0 then 1 else 0 := by
    change A (σ i) 0 = _
    rw [hA]
    by_cases hi : i = 0
    · subst i
      simp [hσ]
    · have hi' : σ i ≠ 0 := fun hz => hi (σ.injective (hz.trans hσ.symm))
      rw [ite_eq_right hi', ite_eq_right hi]
  have hminor := det_of_first_column B hB
  have hperm := Matrix.det_permute σ A
  change B.det = _ at hperm
  have hsign := Int.units_eq_one_or (Equiv.Perm.sign σ)
  change (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) *
    (B.submatrix Fin.succ Fin.succ).det = _
  rw [← hminor, hperm]
  rcases hsign with hs | hs <;> simp [hs]

/-- When the outward index is second in the first pair, the sign change from
the correction agrees with the sign change of that transposition. -/
theorem signed_det_tail_of_second {r : ℕ}
    (A : Matrix (Fin (r+2)) (Fin (r+2)) ℝ)
    (hA : ∀ i, A i 0 = if i = 0 then 1 else 0)
    (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 1 = 0) :
    -(↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) *
      (A.submatrix (fun i : Fin (r+1) => σ (Equiv.swap 0 1 i.succ)) Fin.succ).det =
      A.det := by
  let τ := σ * Equiv.swap 0 1
  have hτ : τ 0 = 0 := by
    change σ (Equiv.swap 0 1 0) = 0
    simpa only [Equiv.swap_apply_left] using hσ
  have h := signed_det_tail_of_fixed_first A hA τ hτ
  change (↑(↑(Equiv.Perm.sign (σ * Equiv.swap 0 1)) : ℤ) : ℝ) * _ = _ at h
  rw [map_mul, Equiv.Perm.sign_swap Fin.zero_ne_one] at h
  simpa [τ] using h

end DeterminantSign

section VerticalCurvature

open SmoothManifolds.BundleMetricData
open SmoothManifolds.PartitionData (ScalarSmooth)
open _root_.Geo0702.FrameData (BundleOrientation)

variable {n d r : ℕ} {a b : ModelKind} {M X : Type u}
  [TopologicalSpace M] [TopologicalSpace X]
  {S : SmoothManifold n a M} {Q : SmoothManifold d b X}
  {ι : Type v} {E : M → Type u} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {U : Set M} {hU : IsOpen U}

/-- On a locus where the original connection matrix is zero and the
section is unit length, the affine curvature has coefficient (2t-t²). -/
theorem pullback_affine_curvature_unit_section
    (pairing_basis : Specs.Geo0702.Euler.AngularFibreOrientedBasis.pairingBasisType.{u})
    (pairing_eq_sum : Specs.Geo0702.Euler.AngularFibreOrientedBasis.pairingEqSumType.{u})
    (derivative_unit_coordinates :
      Specs.Geo0702.Euler.AngularFibreOrientedBasis.derivativeUnitCoordinatesType.{u})
    (g : SmoothFiberMetric B)
    (o : BundleOrientation B) (D D₁ : Connection B) (s : Section B) (c : LocalFrame B U hU)
    (hc : isPositiveOrthonormalValue g o c)
    (hD₁ : ∀ X f z, (D₁.cov X f).val z = (D.cov X f).val z +
      correction g D s X z (f.val z))
    (j : X → U) (hj : IsSmoothMap Q (frameDomainValue S U hU).manifold j)
    (hzero : ∀ i k, pullbackValue j hj 1 (connectionMatrixValue D c i k) = 0)
    (f : Fin r → X → ℝ) (hf : ∀ i, SmoothOnBase Q (f i) Set.univ)
    (hcoord : ∀ i z, (c.basis (j z)).repr (s.val (j z).val) i = f i z)
    (hs : ∀ z, g.form (j z).val (s.val (j z).val) (s.val (j z).val) = 1)
    (x : X) (v : Fin 2 → TangentSpace Q x) (t : ℝ) (i k : Fin r) :
    formEvaluation x 2 v (pullbackValue j hj 2
      (curvatureMatrixValue (affineMatrix (connectionMatrixValue D c) (connectionMatrixValue D₁ c) t) i k)) =
      (2*t-t^2) * (scalarDerivative Q (f i) x (v 0) * scalarDerivative Q (f k) x (v 1) -
        scalarDerivative Q (f i) x (v 1) * scalarDerivative Q (f k) x (v 0)) := by
  have hsm (i : Fin r) : ScalarSmooth Q.smoothStructure.val (f i) :=
    fun x => (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr (hf i x (Set.mem_univ _))
  have hΔ := pullback_connectionMatrix_difference pairing_basis g o D D₁ s c hc hD₁ j hj hzero f hsm hcoord
  rw [curvature_affine_of_zero_pullback j hj _ _ hzero _ hΔ]
  have hunit (z : X) : ∑ i, f i z * f i z = 1 := by
    have h := pairing_eq_sum (g.form (j z).val) (c.basis (j z)) (hc (j z)).1
      (s.val (j z).val) (s.val (j z).val)
    simp only [hcoord, hs] at h
    exact h.symm
  exact coordinateCorrection_curvature f hsm x v (hunit x)
    (fun l => derivative_unit_coordinates f hf hunit x (v l)) t i k

end VerticalCurvature

section PairProducts

variable {G : Type u} [Monoid G]

/-- Multiplying consecutive pairs in order gives the product of the full
sequence, with no commutativity requirement. -/
theorem prod_consecutive_pairs (n : ℕ) (x : Fin (2*n) → G) :
    (List.ofFn fun j : Fin n => x ⟨2*j.val, by omega⟩ * x ⟨2*j.val+1, by omega⟩).prod =
      (List.ofFn x).prod := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let y (j : Fin (2*n)) : G := x ⟨j.val+2, by omega⟩
    have hx : (List.ofFn x).prod = (x ⟨0, by omega⟩ * x ⟨1, by omega⟩) *
        (List.ofFn y).prod := by
      change (List.ofFn (n := (2*n+1)+1) x).prod = _
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, mul_assoc]
      rfl
    rw [hx, List.ofFn_succ, List.prod_cons, ← ih y]
    congr 1

end PairProducts

section DecomposableProduct

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

theorem iota_product_of_one_and_pairs (n : ℕ) (θ : Fin (2*n+1) → V) :
    ExteriorAlgebra.ι ℝ (θ 0) *
      (List.ofFn fun j : Fin n => ExteriorAlgebra.ι ℝ (θ ⟨2*j.val+1, by omega⟩) *
        ExteriorAlgebra.ι ℝ (θ ⟨2*j.val+2, by omega⟩)).prod =
      ExteriorAlgebra.ιMulti ℝ (2*n+1) θ := by
  rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_apply]
  congr 1
  let x (i : Fin (2*n)) := ExteriorAlgebra.ι ℝ (θ i.succ)
  exact prod_consecutive_pairs n x

end DecomposableProduct

section PointwiseForms

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

private theorem exterior_one_ι (α : Fiber V 1) :
    α.val = ExteriorAlgebra.ι ℝ (exteriorPower.oneEquiv ℝ (Module.Dual ℝ V) α) := by
  let f : Fin 1 → Module.Dual ℝ V := fun _ => exteriorPower.oneEquiv ℝ (Module.Dual ℝ V) α
  have h : exteriorPower.ιMulti ℝ 1 f = α := by
    apply (exteriorPower.oneEquiv ℝ (Module.Dual ℝ V)).injective
    exact exteriorPower.oneEquiv_ιMulti (R := ℝ) f
  rw [← h]
  simp only [exteriorPower.oneEquiv_ιMulti]
  change ExteriorAlgebra.ιMulti ℝ 1 f = _
  rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]

/-- Identification of a two-form from the determinant of two covectors. -/
theorem exterior_two_eq_of_evaluation [FiniteDimensional ℝ V]
    (α : Fiber V 2) (x y : Module.Dual ℝ V) (c : ℝ)
    (h : ∀ v : Fin 2 → V, evaluate V 2 α v = c * (x (v 0) * y (v 1) - x (v 1) * y (v 0))) :
    α.val = c • (ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y) := by
  let f : Fin 2 → Module.Dual ℝ V := Fin.cases x (fun _ => y)
  have hα : α = c • exteriorPower.ιMulti ℝ 2 f := by
    apply (Geo06.ExteriorAlgebra.alternating_interpretation V 2).injective
    ext v
    change evaluate V 2 α v = evaluate V 2 (c • exteriorPower.ιMulti ℝ 2 f) v
    rw [h, map_smul]
    change _ = c * Geo06.ExteriorAlgebra.evaluate V 2 (exteriorPower.ιMulti ℝ 2 f) v
    rw [Geo06.ExteriorAlgebra.determinant_normalization, Matrix.det_fin_two]
    rfl
  rw [hα]
  change c • ExteriorAlgebra.ιMulti ℝ 2 f = _
  rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  rfl

end PointwiseForms

/-- Pull a common real scalar from each factor in an ordered exterior
product. -/
theorem prod_const_smul {A : Type u} [Ring A] [Algebra ℝ A]
    (c : ℝ) (l : List A) :
    (l.map (c • ·)).prod = c ^ l.length • l.prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, smul_mul_assoc, mul_smul_comm,
      smul_smul, pow_succ]

section PairedEvaluation

open Geo0702.Euler.PfaffianLocalAlgebra (evalForm)
open private eval_degree_cast eval_wedgeProduct from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.PfaffianLocalAlgebra

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

private theorem transgressionDegrees_sum (k : ℕ) :
    (∑ j, transgressionDegrees k j) = 2*k + 1 := by
  rw [Fin.sum_univ_succ]
  simp [transgressionDegrees, Nat.mul_comm, Nat.add_comm]

/-- Evaluation of a one-form followed by scaled pairs of covectors
has the determinant normalization and one scalar factor for each pair. -/
theorem evaluate_transgression_product (p : M) (k : ℕ) (t : ℝ)
    (v : Fin (2*k+1) → TangentSpace S p)
    (θ : Fin (2*k+1) → CotangentFiber S p)
    (α : (i : Fin (k+1)) → smoothFormValue S (transgressionDegrees k i))
    (h₀ : evalForm p 1 (α 0) = ExteriorAlgebra.ι ℝ (θ 0))
    (h₂ : ∀ j : Fin k, evalForm p 2 (α j.succ) =
      t • (ExteriorAlgebra.ι ℝ (θ ⟨2*j.val+1, by omega⟩) *
        ExteriorAlgebra.ι ℝ (θ ⟨2*j.val+2, by omega⟩))) :
    formEvaluation p (2*k+1) v
      (cast (congrArg (smoothFormValue S) (transgressionDegrees_sum k))
        (wedgeProductValue (transgressionDegrees k) α)) =
      t^k * (Matrix.of fun i j => θ i (v j)).det := by
  let W := cast (congrArg (smoothFormValue S) (transgressionDegrees_sum k))
    (wedgeProductValue (transgressionDegrees k) α)
  let F : Fiber (TangentSpace S p) (2*k+1) := t^k • exteriorPower.ιMulti ℝ _ θ
  have hW : W.val p = F := by
    apply Subtype.ext
    change evalForm p (2*k+1) W = F.val
    dsimp only [W]
    rw [eval_degree_cast p (transgressionDegrees_sum k), eval_wedgeProduct,
      List.ofFn_succ, List.prod_cons]
    change evalForm p 1 (α 0) *
      (List.ofFn fun j : Fin k => evalForm p 2 (α j.succ)).prod = _
    rw [h₀]
    let x (j : Fin k) := ExteriorAlgebra.ι ℝ (θ ⟨2*j.val+1, by omega⟩) *
      ExteriorAlgebra.ι ℝ (θ ⟨2*j.val+2, by omega⟩)
    have he : (List.ofFn fun j : Fin k => evalForm p 2 (α j.succ)) =
        (List.ofFn x).map (t • ·) := by
      rw [List.map_ofFn]
      exact congrArg List.ofFn (funext h₂)
    rw [he, prod_const_smul, List.length_ofFn, mul_smul_comm]
    change t^k • (ExteriorAlgebra.ι ℝ (θ 0) * (List.ofFn x).prod) =
      t^k • ExteriorAlgebra.ιMulti ℝ (2*k+1) θ
    rw [iota_product_of_one_and_pairs]
  change evaluate (TangentSpace S p) (2*k+1) (W.val p) v = _
  rw [hW]
  change evaluate (TangentSpace S p) (2*k+1) (t^k • exteriorPower.ιMulti ℝ _ θ) v = _
  rw [map_smul]
  change t^k * Geo06.ExteriorAlgebra.evaluate (TangentSpace S p) (2*k+1)
    (exteriorPower.ιMulti ℝ _ θ) v = _
  rw [Geo06.ExteriorAlgebra.determinant_normalization]

end PairedEvaluation

/-- After the per-term determinant computation, summing the contributing
permutations gives the factorial count. -/
theorem sum_of_firstPair {n : ℕ} (K : ℝ) (F : Equiv.Perm (Fin (n+2)) → ℝ)
    (h : ∀ σ, F σ = if σ 0 = 0 ∨ σ 1 = 0 then K else 0) :
    ∑ σ, F σ = (2 * ((n+1).factorial : ℝ)) * K := by
  classical
  simp_rw [h]
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
  have E : (Finset.univ : Finset (Equiv.Perm (Fin (n+2)))).subtype
      (fun σ => σ 0 = 0 ∨ σ 1 = 0) = Finset.univ := by
    ext x
    simp
  rw [E]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, firstPair_card, Nat.cast_mul,
    Nat.cast_ofNat]


section AdaptedPfaffian

open Geo0702.Euler.PfaffianLocalAlgebra (evalForm)
open private rowOfPair columnOfPair from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.Pfaffian
open private eval_degree_cast eval_wedgeProduct from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.PfaffianLocalAlgebra

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

private def degreeCast (S : SmoothManifold n a M) {k l : ℕ} (h : k = l) :
    smoothFormValue S k →ₗ[ℝ] smoothFormValue S l :=
  h ▸ LinearMap.id

private theorem degreeCast_apply {k l : ℕ} (h : k = l) (α : smoothFormValue S k) :
    degreeCast S h α = cast (congrArg (smoothFormValue S) h) α := by
  subst l
  rfl

private def pfaffianSlot {k : ℕ} (B : SquareForms S (2*(k+1)) 1)
    (Ω : SquareForms S (2*(k+1)) 2) (σ : Equiv.Perm (Fin (2*(k+1)))) :
    (i : Fin (k+1)) → smoothFormValue S (transgressionDegrees k i) :=
  fun i => (Fin.cases (motive := fun j => SquareForms S (2*(k+1)) (transgressionDegrees k j))
    B (fun _ => Ω) i) (σ (rowOfPair i)) (σ (columnOfPair i))

private theorem evaluated_single_term (k : ℕ) (p : M) (c : ℝ)
    (v : Fin (2*k+1) → TangentSpace S p)
    (θ : Fin (2*(k+1)) → CotangentFiber S p)
    (B : SquareForms S (2*(k+1)) 1) (Ω : SquareForms S (2*(k+1)) 2)
    (hB : ∀ i j, evalForm p 1 (B i j) =
      if i = 0 then ExteriorAlgebra.ι ℝ (θ j) else
        if j = 0 then -ExteriorAlgebra.ι ℝ (θ i) else 0)
    (hΩ : ∀ i j, evalForm p 2 (Ω i j) =
      c • (ExteriorAlgebra.ι ℝ (θ i) * ExteriorAlgebra.ι ℝ (θ j)))
    (σ : Equiv.Perm (Fin (2*(k+1)))) :
    let A : Matrix (Fin (2*k+2)) (Fin (2*k+2)) ℝ := Matrix.of fun i j =>
      Fin.cases (if i = 0 then 1 else 0) (fun l => θ i (v l)) j
    (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) *
      formEvaluation p (2*k+1) v
        (degreeCast S (transgressionDegrees_sum k)
          (wedgeProductValue (transgressionDegrees k) (pfaffianSlot B Ω σ))) =
      if σ 0 = 0 ∨ σ 1 = 0 then c^k * A.det else 0 := by
  let A : Matrix (Fin (2*k+2)) (Fin (2*k+2)) ℝ := Matrix.of fun i j =>
    Fin.cases (if i = 0 then 1 else 0) (fun l => θ i (v l)) j
  let α := pfaffianSlot B Ω σ
  have hcol (i : Fin (2*k+2)) : A i 0 = if i = 0 then 1 else 0 := rfl
  have h₀ : evalForm p 1 (α 0) =
      if σ 0 = 0 then ExteriorAlgebra.ι ℝ (θ (σ 1)) else
        if σ 1 = 0 then -ExteriorAlgebra.ι ℝ (θ (σ 0)) else 0 := by
    change evalForm p 1 (B (σ 0) (σ 1)) = _
    exact hB _ _
  have h₂ (j : Fin k) : evalForm p 2 (α j.succ) =
      c • (ExteriorAlgebra.ι ℝ (θ (σ ⟨2*j.val+2, by omega⟩)) *
        ExteriorAlgebra.ι ℝ (θ (σ ⟨2*j.val+3, by omega⟩))) := by
    change evalForm p 2 (Ω (σ ⟨2*j.val+2, by omega⟩) (σ ⟨2*j.val+3, by omega⟩)) = _
    exact hΩ _ _
  change _ = if σ 0 = 0 ∨ σ 1 = 0 then c^k * A.det else 0
  rw [degreeCast_apply]
  by_cases hσ : σ 0 = 0
  · rw [ite_eq_left (Or.inl hσ)]
    let η : Fin (2*k+1) → CotangentFiber S p := fun j => θ (σ j.succ)
    have hfirst : evalForm p 1 (α 0) = ExteriorAlgebra.ι ℝ (η 0) := by
      rw [h₀, ite_eq_left hσ]
      rfl
    rw [evaluate_transgression_product p k c v η α hfirst h₂]
    have hd := signed_det_tail_of_fixed_first A hcol σ hσ
    change (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) * (Matrix.of fun i j => η i (v j)).det = _ at hd
    rw [mul_left_comm, hd]
  · by_cases hσ' : σ 1 = 0
    · rw [ite_eq_left (Or.inr hσ')]
      let η : Fin (2*k+1) → CotangentFiber S p :=
        fun j => θ (σ (Equiv.swap 0 1 j.succ))
      let η' := Function.update η 0 (-η 0)
      have hfirst : evalForm p 1 (α 0) = ExteriorAlgebra.ι ℝ (η' 0) := by
        simp only [h₀, hσ, hσ', ite_false, ite_true, η', Function.update_self, map_neg]
        change -(ExteriorAlgebra.ι ℝ) (θ (σ 0)) =
          -(ExteriorAlgebra.ι ℝ) (θ (σ (Equiv.swap 0 1 1)))
        rw [Equiv.swap_apply_right]
      have htail (j : Fin k) : evalForm p 2 (α j.succ) =
          c • (ExteriorAlgebra.ι ℝ (η' ⟨2*j.val+1, by omega⟩) *
            ExteriorAlgebra.ι ℝ (η' ⟨2*j.val+2, by omega⟩)) := by
        rw [h₂]
        have hj₁ : (⟨2*j.val+1, by omega⟩ : Fin (2*k+1)) ≠ 0 :=
          fun h => by have := congrArg Fin.val h; simp at this
        have hj₂ : (⟨2*j.val+2, by omega⟩ : Fin (2*k+1)) ≠ 0 :=
          fun h => by have := congrArg Fin.val h; simp at this
        rw [show η' _ = η ⟨2*j.val+1, by omega⟩ from Function.update_of_ne hj₁ _ _,
          show η' _ = η ⟨2*j.val+2, by omega⟩ from Function.update_of_ne hj₂ _ _]
        unfold η
        congr 4
      rw [evaluate_transgression_product p k c v η' α hfirst htail]
      let C : Matrix (Fin (2*k+1)) (Fin (2*k+1)) ℝ := Matrix.of fun i j => η i (v j)
      have hC : (Matrix.of fun i j => η' i (v j)) = C.updateRow 0 ((-1 : ℝ) • C 0) := by
        apply Matrix.ext
        intro i j
        by_cases hi : i = 0
        · subst i
          simp [η', C]
        · simp [η', C, Matrix.updateRow_ne, hi]
      rw [hC, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, neg_one_mul]
      have hd := signed_det_tail_of_second A hcol σ hσ'
      change -(↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) * C.det = _ at hd
      rw [mul_left_comm, mul_neg, ← neg_mul, hd]
    · rw [ite_eq_right (not_or.mpr ⟨hσ, hσ'⟩)]
      let W := cast (congrArg (smoothFormValue S) (transgressionDegrees_sum k))
        (wedgeProductValue (transgressionDegrees k) α)
      have hW : W.val p = 0 := by
        apply Subtype.ext
        change evalForm p (2*k+1) W = 0
        dsimp only [W]
        rw [eval_degree_cast p (transgressionDegrees_sum k), eval_wedgeProduct,
          List.ofFn_succ, List.prod_cons]
        change evalForm p 1 (α 0) * _ = 0
        rw [h₀, ite_eq_right hσ, ite_eq_right hσ', zero_mul]
      change _ * evaluate (TangentSpace S p) (2*k+1) (W.val p) v = 0
      rw [hW, map_zero, zero_apply, mul_zero]

/-- Pointwise angular integrand in a positive frame adapted to the unit
section at the evaluation point. -/
theorem evaluate_angularIntegrand_adapted (k : ℕ) (p : M) (c : ℝ)
    (v : Fin (2*k+1) → TangentSpace S p)
    (θ : Fin (2*(k+1)) → CotangentFiber S p)
    (B : SquareForms S (2*(k+1)) 1) (Ω : SquareForms S (2*(k+1)) 2)
    (hB : ∀ i j, evalForm p 1 (B i j) =
      if i = 0 then ExteriorAlgebra.ι ℝ (θ j) else
        if j = 0 then -ExteriorAlgebra.ι ℝ (θ i) else 0)
    (hΩ : ∀ i j, evalForm p 2 (Ω i j) =
      c • (ExteriorAlgebra.ι ℝ (θ i) * ExteriorAlgebra.ι ℝ (θ j))) :
    let A : Matrix (Fin (2*k+2)) (Fin (2*k+2)) ℝ := Matrix.of fun i j =>
      Fin.cases (if i = 0 then 1 else 0) (fun l => θ i (v l)) j
    formEvaluation p (2*k+1) v (angularIntegrand (Nat.succ_pos k) B Ω) =
      (↑(k+1) : ℝ) * (((2 * Real.pi)^(k+1))⁻¹) *
        (2 * ((2*k+1).factorial : ℝ)) / ((2 : ℝ)^(k+1) * ((k+1).factorial : ℝ)) *
        c^k * A.det := by
  let A : Matrix (Fin (2*k+2)) (Fin (2*k+2)) ℝ := Matrix.of fun i j =>
    Fin.cases (if i = 0 then 1 else 0) (fun l => θ i (v l)) j
  let d := transgressionDegrees k
  let L := formEvaluation p (2*k+1) v
  let C := degreeCast S (transgressionDegrees_sum k)
  let F (σ : Equiv.Perm (Fin (2*(k+1)))) := (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) *
    L (C (wedgeProductValue d (pfaffianSlot B Ω σ)))
  have hsum : ∑ σ, F σ = (2 * ((2*k+1).factorial : ℝ)) * (c^k * A.det) :=
    sum_of_firstPair _ F (evaluated_single_term k p c v θ B Ω hB hΩ)
  let a : ℝ := (↑(k+1) : ℝ) * (((2 * Real.pi)^(k+1))⁻¹)
  let b : ℝ := ((2 : ℝ)^(k+1) * ((k+1).factorial : ℝ))⁻¹
  change L (angularIntegrand (Nat.succ_pos k) B Ω) =
    a * (2 * ((2*k+1).factorial : ℝ)) * b * c^k * A.det
  have he : angularIntegrand (Nat.succ_pos k) B Ω =
      a • C (b • ∑ σ, (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) •
        wedgeProductValue d (pfaffianSlot B Ω σ)) := by
    dsimp only [C]
    rw [degreeCast_apply]
    rfl
  rw [he]
  simp only [map_smul, map_sum, smul_eq_mul]
  change a * (b * ∑ σ, F σ) = _
  rw [hsum]
  ring


end AdaptedPfaffian

section LocalArea

open SmoothManifolds.BundleMetricData
open SmoothManifolds.PartitionData (ScalarSmooth)
open _root_.Geo0702.FrameData (BundleOrientation)
open Geo0702.Euler.PfaffianLocalAlgebra (evalForm polarizedPullback)
open private pullback_cast from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.PfaffianLocalAlgebra

variable {n d k : ℕ} {a b : ModelKind} {M X : Type u}
  [TopologicalSpace M] [TopologicalSpace X]
  {S : SmoothManifold n a M} {Q : SmoothManifold d b X}
  {ι : Type v} {E : M → Type u} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*(k+1))) E)]
  {B : SmoothVectorBundle S (2*(k+1)) ι E} {U : Set M} {hU : IsOpen U}

private theorem pullback_angularIntegrand_succ
    (j : X → U) (hj : IsSmoothMap Q (frameDomainValue S U hU).manifold j)
    (A : SquareForms (frameDomainValue S U hU).manifold (2*(k+1)) 1)
    (Ω : SquareForms (frameDomainValue S U hU).manifold (2*(k+1)) 2) :
    pullbackValue j hj (2*k+1) (angularIntegrand (Nat.succ_pos k) A Ω) =
      angularIntegrand (Nat.succ_pos k)
        (Matrix.of fun i l => pullbackValue j hj 1 (A i l))
        (Matrix.of fun i l => pullbackValue j hj 2 (Ω i l)) := by
  have h := transgressionDegrees_sum k
  simp only [angularIntegrand, transgressionIntegrand, map_smul]
  rw [pullback_cast j hj h, polarizedPullback j hj (transgressionDegrees k)]
  rfl

private theorem evaluate_oneForm (p : M) (w : TangentSpace S p)
    (α : smoothFormValue S 1) :
    formEvaluation p 1 (fun _ => w) α = oneFormEvaluation p w α := by
  let θ := exteriorPower.oneEquiv ℝ (CotangentFiber S p) (α.val p)
  have he : α.val p = exteriorPower.ιMulti ℝ 1 (fun _ => θ) := by
    apply (exteriorPower.oneEquiv ℝ (CotangentFiber S p)).injective
    simp [θ]
  change Geo06.ExteriorAlgebra.evaluate _ _ (α.val p) (fun _ => w) = _
  rw [he, Geo06.ExteriorAlgebra.determinant_normalization, Matrix.det_fin_one]
  rfl

set_option maxHeartbeats 3500000 in
/-- Test the local polynomial integral along an adapted unit section on a locus
where the original connection matrix vanishes. -/
theorem evaluate_local_angular_integral
    (pairing_basis : Specs.Geo0702.Euler.AngularFibreOrientedBasis.pairingBasisType.{u})
    (pairing_eq_sum : Specs.Geo0702.Euler.AngularFibreOrientedBasis.pairingEqSumType.{u})
    (derivative_unit_coordinates :
      Specs.Geo0702.Euler.AngularFibreOrientedBasis.derivativeUnitCoordinatesType.{u})
    (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (D D₁ : Connection B) (s : Section B) (c : LocalFrame B U hU)
    (hc : isPositiveOrthonormalValue g o c)
    (hD₁ : ∀ X f z, (D₁.cov X f).val z = (D.cov X f).val z +
      correction g D s X z (f.val z))
    (j : X → U) (hj : IsSmoothMap Q (frameDomainValue S U hU).manifold j)
    (hzero : ∀ i l, pullbackValue j hj 1 (connectionMatrixValue D c i l) = 0)
    (f : Fin (2*(k+1)) → X → ℝ) (hf : ∀ i, SmoothOnBase Q (f i) Set.univ)
    (hcoord : ∀ i z, (c.basis (j z)).repr (s.val (j z).val) i = f i z)
    (hs : ∀ z, g.form (j z).val (s.val (j z).val) (s.val (j z).val) = 1)
    (x : X) (v : Fin (2*k+1) → TangentSpace Q x)
    (hx : ∀ i, f i x = if i = 0 then 1 else 0)
    (I : smoothFormValue (frameDomainValue S U hU).manifold (2*k+1))
    (hI : IsPolynomialIntegral (2*k+1) (fun t =>
      let A₀ := connectionMatrixValue D c
      let A₁ := connectionMatrixValue D₁ c
      angularIntegrand (Nat.succ_pos k) (A₁ - A₀) (curvatureMatrixValue (affineMatrix A₀ A₁ t))) I) :
    let A : Matrix (Fin (2*k+2)) (Fin (2*k+2)) ℝ := Matrix.of fun i j =>
      Fin.cases (f i x) (fun l => scalarDerivative Q (f i) x (v l)) j
    formEvaluation x (2*k+1) v (pullbackValue j hj (2*k+1) I) = angularCoefficient (k+1) * A.det := by
  let A₀ := connectionMatrixValue D c
  let A₁ := connectionMatrixValue D₁ c
  have hf' (i : Fin (2*(k+1))) : ScalarSmooth Q.smoothStructure.val (f i) :=
    fun x => (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr (hf i x (Set.mem_univ _))
  let θ := fun i => scalarDerivative Q (f i) x
  let A : Matrix (Fin (2*k+2)) (Fin (2*k+2)) ℝ := Matrix.of fun i j =>
    Fin.cases (if i = 0 then 1 else 0) (fun l => θ i (v l)) j
  have hunit (z : X) : ∑ i, f i z * f i z = 1 := by
    have h := pairing_eq_sum (g.form (j z).val) (c.basis (j z)) (hc (j z)).1
      (s.val (j z).val) (s.val (j z).val)
    simp only [hcoord, hs] at h
    exact h.symm
  have hθ₀ : θ 0 = 0 := by
    apply LinearMap.ext
    intro w
    have h := derivative_unit_coordinates f hf hunit x w
    simp only [hx, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h
  let L := (formEvaluation x (2*k+1) v).comp (pullbackValue j hj (2*k+1))
  change L I = angularCoefficient (k+1) * _
  have hA : (Matrix.of fun (i j : Fin (2*k+2)) =>
      Fin.cases (f i x) (fun l => θ i (v l)) j) = A := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, hx, A]
  rw [hA]
  let path (t : ℝ) : smoothFormValue (frameDomainValue S U hU).manifold (2*k+1) :=
    angularIntegrand (Nat.succ_pos k) (A₁ - A₀) (curvatureMatrixValue (affineMatrix A₀ A₁ t))
  have hpath : IsPolynomialIntegral (2*(k+1)-1) path I := hI
  refine angularCoefficient_of_integrand_evaluation
    (V := smoothFormValue (frameDomainValue S U hU).manifold (2*k+1))
    (f := path) (I := I) (Nat.succ_pos k) hpath L A.det ?_
  intro t
  let Δ : SquareForms Q (2*(k+1)) 1 :=
    Matrix.of fun i l => pullbackValue j hj 1 ((A₁ - A₀) i l)
  let Ω : SquareForms Q (2*(k+1)) 2 := Matrix.of fun i l =>
    pullbackValue j hj 2 (curvatureMatrixValue (affineMatrix A₀ A₁ t) i l)
  change formEvaluation x (2*k+1) v (pullbackValue j hj (2*k+1)
    (angularIntegrand (Nat.succ_pos k) (A₁ - A₀) (curvatureMatrixValue (affineMatrix A₀ A₁ t)))) = _
  rw [pullback_angularIntegrand_succ]
  change formEvaluation x (2*k+1) v (angularIntegrand (Nat.succ_pos k) Δ Ω) = _
  have hΔ (i l : Fin (2*(k+1))) : evalForm x 1 (Δ i l) =
      if i = 0 then ExteriorAlgebra.ι ℝ (θ l) else
        if l = 0 then -ExteriorAlgebra.ι ℝ (θ i) else 0 := by
    change ((Δ i l).val x).val = _
    rw [exterior_one_ι (V := TangentSpace Q x) ((Δ i l).val x)]
    have hθ (w : TangentSpace Q x) :
        oneFormEvaluation x w (Δ i l) = f i x * θ l w - θ i w * f l x := by
      change oneFormEvaluation x w (pullbackValue j hj 1 (A₁ i l - A₀ i l)) = _
      rw [pullback_connectionMatrix_difference pairing_basis g o D D₁ s c hc hD₁ j hj hzero f hf' hcoord,
        coordinateCorrection_apply]
      rfl
    by_cases hi : i = 0
    · subst i
      rw [ite_eq_left rfl]
      congr 1
      apply LinearMap.ext
      intro w
      change oneFormEvaluation x w (Δ 0 l) = θ l w
      rw [hθ]
      simp [hx, hθ₀]
    · rw [ite_eq_right hi]
      by_cases hl : l = 0
      · subst l
        rw [ite_eq_left rfl, ← map_neg]
        congr 1
        apply LinearMap.ext
        intro w
        change oneFormEvaluation x w (Δ i 0) = -θ i w
        rw [hθ]
        simp [hx, hi, hθ₀]
      · rw [ite_eq_right hl, ← map_zero (ExteriorAlgebra.ι ℝ)]
        congr 1
        apply LinearMap.ext
        intro w
        change oneFormEvaluation x w (Δ i l) = 0
        rw [hθ]
        simp [hx, hi, hl]
  have hΩ (i l : Fin (2*(k+1))) : evalForm x 2 (Ω i l) =
      (2*t-t^2) • (ExteriorAlgebra.ι ℝ (θ i) * ExteriorAlgebra.ι ℝ (θ l)) := by
    obtain ⟨b, hb, hbx⟩ := Q.smoothStructure.property.1.1 x
    let E := (cotangentValue Q).tangent.fiberCoordinates.equiv b hb x hbx
    let _ : FiniteDimensional ℝ (TangentSpace Q x) :=
      FiniteDimensional.of_injective (V₂ := Euclidean d) E.toLinearMap E.injective
    change ((Ω i l).val x).val = _
    apply exterior_two_eq_of_evaluation (V := TangentSpace Q x) ((Ω i l).val x)
    intro w
    exact pullback_affine_curvature_unit_section pairing_basis pairing_eq_sum
      derivative_unit_coordinates g o D D₁ s c hc hD₁ j hj hzero
      f hf hcoord hs x w t i l
  exact evaluate_angularIntegrand_adapted k x (2*t-t^2) v θ Δ Ω hΔ hΩ

end LocalArea

open Specs.Geo0702.Euler.AngularFibreOrientedBasis
open Specs.Geo0702.Euler.AngularFibreFrameRestriction

set_option maxHeartbeats 6500000 in
set_option linter.style.haveILetI false in
/-- On the given unit fibre, the restricted connection is flat in the base
frame. Its tautological correction gives the vertical curvature and the
outward area at each point adapted to that frame. -/
theorem angularFibreFrameRestriction_conditional
    (pairing_basis : pairingBasisType.{u})
    (pairing_eq_sum : pairingEqSumType.{u})
    (derivative_unit_coordinates : derivativeUnitCoordinatesType.{u}) :
    angularFibreFrameRestrictionType.{u,v} := by
  intro n m
  cases m with
  | zero =>
    intro a M topM S ι E addE modE topE B hm
    exact (Nat.not_lt_zero _ hm).elim
  | succ k =>
    intro a M topM S ι E addE modE topE B hm g o C hU T π hp P D
    letI := P.space.topology
    intro g' o' s D₁ Ψ hg _ho hs hD₁ hΨ p
    letI := fibreTopology (r := 2*(k+1)) (E := E) p
    intro Q hi e _he _heo hf
    intro W hW hpW b hb U hV c T_U j hj hc _hce first A₀ A₁ x hx
    classical
    have hzero : ∀ i l, pullbackValue j hj 1 (connectionMatrixValue D c i l) = 0 :=
      pullback_connectionMatrix_of_constant (Q := Q) hp C b ⟨p, hpW⟩
        j hj (fun _ => rfl)
    have hsection (z : UnitFibre g p) : s.val (j z).val = z.val := by
      rw [hs]
      change (Real.sqrt (g.form p z.val z.val))⁻¹ • z.val = z.val
      rw [z.property, Real.sqrt_one, inv_one, one_smul]
    have hcoord (i : Fin (2*(k+1))) (z : UnitFibre g p) :
        (c.basis (j z)).repr (s.val (j z).val) i = unitCoordinate e i z := by
      have heq : c.basis (j z) = e := hb
      rw [hsection, heq] <;> rfl
    have hunit (z : UnitFibre g p) :
        g'.form (j z).val (s.val (j z).val) (s.val (j z).val) = 1 := by
      rw [hg, hsection]
      exact z.property
    have hsm (i : Fin (2*(k+1))) :
        SmoothManifolds.PartitionData.ScalarSmooth Q.smoothStructure.val (unitCoordinate e i) :=
      fun z => (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr (hf i z (Set.mem_univ z))
    have hxcoord (i : Fin (2*(k+1))) : unitCoordinate e i x = if i = 0 then 1 else 0 := by
      change x.val = e 0 at hx
      simp [unitCoordinate, hx, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi' w
      change formEvaluation x 1 (fun _ => w)
        (pullbackValue j hj 1 (connectionMatrixValue D₁ c first i -
          connectionMatrixValue D c first i)) = _
      rw [evaluate_oneForm,
        pullback_connectionMatrix_difference pairing_basis g' o' D D₁ s c hc hD₁
          j hj hzero (unitCoordinate e) hsm hcoord,
        coordinateCorrection_apply]
      change fibreCorrectionMatrix (fun i => unitCoordinate e i x)
        (fun i => scalarDerivative Q (unitCoordinate e i) x w) first i = _
      have hi0 : i ≠ 0 := hi'
      change fibreCorrectionMatrix (fun i => unitCoordinate e i x) _ 0 i = _
      simp [fibreCorrectionMatrix, hxcoord, hi0]
    · intro t i l _ _ V
      exact pullback_affine_curvature_unit_section pairing_basis pairing_eq_sum
        derivative_unit_coordinates g' o' D D₁ s c hc hD₁ j hj hzero
        (unitCoordinate e) hf hcoord hunit x V t i l
    · intro V
      let O := frameDomainValue T U hV
      let I := pullbackValue Subtype.val O.smooth_inclusion (2*(k+1)-1) Ψ
      have hI := hΨ U hV c hc
      have hcomp : IsSmoothMap Q T ((Subtype.val : U → _) ∘ j) := hi
      have heq := pullback_comp_equality j Subtype.val hj O.smooth_inclusion hcomp (2*(k+1)-1) Ψ
      change pullbackValue j hj (2*(k+1)-1) I =
        pullbackValue (fibreInclusion g p) hi (2*(k+1)-1) Ψ at heq
      rw [← heq]
      have harea := evaluate_local_angular_integral pairing_basis pairing_eq_sum
        derivative_unit_coordinates (k := k) g' o' D D₁ s c hc hD₁ j hj hzero
        (unitCoordinate e) hf hcoord hunit x V hxcoord I hI
      simp only [sphericalArea, Fin.cast_refl, id_eq]
      exact harea

end Geo0702.Euler.AngularFibreFrameRestriction

universe v8_closure_e8da31e16232c696_u0 v8_closure_e8da31e16232c696_u1
theorem _root_.«Geo0702».«Euler».«AngularFibreFrameRestriction».«angularFibreFrameRestriction» : _root_.«Specs».«Geo0702».«Euler».«AngularFibreFrameRestriction».«angularFibreFrameRestrictionType».{v8_closure_e8da31e16232c696_u0, v8_closure_e8da31e16232c696_u1} :=
  @_root_.«Geo0702».«Euler».«AngularFibreFrameRestriction».«angularFibreFrameRestriction_conditional».{v8_closure_e8da31e16232c696_u0, v8_closure_e8da31e16232c696_u1} (@_root_.«Geo0702».«Euler».«AngularFibreOrientedBasis».«pairing_basis».{v8_closure_e8da31e16232c696_u0}) (@_root_.«Geo0702».«Euler».«AngularFibreOrientedBasis».«pairing_eq_sum».{v8_closure_e8da31e16232c696_u0}) (@_root_.«Geo0702».«Euler».«AngularFibreOrientedBasis».«derivative_unit_coordinates».{v8_closure_e8da31e16232c696_u0})
