import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.PfaffianLocalAlgebra
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMaurer
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFormRules
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BInvariantRules
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BInvariant
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace JointTopology.Bundles.InvariantRules
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus
open InvariantData FormData FormRules
noncomputable section
universe u
set_option maxHeartbeats 1000000
variable {n d k l r : ℕ} {G M : Type u} [TopologicalSpace G] [Group G]
  [TopologicalSpace M] {L : Manifold d .euclidean G} {H : LieStructure L}
  {S : Manifold n .euclidean M}

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Tens" k => MultilinearMap ℝ (fun _ : Fin k => E) ℝ

private theorem tensorContinuous (T : Tens k) : Continuous T := by
  induction k with
  | zero =>
    have h : ⇑T = fun _ => T 0 := funext fun v => congrArg T (Subsingleton.elim v 0)
    rw [h]
    exact continuous_const
  | succ k ih =>
    let f : E →ₗ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ :=
      { toFun := fun x => ⟨T.curryLeft x, ih _⟩
        map_add' := by intros; apply ContinuousMultilinearMap.toMultilinearMap_injective; exact map_add T.curryLeft _ _
        map_smul' := by intros; apply ContinuousMultilinearMap.toMultilinearMap_injective; exact map_smul T.curryLeft _ _ }
    let U : ContinuousMultilinearMap ℝ (fun _ : Fin (k+1) => E) ℝ :=
      f.toContinuousLinearMap.uncurryLeft
    have h : ⇑T = ⇑U := by
      funext v
      change T v = T (Fin.cons (v 0) (Fin.tail v))
      rw [Fin.cons_self_tail]
    rw [h]
    exact U.cont

-- Each of the k+1 derivative terms is the same by symmetry.
private theorem diagonalStep (T : Tens (k+1))
    (sym : ∀ (σ : Equiv.Perm (Fin (k+1))) v, T (v ∘ σ) = T v) (x y : E) :
    fderiv ℝ (fun z : E => T (fun _ => z)) x y =
      ((k+1 : ℕ) : ℝ) * T.curryLeft y (fun _ => x) := by
  let U : ContinuousMultilinearMap ℝ (fun _ : Fin (k+1) => E) ℝ := ⟨T, tensorContinuous T⟩
  let D : E →L[ℝ] (Fin (k+1) → E) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E
  have h := (U.hasFDerivAt (D x)).comp x (D.hasFDerivAt)
  change fderiv ℝ (U ∘ D) x y = _
  rw [h.fderiv, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply]
  have e (i : Fin (k+1)) : U (Function.update (D x) i (D y i)) = T.curryLeft y (fun _ => x) := by
    rw [MultilinearMap.curryLeft_apply, ← sym (Equiv.swap i 0)]
    apply congrArg T
    funext j
    change Function.update (fun _ => x) i y j =
      Fin.cons (α := fun _ => E) y (fun _ => x) (Equiv.swap i 0 j)
    by_cases hj : j = i
    · simp [hj]
    · have nz : Equiv.swap i 0 j ≠ 0 := by simpa using (Equiv.swap i 0).injective.ne hj
      rw [Function.update_of_ne hj]
      generalize Equiv.swap i 0 j = a at *
      cases a using Fin.cases <;> simp_all
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem symmetricExt (T U : Tens k)
    (hT : ∀ (σ : Equiv.Perm (Fin k)) v, T (v ∘ σ) = T v)
    (hU : ∀ (σ : Equiv.Perm (Fin k)) v, U (v ∘ σ) = U v)
    (diag : ∀ x, T (fun _ => x) = U (fun _ => x)) : T = U := by
  induction k with
  | zero =>
    ext v
    rw [show v = fun _ => (0 : E) from Subsingleton.elim _ _]
    exact diag 0
  | succ k ih =>
    have tailSym (A : Tens (k+1)) (hA : ∀ (σ : Equiv.Perm (Fin (k+1))) v, A (v ∘ σ) = A v)
        (y : E) (σ : Equiv.Perm (Fin k)) (v : Fin k → E) :
        A.curryLeft y (v ∘ σ) = A.curryLeft y v := by
      let τ := (finSuccEquiv k).trans ((Equiv.optionCongr σ).trans (finSuccEquiv k).symm)
      rw [MultilinearMap.curryLeft_apply, MultilinearMap.curryLeft_apply, ← hA τ (Fin.cons y v)]
      apply congrArg A
      funext i
      cases i using Fin.cases <;> simp [τ]
    have eq (y : E) : T.curryLeft y = U.curryLeft y := by
      apply ih _ _ (tailSym T hT y) (tailSym U hU y)
      intro x
      apply mul_left_cancel₀ (show ((k+1 : ℕ) : ℝ) ≠ 0 by positivity)
      rw [← diagonalStep T hT, ← diagonalStep U hU, funext diag]
    exact (multilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) ℝ).injective (LinearMap.ext eq)
end

private theorem tensorExt (T U : Tensor L k)
    (hT : ∀ (σ : Equiv.Perm (Fin k)) v, T (v ∘ σ) = T v)
    (hU : ∀ (σ : Equiv.Perm (Fin k)) v, U (v ∘ σ) = U v)
    (diag : ∀ x, T (fun _ => x) = U (fun _ => x)) : T = U := by
  let e := (principalLieCoordinates L).symm
  have eq := symmetricExt (T.compLinearMap fun _ => e.toLinearMap)
    (U.compLinearMap fun _ => e.toLinearMap) (fun σ v => hT σ (e ∘ v))
    (fun σ v => hU σ (e ∘ v)) (fun x => diag (e x))
  ext v
  have h := DFunLike.congr_fun eq (e.symm ∘ v)
  simpa [MultilinearMap.compLinearMap_apply] using h

theorem polarizationRule : polarizationType.{u} := by
  intro d k G _ _ L H Q
  have hd := BInvariant.polarization_diagonal Q
  have hs := BInvariant.polarization_symmetric Q
  refine ⟨hd, hs, fun T ht sym => tensorExt T _ sym hs (fun x => (ht x).trans (hd x).symm), ?_⟩
  intro g v
  let A := Ad L H g
  have eq := tensorExt ((polarization Q).compLinearMap fun _ => A) (polarization Q)
    (fun σ w => hs σ (A ∘ w)) hs (fun x =>
      (hd (A x)).trans ((Q.property.2 g x).trans (hd x).symm))
  exact DFunLike.congr_fun eq v

open scoped Manifold ContDiff
open SmoothManifolds.ModelData
open private castTangent smooth_conjugation from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal

private theorem adComparison (H : LieStructure L) (g : G) :
    Ad L H g = principalAdjoint H g := by
  have castEq {x y : G} (h : x = y)
      (D : LieFiber L →ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace L x) :
      Eq.rec (motive := fun z _ => LieFiber L →ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace L z)
        D h = (castTangent (T := L) h).comp D := by cases h; rfl
  unfold Ad principalAdjoint
  dsimp only
  rw [castEq]
  exact congrArg _ ((SmoothManifolds.differential_exists L L _ (conjugation_smooth L H g) 1).unique
    (Classical.choose_spec (SmoothManifolds.differential_exists L L _ (conjugation_smooth L H g) 1).exists)
    (SmoothManifolds.differential_spec _ _ _ (smooth_conjugation H g) _))

private theorem differentiateAction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E G]
    (T : MultilinearMap ℝ (fun _ : Fin k => E) ℝ) (v : Fin k → E)
    (A : G → (E →L[ℝ] E)) (hA : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) A 1)
    (idA : A 1 = ContinuousLinearMap.id ℝ E)
    (inv : ∀ g, T (fun i => A g (v i)) = T v) (Y : E) :
    ∑ i, T (Function.update v i
      ((show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) A 1 Y) (v i))) = 0 := by
  let U : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ := ⟨T, tensorContinuous T⟩
  let D : (E →L[ℝ] E) →L[ℝ] (Fin k → E) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ E (v i)
  have h := ((U.hasFDerivAt (D (A 1))).comp (A 1) D.hasFDerivAt).hasMFDerivAt.comp
    (1 : G) hA.hasMFDerivAt
  have hc : (U ∘ D) ∘ A = fun _ => T v := funext inv
  have eq := h.mfderiv
  rw [hc, mfderiv_const] at eq
  have e := DFunLike.congr_fun eq.symm Y
  have hv : D (A 1) = v := by rw [idA]; rfl
  rw [hv] at e
  change U.linearDeriv v (D (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) A 1 Y)) = 0 at e
  rw [ContinuousMultilinearMap.linearDeriv_apply] at e
  exact e

set_option backward.isDefEq.respectTransparency false in
private theorem valDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [ChartedSpace E G] (A : G →* (E →L[ℝ] E)ˣ)
    (hA : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞ A) (Y : E) :
    (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) (fun g => (A g : E →L[ℝ] E)) 1 Y) =
    (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) A 1 Y) := by
  let R := E →L[ℝ] E
  let J := 𝓘(ℝ, R)
  have hv := (Units.contMDiff_val (𝕜 := ℝ) (R := R) (n := ∞)).mdifferentiableAt
    (x := (1 : Rˣ)) (by simp)
  have hd : (show R →L[ℝ] R from mfderiv J J (Units.val : Rˣ → R) (1 : Rˣ)) =
      ContinuousLinearMap.id ℝ R := by
    change (show R →L[ℝ] R from mfderiv J J (extChartAt J (1 : Rˣ)) (1 : Rˣ)) = _
    exact mfderiv_extChartAt_self
  refine (mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, E)) (I' := J) (I'' := J) (1 : G)
    hv (hA.mdifferentiableAt (by simp)) A.map_one Y).trans ?_
  exact DFunLike.congr_fun hd _
theorem infinitesimalRule : infinitesimalType.{u} := by
  intro d k G _ _ L H Q Y v
  let E := Euclidean d
  let : CompleteSpace (Euclidean d) := FiniteDimensional.complete ℝ _
  let a := ContinuousLinearEquiv.refl ℝ (Euclidean d)
  obtain ⟨hT,hC,c,hM,hG,ha,_⟩ := BLieAtlas.fromGenome a L H
  obtain ⟨K,hK,_⟩ := BLieAtlas.fibers a L ha
  obtain ⟨A,hA,hval,hder⟩ := (BMaurer.groupTheorem H a K ha hK).2.2.2.2
  let e : Euclidean d ≃ₗ[ℝ] PrincipalLieAlgebra L := K 1
  let w := e.symm ∘ v
  let T := (polarization Q).compLinearMap fun _ => e.toLinearMap
  have inv (g : G) : T (fun i => (A g : E →L[ℝ] E) (w i)) = T w := by
    have ht (i) : e ((A g : E →L[ℝ] E) (w i)) = Ad L H g (e (w i)) := by
      rw [adComparison]; exact hval g _
    exact (congrArg (polarization Q) (funext ht)).trans ((polarizationRule Q).2.2.2 g (e ∘ w))
  have h := differentiateAction T w (fun g => (A g : E →L[ℝ] E))
    (((Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).comp hA).mdifferentiableAt (by simp)) (by rw [map_one]; rfl) inv (e.symm Y)
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro i _
  apply congrArg (polarization Q)
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self, LinearEquiv.coe_coe]
    refine Eq.trans ?_ (congrArg (fun f : E →L[ℝ] E => e (f (w i))) (valDerivative A hA (e.symm Y))).symm
    exact (hder (e.symm Y) (w i) |>.trans
      (congrArg₂ (principalLieBracket H) (e.apply_symm_apply Y) (e.apply_symm_apply (v i)))).symm
  · simp [Function.update_of_ne hj, w]

open Geo0702.Euler.PfaffianLocalAlgebra
open private eval_wedgeProduct eval_d_wedgeProduct precedingDegree productWithSlot
  shift_connection_factor productWithSlot_apply eval_degree_cast eval_wedge from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.PfaffianLocalAlgebra
open private swap from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFormRules

private theorem evalShift (x : M) (h : k = l) (α : smoothFormValue S k) :
    evalForm x l (shift h α) = evalForm x k α := by cases h; rfl

private def contract (L : Manifold d .euclidean G) {R : Type*} [Ring R] [Algebra ℝ R]
    (z : Fin d → R) : Tensor L k →ₗ[ℝ] R where
  toFun T := ∑ j : Fin k → Fin d, T (lieBasisVector L ∘ j) • (List.ofFn (z ∘ j)).prod
  map_add' := by intros; simp only [add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp only [smul_apply, RingHom.id_apply, Finset.smul_sum, smul_assoc]

private theorem evalEven (x : M) (Q : homogeneous H k) (F : LieForm S L r) :
    evalForm x _ (evenEval (S := S) Q F) =
    contract L (fun i => evalForm x r (F i)) (polarization Q) := by
  simp only [evenEval, evalShift, polarizedForm, multilinearWedge, map_sum, map_smul,
    eval_wedgeProduct]
  rfl

section
variable {R : Type*} [Ring R] [Algebra ℝ R] (z : Fin d → R)

private theorem permContract (hz : ∀ i j, Commute (z i) (z j)) (T : Tensor L k)
    (σ : Equiv.Perm (Fin k)) :
    contract L z (T.domDomCongr σ) = contract L z T := by
  let e : Equiv.Perm (Fin k → Fin d) := Equiv.arrowCongr σ.symm (Equiv.refl _)
  refine Fintype.sum_equiv e _ _ ?_
  intro j
  change T (lieBasisVector L ∘ (j ∘ σ)) • (List.ofFn (z ∘ j)).prod =
    T (lieBasisVector L ∘ (j ∘ σ)) • (List.ofFn ((z ∘ j) ∘ σ)).prod
  rw [(σ.ofFn_comp_perm (z ∘ j)).symm.prod_eq' (List.pairwise_ofFn.mpr fun _ _ _ => hz _ _)]

private theorem contractDiagonal (hz : ∀ i j, Commute (z i) (z j)) (Q : homogeneous H k)
    (T : Tensor L k) (hd : ∀ x, T (fun _ => x) = Q.val x) :
    contract L z (polarization Q) = contract L z T := by
  let P := Equiv.Perm (Fin k)
  let U := ∑ σ : Equiv.Perm (Fin k), T.domDomCongr σ
  have h : U = (Fintype.card P : ℝ) • polarization Q := by
    apply tensorExt
    · intro σ v
      simp only [U, sum_apply, MultilinearMap.domDomCongr_apply]
      exact Equiv.sum_comp (Equiv.mulLeft σ)
        (fun τ : Equiv.Perm (Fin k) => T (fun i => v (τ i)))
    · intro σ v
      simp only [smul_apply, (polarizationRule Q).2.1 σ v]
    · intro x
      simp only [U, sum_apply, MultilinearMap.domDomCongr_apply, hd, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, smul_apply, (polarizationRule Q).1, smul_eq_mul]
      rfl
  have eq := congrArg (contract L z) h
  simp only [U, map_sum, permContract z hz, Finset.sum_const, Finset.card_univ,
    map_smul, ← Nat.cast_smul_eq_nsmul ℝ] at eq
  exact smul_right_injective R (Nat.cast_ne_zero (R := ℝ) |>.mpr
    (Fintype.card_ne_zero (α := P))) eq.symm

private def tensorMul (T : Tensor L k) (U : Tensor L l) : Tensor L (k+l) :=
  (TensorProduct.lid ℝ ℝ).toLinearMap.compMultilinearMap
    ((T.domCoprod U).domDomCongr finSumFinEquiv)

private theorem contractMul (T : Tensor L k) (U : Tensor L l) :
    contract L z (tensorMul T U) = contract L z T * contract L z U := by
  let e : (Fin (k+l) → Fin d) ≃ (Fin k → Fin d) × (Fin l → Fin d) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  simp only [contract, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (e.trans (Equiv.prodComm _ _))
  intro j
  rw [List.ofFn_add (n := k) (m := l), List.prod_append, smul_mul_assoc, mul_smul_comm, smul_smul]
  rfl
end

theorem multiplicationRule : multiplicationType.{u} := by
  intro n d k l r G M _ _ _ L H S Q R F hr
  apply eval_injective
  intro x
  let z := fun i => evalForm x r (F i)
  have hz (i j) : Commute (z i) (z j) := by
    have eq := congrArg (evalForm x (r+r)) (swap (F i) (F j))
    rw [map_smul, evalShift, (hr.mul_right r).neg_one_pow, one_smul] at eq
    exact eq
  rw [evalShift, eval_wedge, evalEven, evalEven, evalEven, ← contractMul]
  apply contractDiagonal z hz
  intro X
  change polarization Q (fun _ => X) * polarization R (fun _ => X) = Q.val X * R.val X
  rw [(polarizationRule Q).1, (polarizationRule R).1]

-- Exchange the old slot index with its replacement in the coefficient sum.
private theorem exchangeSum {V : Type*} [AddCommMonoid V] (i : Fin k)
    (f : (Fin k → Fin d) → Fin d → V) :
    ∑ j, ∑ b, f j b = ∑ j, ∑ b, f (Function.update j i b) (j i) := by
  let τ (p : (Fin k → Fin d) × Fin d) := (Function.update p.1 i p.2, p.1 i)
  have h : Function.Involutive τ := by rintro ⟨j,b⟩; simp [τ]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (h.toPerm) (fun p => f p.1 p.2)).symm

private theorem expandSlot (T : Tensor L k) (j : Fin k → Fin d) (i : Fin k)
    (v : PrincipalLieAlgebra L) :
    ∑ b, principalLieCoordinates L v b • T (lieBasisVector L ∘ Function.update j i b) =
      T (Function.update (lieBasisVector L ∘ j) i v) := by
  have he : (∑ b, principalLieCoordinates L v b • lieBasisVector L b) = v := by
    apply (principalLieCoordinates L).injective
    simp only [map_sum, map_smul, lieBasisVector, LinearEquiv.apply_symm_apply]
    funext t
    simp [Finset.sum_apply, Pi.single_apply]
  conv => rhs; rw [← he, MultilinearMap.map_update_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [MultilinearMap.map_update_smul]
  congr 2
  funext a
  by_cases h : a = i <;> simp [h]

private theorem slotTranspose {V : Type*} [Ring V] [Algebra ℝ V] (T : Tensor L k)
    (B : Fin d → PrincipalLieAlgebra L) (Z : Fin k → Fin d → V) (i : Fin k) :
    ∑ j : Fin k → Fin d, T (lieBasisVector L ∘ j) •
      (∑ b, principalLieCoordinates L (B b) (j i) •
        MultilinearMap.mkPiAlgebraFin ℝ k V (Function.update (fun t => Z t (j t)) i (Z i b))) =
    ∑ j : Fin k → Fin d, T (Function.update (lieBasisVector L ∘ j) i (B (j i))) •
      (List.ofFn (fun t => Z t (j t))).prod := by
  simp only [Finset.smul_sum]
  rw [exchangeSum i]
  apply Finset.sum_congr rfl
  intro j _
  rw [← expandSlot, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro b _
  have h : Function.update (fun t => Z t (Function.update j i b t)) i (Z i (j i)) =
      fun t => Z t (j t) := by
    funext t
    by_cases ht : t = i <;> simp [ht]
  rw [h, Function.update_self, MultilinearMap.mkPiAlgebraFin_apply, smul_smul, smul_eq_mul, mul_comm]

omit [Group G] in
private theorem evalCastLie (x : M) (h : k = l) (A : LieForm S L k) (a : Fin d) :
    evalForm x l (cast (congrArg (LieForm S L) h) A a) = evalForm x k (A a) := by cases h; rfl

private theorem evalInsertion (x : M) (Q : homogeneous H k)
    (p : Fin k → ℕ) (α : ∀ i, LieForm S L (p i)) (i : Fin k) (β : LieForm S L (p i + 1)) :
    evalForm x _ (insertion (S := S) Q p α i β) =
    ∑ j : Fin k → Fin d, polarization Q (lieBasisVector L ∘ j) •
      MultilinearMap.mkPiAlgebraFin ℝ k (ExteriorAt S x)
        (Function.update (fun t => evalForm x (p t) (α t (j t))) i (evalForm x _ (β (j i)))) := by
  simp only [insertion, evalShift, polarizedForm, multilinearWedge, map_sum, map_smul,
    eval_wedgeProduct, MultilinearMap.mkPiAlgebraFin_apply]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (_ • ·)
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext t
  by_cases h : t = i
  · subst t
    rw [dite_eq_left (show i = i from rfl), Function.update_self]
    exact evalCastLie (L := L) x (by simp) β (j i)
  · rw [dite_eq_right h, Function.update_of_ne h]
    exact evalCastLie (L := L) x (by simp [h]) (α t) (j t)

private theorem evalCov (x : M) (H : LieStructure L) (A : LieForm S L 1)
    (B : LieForm S L r) (t : Fin d) :
    evalForm x _ (covariantDerivative H A B t) =
      evalForm x _ (exteriorDerivativeValue S r (B t)) +
        ∑ a, ∑ b, principalLieCoordinates L (principalLieBracket H
          (lieBasisVector L a) (lieBasisVector L b)) t •
          (evalForm x 1 (A a) * evalForm x r (B b)) := by
  simp only [covariantDerivative, Pi.add_apply, map_add, vectorDerivative]
  rw [evalCastLie (L := L) x (Nat.add_comm 1 r) (formBracket H A B) t]
  simp only [formBracket, map_sum, map_smul, eval_wedge]

private theorem evalDeriv (x : M) (Q : homogeneous H k)
    (p : Fin k → ℕ) (α : ∀ i, LieForm S L (p i)) :
    evalForm x _ (exteriorDerivativeValue S _ (polarizedForm (S := S) Q p α)) =
      ∑ i, (-1 : ℝ)^precedingDegree p i •
        ∑ j : Fin k → Fin d, polarization Q (lieBasisVector L ∘ j) •
          MultilinearMap.mkPiAlgebraFin ℝ k (ExteriorAt S x)
            (Function.update (fun t => evalForm x (p t) (α t (j t))) i
              (evalForm x _ (exteriorDerivativeValue S _ (α i (j i))))) := by
  simp only [polarizedForm, multilinearWedge, map_sum, map_smul, eval_d_wedgeProduct,
    productWithSlot_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact smul_comm _ _ _

private theorem shiftFactor (x : M) (A : smoothFormValue S 1) (p : Fin k → ℕ)
    (F : ∀ i, smoothFormValue S (p i)) (i : Fin k) (y : ExteriorAt S x) :
    (-1 : ℝ)^precedingDegree p i •
      MultilinearMap.mkPiAlgebraFin ℝ k (ExteriorAt S x)
        (Function.update (fun t => evalForm x (p t) (F t)) i (evalForm x 1 A * y)) =
      evalForm x 1 A * MultilinearMap.mkPiAlgebraFin ℝ k (ExteriorAt S x)
        (Function.update (fun t => evalForm x (p t) (F t)) i y) := by
  simpa only [productWithSlot_apply] using shift_connection_factor x A p F (fun _ => y) i

-- Move A to the front, transpose the bracket coefficients into the tensor,
-- then sum over slots using infinitesimal invariance.
private theorem correction (x : M) (Q : homogeneous H k) (p : Fin k → ℕ)
    (α : ∀ i, LieForm S L (p i)) (A : smoothFormValue S 1) (Y : PrincipalLieAlgebra L) :
    ∑ i, ∑ j : Fin k → Fin d, ∑ b : Fin d,
      (-1 : ℝ)^precedingDegree p i • (polarization Q (lieBasisVector L ∘ j) •
        (principalLieCoordinates L (principalLieBracket H Y (lieBasisVector L b)) (j i) •
          MultilinearMap.mkPiAlgebraFin ℝ k (ExteriorAt S x)
            (Function.update (fun t => evalForm x (p t) (α t (j t))) i
              (evalForm x 1 A * evalForm x (p i) (α i b))))) = 0 := by
  let Z := fun t b => evalForm x (p t) (α t b)
  let B := fun b => principalLieBracket H Y (lieBasisVector L b)
  let T := polarization Q
  calc
    _ = evalForm x 1 A * ∑ i, ∑ j : Fin k → Fin d,
        T (Function.update (lieBasisVector L ∘ j) i (B (j i))) •
          (List.ofFn (fun t => Z t (j t))).prod := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← slotTranspose T B Z i]
      simp only [Finset.mul_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro b _
      rw [smul_comm ((-1 : ℝ)^_), smul_comm ((-1 : ℝ)^_),
        shiftFactor x A p (fun t => α t (j t)) i, mul_smul_comm, mul_smul_comm]
    _ = 0 := by
      rw [Finset.sum_comm]
      suffices h : (∑ j : Fin k → Fin d, ∑ i, T (Function.update (lieBasisVector L ∘ j) i
          (B (j i))) • (List.ofFn (fun t => Z t (j t))).prod) = 0 by rw [h, mul_zero]
      apply Finset.sum_eq_zero
      intro j _
      rw [← Finset.sum_smul]
      exact (congrArg (· • (List.ofFn (fun t => Z t (j t))).prod)
        (infinitesimalRule Q Y (lieBasisVector L ∘ j))).trans (zero_smul ℝ _)

theorem derivativeRule : derivativeType.{u} := by
  intro n d k G M _ _ _ L H S Q A p α
  apply eval_injective
  intro x
  have hs (i : Fin k) : (∑ t ∈ Finset.Iio i, p t) = precedingDegree p i := by
    unfold precedingDegree
    congr 1
    ext t
    simp
  rw [evalDeriv]
  simp only [map_sum, map_smul, hs, evalInsertion, evalCov, MultilinearMap.map_update_add,
    MultilinearMap.map_update_sum, MultilinearMap.map_update_smul, smul_add,
    Finset.sum_add_distrib, Finset.smul_sum]
  symm
  apply add_eq_left.mpr
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  exact correction x Q p α (A a) (lieBasisVector L a)

end
end JointTopology.Bundles.InvariantRules
