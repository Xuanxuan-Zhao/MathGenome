import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.PfaffianLocalAlgebra
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.Pfaffian
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.Determinant

/-! Local Pfaffian invariance, covariant differentiation, and pullback. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Geo0702.Euler.PfaffianLocalAlgebra

open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.Pfaffian
open Specs.Geo0702.Euler.PfaffianAlgebra
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.ExteriorData
open scoped BigOperators

universe u

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

def covariantD : covariantDType := @covariantDValue

abbrev ExteriorAt (S : SmoothManifold n a M) (p : M) :=
  ExteriorAlgebra ℝ (Module.Dual ℝ (TangentSpace S p))

def evalForm (p : M) (k : ℕ) : smoothFormValue S k →ₗ[ℝ] ExteriorAt S p where
  toFun := valueAt p
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem eval_injective {k : ℕ} {α β : smoothFormValue S k}
    (h : ∀ q : M, evalForm (S := S) q k α = evalForm q k β) : α = β := by
  apply Subtype.ext
  funext q
  exact Subtype.ext (h q)

@[simp] private theorem eval_wedge (p : M) {k l : ℕ}
    (α : smoothFormValue S k) (β : smoothFormValue S l) :
    evalForm p (k+l) (wedgeValue α β) = evalForm p k α * evalForm p l β := rfl

private theorem eval_degree_cast (p : M) {k l : ℕ} (h : k = l) (α : smoothFormValue S k) :
    evalForm p l (cast (congrArg (smoothFormValue S) h) α) = evalForm p k α := by
  cases h
  rfl

private theorem eval_d_wedge (p : M) {k l : ℕ}
    (α : smoothFormValue S k) (β : smoothFormValue S l) :
    evalForm p (k+l+1) (exteriorDerivativeValue S (k+l) (wedgeValue α β)) =
      evalForm p (k+1) (exteriorDerivativeValue S k α) * evalForm p l β +
      (-1 : ℝ)^k • (evalForm p k α * evalForm p (l+1) (exteriorDerivativeValue S l β)) := by
  let K := (canonicalCalculusValue S).val
  exact Geo06.ExteriorDerivativeLaws.leibniz (cotangentValue S) k l
    (formBundleValue S k) (formBundleValue S l) α.val β.val
    ((K.mem_forms _ _).mp α.property) ((K.mem_forms _ _).mp β.property) p

def evalMatrix {r k : ℕ} (p : M) :
    SquareForms S r k →ₗ[ℝ] Matrix (Fin r) (Fin r) (ExteriorAt S p) where
  toFun A := Matrix.of fun i j => evalForm p k (A i j)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

@[simp] theorem evalMatrix_apply {r k : ℕ} (p : M) (A : SquareForms S r k)
    (i j : Fin r) : evalMatrix p A i j = evalForm p k (A i j) := rfl

@[simp] private theorem evalMatrix_cast {r k l : ℕ} (p : M)
    (h : k = l) (A : SquareForms S r k) :
    evalMatrix p (h ▸ A : SquareForms S r l) = evalMatrix p A := by
  cases h
  rfl

@[simp] theorem evalMatrix_wedge {r k l : ℕ} (p : M)
    (A : SquareForms S r k) (B : SquareForms S r l) :
    evalMatrix p (matrixWedgeValue A B) = evalMatrix p A * evalMatrix p B := by
  apply Matrix.ext
  intro i j
  simp only [evalMatrix_apply, matrixWedgeValue, Matrix.of_apply, map_sum, eval_wedge,
    Matrix.mul_apply]

private theorem evalMatrix_d_wedge {r k l : ℕ} (p : M)
    (A : SquareForms S r k) (B : SquareForms S r l) :
    evalMatrix p (matrixDValue (matrixWedgeValue A B)) =
      evalMatrix p (matrixDValue A) * evalMatrix p B +
      (-1 : ℝ)^k • (evalMatrix p A * evalMatrix p (matrixDValue B)) := by
  apply Matrix.ext
  intro i j
  simp only [evalMatrix_apply, matrixDValue, matrixWedgeValue, Matrix.of_apply, map_sum,
    eval_d_wedge, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Finset.sum_add_distrib,
    Finset.smul_sum]

@[simp] private theorem evalMatrix_covariantD {r k : ℕ} (p : M)
    (A : SquareForms S r 1) (B : SquareForms S r k) :
    evalMatrix p (covariantDValue A B) = evalMatrix p (matrixDValue B) +
      (evalMatrix p A * evalMatrix p B - (-1 : ℝ)^k • (evalMatrix p B * evalMatrix p A)) := by
  unfold covariantDValue gradedCommutatorValue
  let Y : SquareForms S r (1+k) := Nat.add_comm k 1 ▸ matrixWedgeValue B A
  let X : SquareForms S r (1+k) := matrixWedgeValue A B
  rw [map_add, evalMatrix_cast]
  simp only [one_mul]
  change evalMatrix p (matrixDValue B) + evalMatrix p (X - (-1 : ℝ)^k • Y) = _
  have hsub := map_sub (evalMatrix (S := S) (r := r) (k := 1+k) p)
    X ((-1 : ℝ)^k • Y)
  rw [hsub, map_smul]
  simp only [X, Y, evalMatrix_cast, evalMatrix_wedge]

private theorem matrixD_add {r k : ℕ} (A B : SquareForms S r k) :
    matrixDValue (A+B) = matrixDValue A + matrixDValue B := by
  apply Matrix.ext
  intro i j
  exact map_add (exteriorDerivativeValue S k) (A i j) (B i j)

private theorem matrixD_square {r k : ℕ} (A : SquareForms S r k) :
    matrixDValue (matrixDValue A) = 0 := by
  apply Matrix.ext
  intro i j
  exact _root_.Specs.Geo06.DeRhamComplex.square (canonicalCalculusValue S).val k (A i j)

theorem bianchi : bianchiType.{u} := by
  intro n a M _ S r A
  apply Matrix.ext
  intro i j
  apply eval_injective (S := S)
  intro p
  change (evalMatrix p (covariantDValue A (curvatureMatrixValue A))) i j =
    (evalMatrix p (0 : SquareForms S r 3)) i j
  apply congrArg (fun D : Matrix (Fin r) (Fin r) (ExteriorAt S p) => D i j)
  rw [map_zero, evalMatrix_covariantD]
  change evalMatrix p (matrixDValue (matrixDValue A + matrixWedgeValue A A)) +
    (evalMatrix p A * evalMatrix p (matrixDValue A + matrixWedgeValue A A) -
      (-1 : ℝ)^2 • (evalMatrix p (matrixDValue A + matrixWedgeValue A A) * evalMatrix p A)) = 0
  rw [matrixD_add, matrixD_square, zero_add, evalMatrix_d_wedge, map_add, evalMatrix_wedge]
  norm_num only [pow_one, neg_one_smul, neg_sq, one_pow, one_smul]
  noncomm_ring

section Pullback

open SmoothManifolds.MapData

variable {l : ℕ} {b : ModelKind} {N : Type u} [TopologicalSpace N]
  {T : SmoothManifold l b N} (f : N → M) (hf : IsSmoothMap T S f)

private theorem pullback_cast {k l : ℕ} (h : k = l) (α : smoothFormValue S k) :
    pullbackValue f hf l (cast (congrArg (smoothFormValue S) h) α) =
      cast (congrArg (smoothFormValue T) h) (pullbackValue f hf k α) := by
  cases h
  rfl

private theorem pullback_wedge {k l : ℕ} (α : smoothFormValue S k)
    (β : smoothFormValue S l) :
    pullbackValue f hf (k+l) (wedgeValue α β) =
      wedgeValue (pullbackValue f hf k α) (pullbackValue f hf l β) := by
  apply Subtype.ext
  exact Geo06.FormPullback.pullback_wedge T S f
    (_root_.Specs.Geo06.TangentDifferential.differentialValue T S f hf)
    k l α.val β.val

private theorem pullback_unit :
    pullbackValue f hf 0 (unitFormValue S) = unitFormValue T := by
  apply Subtype.ext
  exact Geo06.FormPullback.pullback_zero T S f
    (_root_.Specs.Geo06.TangentDifferential.differentialValue T S f hf) (fun _ => 1)

private theorem pullback_wedgeProduct {m : ℕ} (k : Fin m → ℕ)
    (F : (j : Fin m) → smoothFormValue S (k j)) :
    pullbackValue f hf _ (wedgeProductValue k F) =
      wedgeProductValue k (fun j => pullbackValue f hf (k j) (F j)) := by
  induction m with
  | zero =>
    let h : 0 = ∑ j, k j := by simp
    simp only [wedgeProductValue]
    rw [pullback_cast f hf h, pullback_unit]
  | succ m ih =>
    let h : k 0 + ∑ j : Fin m, k j.succ = ∑ j, k j := (Fin.sum_univ_succ k).symm
    simp only [wedgeProductValue]
    rw [pullback_cast f hf h, pullback_wedge, ih]

theorem polarizedPullback : polarizedPullbackType.{u} := by
  intro n l a b M N _ _ S T f hf m k F
  simp only [polarizedPfaffianValue, map_smul, map_sum, pullback_wedgeProduct, Matrix.of_apply]

/-- The second structure expression commutes with entrywise pullback. -/
theorem curvature_pullback {r : ℕ} (A : SquareForms S r 1) :
    (Matrix.of fun i j => pullbackValue f hf 2 (curvatureMatrixValue A i j)) =
      curvatureMatrixValue (Matrix.of fun i j => pullbackValue f hf 1 (A i j)) := by
  apply Matrix.ext
  intro i j
  have hd :
      pullbackValue f hf 2 (exteriorDerivativeValue S 1 (A i j)) =
        exteriorDerivativeValue T 1 (pullbackValue f hf 1 (A i j)) :=
    (Geo06.DeRhamComplex.pullback (canonicalCalculusValue T)
      (canonicalCalculusValue S) f hf).comm 1 (A i j)
  change pullbackValue f hf 2
      (exteriorDerivativeValue S 1 (A i j) + ∑ k, wedgeValue (A i k) (A k j)) =
    exteriorDerivativeValue T 1 (pullbackValue f hf 1 (A i j)) +
      ∑ k, wedgeValue (pullbackValue f hf 1 (A i k)) (pullbackValue f hf 1 (A k j))
  rw [map_add, map_sum]
  refine congrArg₂ (· + ·) hd (Finset.sum_congr rfl ?_)
  intro k _
  exact pullback_wedge f hf (A i k) (A k j)

/-- Naturality of the normalized local Euler expression for an entrywise
pulled-back curvature matrix. -/
theorem eulerForm_pullback {m : ℕ} (Ω : SquareForms S (2*m) 2) :
    pullbackValue f hf (2*m) (eulerFormValue Ω) =
      eulerFormValue (Matrix.of fun i j => pullbackValue f hf 2 (Ω i j)) := by
  let k : Fin m → ℕ := fun _ => 2
  let h : (∑ i, k i) = 2*m := by simp [k, Nat.mul_comm]
  simp only [eulerFormValue, pfaffianValue, map_smul]
  rw [pullback_cast f hf h, polarizedPullback f hf k]

end Pullback

section Invariance

open private rowOfPair columnOfPair from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.Pfaffian

@[simp] theorem eval_unit (p : M) :
    evalForm p 0 (unitFormValue S) = 1 := by
  let V := Module.Dual ℝ (TangentSpace S p)
  let v : Fin 0 → V := Fin.elim0
  have h := (exteriorPower.zeroEquiv ℝ V).symm_apply_eq.mpr
    (exteriorPower.zeroEquiv_ιMulti v).symm
  change (((exteriorPower.zeroEquiv ℝ V).symm 1 : ⋀[ℝ]^0 V) :
    ExteriorAlgebra ℝ V) = 1
  rw [h]
  simp [exteriorPower.ιMulti]

private theorem eval_wedgeProduct (p : M) {m : ℕ} (k : Fin m → ℕ)
    (F : (j : Fin m) → smoothFormValue S (k j)) :
    evalForm p _ (wedgeProductValue k F) = (List.ofFn fun i => evalForm p (k i) (F i)).prod := by
  induction m with
  | zero =>
    let h : 0 = ∑ j, k j := by simp
    simp only [wedgeProductValue, List.ofFn_zero, List.prod_nil]
    rw [eval_degree_cast p h, eval_unit]
  | succ m ih =>
    let h : k 0 + ∑ j : Fin m, k j.succ = ∑ j, k j := (Fin.sum_univ_succ k).symm
    simp only [wedgeProductValue, List.ofFn_succ, List.prod_cons]
    rw [eval_degree_cast p h, eval_wedge, ih]

variable {R : Type u} [Ring R] [Algebra ℝ R]

private def pairBilinear {d : ℕ} (F : Matrix (Fin d) (Fin d) R) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] R :=
  ∑ x, ∑ y, (LinearMap.proj x).smulRight ((LinearMap.proj y).smulRight (F x y))

private theorem pairBilinear_apply {d : ℕ} (F : Matrix (Fin d) (Fin d) R)
    (v w : Fin d → ℝ) :
    pairBilinear F v w = ∑ x, ∑ y, (v x * w y) • F x y := by
  simp only [pairBilinear, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    LinearMap.smul_apply, smul_smul]

private def pairMultilinear {d : ℕ} (F : Matrix (Fin d) (Fin d) R) :
    MultilinearMap ℝ (fun _ : Fin 2 => Fin d → ℝ) R :=
  (((MultilinearMap.ofSubsingletonₗ ℝ ℝ (Fin d → ℝ) R
    (0 : Fin 1)).toLinearMap).comp (pairBilinear F)).uncurryLeft

private theorem pairMultilinear_apply {d : ℕ} (F : Matrix (Fin d) (Fin d) R)
    (v : Fin 2 → Fin d → ℝ) :
    pairMultilinear F v = pairBilinear F (v 0) (v 1) := rfl

private def pairEquiv (m : ℕ) : (Σ _ : Fin m, Fin 2) ≃ Fin (2*m) :=
  (Equiv.sigmaEquivProd _ _).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2)))

private theorem pairEquiv_left {m : ℕ} (s : Fin m) :
    pairEquiv m ⟨s, 0⟩ = rowOfPair s := by
  apply Fin.ext
  exact Nat.zero_add _

private theorem pairEquiv_right {m : ℕ} (s : Fin m) :
    pairEquiv m ⟨s, 1⟩ = columnOfPair s := by
  apply Fin.ext
  exact Nat.add_comm _ _

private def pairedProduct {m : ℕ} (F : Fin m → Matrix (Fin (2*m)) (Fin (2*m)) R) :
    MultilinearMap ℝ (fun _ : Fin (2*m) => Fin (2*m) → ℝ) R :=
  (((MultilinearMap.mkPiAlgebraFin ℝ m R).compMultilinearMap
    (fun s => pairMultilinear (F s))).domDomCongr (pairEquiv m))

private theorem pairedProduct_apply {m : ℕ} (F : Fin m → Matrix (Fin (2*m)) (Fin (2*m)) R)
    (v : Fin (2*m) → Fin (2*m) → ℝ) :
    pairedProduct F v =
      (List.ofFn fun s => pairBilinear (F s) (v (rowOfPair s)) (v (columnOfPair s))).prod := by
  simp only [pairedProduct, MultilinearMap.domDomCongr_apply, MultilinearMap.compMultilinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply, pairMultilinear_apply, Sigma.curry,
    pairEquiv_left, pairEquiv_right]

private theorem alternating_on_columns {d : ℕ} {V : Type u} [AddCommGroup V] [Module ℝ V]
    (P : (Fin d → ℝ) [⋀^Fin d]→ₗ[ℝ] V) (Q : Matrix (Fin d) (Fin d) ℝ) :
    P (fun j i => Q i j) = Q.det • P (Pi.basisFun ℝ (Fin d)) := by
  let e := Pi.basisFun ℝ (Fin d)
  have h : P = e.det.smulRight (P e) := by
    apply e.ext_alternating
    intro v hv
    let σ : Equiv.Perm (Fin d) := Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv)
    change P (e ∘ σ) = (e.det.smulRight (P e)) (e ∘ σ)
    simp [AlternatingMap.smulRight, AlternatingMap.map_perm, Module.Basis.det_self,
      Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
  calc
    P (fun j i => Q i j) = e.det (fun j i => Q i j) • P e :=
      congrArg (fun H : (Fin d → ℝ) [⋀^Fin d]→ₗ[ℝ] V => H (fun j i => Q i j)) h
    _ = Q.det • P e := by
      change (Pi.basisFun ℝ (Fin d)).det (fun j i => Q i j) • P e = _
      rw [Pi.basisFun_det_apply]
      exact congrArg (· • P e) (Matrix.det_transpose Q)

private theorem pairBilinear_basis {d : ℕ} (F : Matrix (Fin d) (Fin d) R) (i j : Fin d) :
    pairBilinear F (Pi.basisFun ℝ (Fin d) i) (Pi.basisFun ℝ (Fin d) j) = F i j := by
  classical
  rw [pairBilinear_apply]
  simp [Pi.basisFun_apply, Pi.single_apply, mul_ite, eq_comm]

private theorem pfaffian_eval {m : ℕ} (p : M) (k : Fin m → ℕ)
    (F : (i : Fin m) → SquareForms S (2*m) (k i)) :
    evalForm p _ (polarizedPfaffianValue k F) =
      ((2 : ℝ)^m * (m.factorial : ℝ))⁻¹ •
        (pairedProduct (fun s => evalMatrix p (F s))).alternatization
          (Pi.basisFun ℝ (Fin (2*m))) := by
  classical
  simp only [polarizedPfaffianValue, map_smul, map_sum, eval_wedgeProduct,
    MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply,
    pairedProduct_apply, pairBilinear_basis, evalMatrix_apply, Units.smul_def,
    Int.cast_smul_eq_zsmul]

theorem invariance : invarianceType.{u} := by
  classical
  intro n a M _ S m k F G _ h
  apply eval_injective
  intro p
  obtain ⟨Q, _, hQ, hG⟩ := h p
  simp only [pfaffian_eval]
  apply congrArg (((2 : ℝ)^m * (m.factorial : ℝ))⁻¹ • ·)
  calc
    _ = (pairedProduct (fun s => evalMatrix p (F s))).alternatization (fun j i => Q i j) := by
      simp only [MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply,
        pairedProduct_apply, pairBilinear_basis]
      apply Finset.sum_congr rfl
      intro σ _
      congr 1
      apply congrArg List.prod
      apply congrArg List.ofFn
      funext s
      rw [pairBilinear_apply, evalMatrix_apply]
      exact hG s _ _
    _ = _ := by rw [alternating_on_columns, hQ, one_smul]

/-- Conjugate skew curvature matrices in a common frame domain give the
same normalized Euler expression. -/
theorem eulerForm_invariant {m : ℕ} (Ω Λ : SquareForms S (2*m) 2)
    (hΩ : isSkewValue Ω)
    (h : ∀ p : M, ∃ Q : Matrix (Fin (2*m)) (Fin (2*m)) ℝ,
      Q.transpose * Q = 1 ∧ Q.det = 1 ∧
      ∀ i j, valueAt p (Λ i j) =
        ∑ x, ∑ y, (Q x i * Q y j) • valueAt p (Ω x y)) :
    eulerFormValue Λ = eulerFormValue Ω := by
  have hP := invariance (fun _ : Fin m => 2) (fun _ => Ω) (fun _ => Λ)
    (fun _ => hΩ) (fun p => by
      obtain ⟨Q, hQ, hd, hΛ⟩ := h p
      exact ⟨Q, hQ, hd, fun _ => hΛ⟩)
  unfold eulerFormValue pfaffianValue
  rw [hP]

section Overlap

open SmoothManifolds.MapData

variable {l : ℕ} {b : ModelKind} {N : Type u} [TopologicalSpace N]
  {T : SmoothManifold l b N}

/-- Restrictions of the polarized expressions agree under a common
orientation-preserving orthogonal change of frame on the overlap. -/
theorem polarized_overlap (f : N → M) (hf : IsSmoothMap T S f)
    {m : ℕ} (k : Fin m → ℕ)
    (F : (i : Fin m) → SquareForms S (2*m) (k i))
    (G : (i : Fin m) → SquareForms T (2*m) (k i))
    (hskew : ∀ s, isSkewValue (F s))
    (h : ∀ p : N, ∃ Q : Matrix (Fin (2*m)) (Fin (2*m)) ℝ,
      Q.transpose * Q = 1 ∧ Q.det = 1 ∧
      ∀ s i j, valueAt p (G s i j) =
        ∑ x, ∑ y, (Q x i * Q y j) • valueAt p (pullbackValue f hf (k s) (F s x y))) :
    pullbackValue f hf (∑ i, k i) (polarizedPfaffianValue k F) = polarizedPfaffianValue k G := by
  rw [polarizedPullback f hf k]
  symm
  refine invariance k _ _ (fun s i j => ?_) ?_
  · change pullbackValue f hf _ (F s i j) = -pullbackValue f hf _ (F s j i)
    rw [hskew s i j]
    exact map_neg (pullbackValue f hf (k s)) (F s j i)
  · exact h

end Overlap

end Invariance

section OrderedLeibniz

private def precedingDegree {m : ℕ} (k : Fin m → ℕ) (j : Fin m) : ℕ :=
  ∑ i ∈ Finset.univ.filter (· < j), k i

@[simp] private theorem precedingDegree_zero {m : ℕ} (k : Fin (m+1) → ℕ) :
    precedingDegree k 0 = 0 := by simp [precedingDegree]

@[simp] private theorem precedingDegree_succ {m : ℕ} (k : Fin (m+1) → ℕ) (j : Fin m) :
    precedingDegree k j.succ = k 0 + precedingDegree (fun i => k i.succ) j := by
  simp only [precedingDegree, Finset.sum_filter]
  rw [Fin.sum_univ_succ]
  simp

private theorem eval_d_cast (p : M) {k l : ℕ} (h : k = l) (α : smoothFormValue S k) :
    evalForm p (l+1) (exteriorDerivativeValue S l (cast (congrArg (smoothFormValue S) h) α)) =
      evalForm p (k+1) (exteriorDerivativeValue S k α) := by
  cases h
  rfl

@[simp] private theorem d_unit : exteriorDerivativeValue S 0 (unitFormValue S) = 0 := by
  apply Subtype.ext
  let K := (canonicalCalculusValue S).val
  exact SmoothManifolds.ExteriorDerivativeResults.axioms_constant
    (cotangentValue S) (formBundleValue S) K.D K.axioms 1

private def productWithSlot {m : ℕ} {R : Type u} [Monoid R] (X Y : Fin m → R)
    (j : Fin m) : R :=
  (List.ofFn fun i => if i = j then Y i else X i).prod

@[simp] private theorem productWithSlot_zero {m : ℕ} {R : Type u} [Monoid R]
    (X Y : Fin (m+1) → R) :
    productWithSlot X Y 0 = Y 0 * (List.ofFn (fun j : Fin m => X j.succ)).prod := by
  simp [productWithSlot, List.ofFn_succ]

@[simp] private theorem productWithSlot_succ {m : ℕ} {R : Type u} [Monoid R]
    (X Y : Fin (m+1) → R) (j : Fin m) :
    productWithSlot X Y j.succ =
      X 0 * productWithSlot (fun i => X i.succ) (fun i => Y i.succ) j := by
  simp [productWithSlot, List.ofFn_succ, Ne.symm (Fin.succ_ne_zero j)]

private theorem eval_d_wedgeProduct (p : M) {m : ℕ} (k : Fin m → ℕ)
    (F : (i : Fin m) → smoothFormValue S (k i)) :
    evalForm p _ (exteriorDerivativeValue S _ (wedgeProductValue k F)) =
      ∑ j, (-1 : ℝ)^precedingDegree k j •
        productWithSlot (fun i => evalForm p (k i) (F i))
          (fun i => evalForm p (k i + 1) (exteriorDerivativeValue S (k i) (F i))) j := by
  induction m with
  | zero =>
    let h : 0 = ∑ j, k j := by simp
    simp only [wedgeProductValue, Finset.univ_eq_empty, Finset.sum_empty]
    rw [eval_d_cast p h, d_unit, map_zero]
  | succ m ih =>
    let h : k 0 + ∑ j : Fin m, k j.succ = ∑ j, k j := (Fin.sum_univ_succ k).symm
    simp only [wedgeProductValue]
    rw [eval_d_cast p h, eval_d_wedge, eval_wedgeProduct, ih, Fin.sum_univ_succ]
    simp only [precedingDegree_zero, precedingDegree_succ, productWithSlot_zero, productWithSlot_succ,
      pow_zero, one_smul, pow_add, Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul]

end OrderedLeibniz

section ConnectionTerms

open private rowOfPair columnOfPair from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.Pfaffian

private theorem eval_swap_one (p : M) {k : ℕ}
    (β : smoothFormValue S k) (α : smoothFormValue S 1) :
    evalForm p k β * evalForm p 1 α =
      (-1 : ℝ)^k • (evalForm p 1 α * evalForm p k β) := by
  have h := SmoothManifolds.ExteriorAlgebraResults.wedge_comm (TangentSpace S p) k 1 (β.val p) (α.val p)
  change evalForm p (k+1) (wedgeValue β α) =
    (-1 : ℝ)^(k*1) • evalForm p (1+k) (wedgeValue α β) at h
  simpa only [Nat.mul_one, eval_wedge] using h

private theorem eval_commutator_entries {r k : ℕ} (p : M) (A : SquareForms S r 1)
    (F : SquareForms S r k) (hA : isSkewValue A) (i j : Fin r) :
    evalMatrix p (covariantDValue A F) i j =
      evalMatrix p (matrixDValue F) i j -
        (∑ x, ((evalForm p 1 (A x i) * evalForm p k (F x j)) +
               (evalForm p 1 (A x j) * evalForm p k (F i x)))) := by
  rw [evalMatrix_covariantD]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
    evalMatrix_apply, Finset.smul_sum, eval_swap_one p (F i _) (A _ j), smul_smul,
    ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  have h : (∑ x, evalForm p 1 (A i x) * evalForm p k (F x j)) =
      -(∑ x, evalForm p 1 (A x i) * evalForm p k (F x j)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [hA i x, map_neg (evalForm (S := S) p 1), neg_mul]
  rw [h, Finset.sum_add_distrib]
  abel

private theorem sign_square (k : ℕ) : (-1 : ℝ)^k * (-1 : ℝ)^k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private theorem shift_connection_factor (p : M) (α : smoothFormValue S 1)
    {m : ℕ} (k : Fin m → ℕ) (F : (i : Fin m) → smoothFormValue S (k i))
    (Y : Fin m → ExteriorAt S p) (j : Fin m) :
    (-1 : ℝ)^precedingDegree k j •
      productWithSlot (fun i => evalForm p (k i) (F i))
        (fun i => evalForm p 1 α * Y i) j =
    evalForm p 1 α * productWithSlot (fun i => evalForm p (k i) (F i)) Y j := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [precedingDegree_zero, productWithSlot_zero, pow_zero, one_smul, mul_assoc]
    · simp only [precedingDegree_succ, productWithSlot_succ, pow_add]
      rw [mul_smul, ← mul_smul_comm, ih, ← mul_assoc, eval_swap_one, smul_mul_assoc,
        smul_smul, sign_square, one_smul, mul_assoc]

private theorem productWithSlot_apply {m : ℕ} {R : Type u} [Ring R] [Algebra ℝ R]
    (X Y : Fin m → R) (j : Fin m) :
    productWithSlot X Y j = MultilinearMap.mkPiAlgebraFin ℝ m R (Function.update X j (Y j)) := by
  classical
  simp only [productWithSlot, MultilinearMap.mkPiAlgebraFin_apply]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  split_ifs with hi
  · subst i; rw [Function.update_self]
  · rw [Function.update_of_ne hi]

private theorem productWithSlot_sub {m : ℕ} {R : Type u} [Ring R] [Algebra ℝ R]
    (X Y Z : Fin m → R) (j : Fin m) :
    productWithSlot X (Y - Z) j = productWithSlot X Y j - productWithSlot X Z j := by
  simp only [productWithSlot_apply, Pi.sub_apply, MultilinearMap.map_update_sub]

private theorem productWithSlot_sum {m : ℕ} {R : Type u} [Ring R] [Algebra ℝ R]
    {ι : Type*} (s : Finset ι) (X : Fin m → R) (Y : ι → Fin m → R) (j : Fin m) :
    productWithSlot X (∑ v ∈ s, Y v) j = ∑ v ∈ s, productWithSlot X (Y v) j := by
  classical
  simp only [productWithSlot_apply, Finset.sum_apply, MultilinearMap.map_update_sum]

private theorem productWithSlot_congr {m : ℕ} {R : Type u} [Monoid R]
    (X Y Z : Fin m → R) (j : Fin m) (h : Y j = Z j) :
    productWithSlot X Y j = productWithSlot X Z j := by
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  by_cases hi : i = j <;> simp [hi, h]

end ConnectionTerms

section Variations

open private rowOfPair columnOfPair from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.Pfaffian

private def signReal {d : ℕ} (σ : Equiv.Perm (Fin d)) : ℝ :=
  ↑(↑(Equiv.Perm.sign σ) : ℤ)

private def variationalSum {m : ℕ} (p : M) (k : Fin m → ℕ)
    (F Y : Fin m → Matrix (Fin (2*m)) (Fin (2*m)) (ExteriorAt S p)) : ExteriorAt S p :=
  ∑ σ : Equiv.Perm (Fin (2*m)), signReal σ • ∑ j,
    (-1 : ℝ)^precedingDegree k j • productWithSlot
      (fun i => F i (σ (rowOfPair i)) (σ (columnOfPair i)))
      (fun i => Y i (σ (rowOfPair i)) (σ (columnOfPair i))) j

private theorem variationalSum_sub {m : ℕ} (p : M) (k : Fin m → ℕ)
    (F Y Z : Fin m → Matrix (Fin (2*m)) (Fin (2*m)) (ExteriorAt S p)) :
    variationalSum p k F (Y-Z) = variationalSum p k F Y - variationalSum p k F Z := by
  unfold variationalSum
  simp only [← Finset.sum_sub_distrib, ← smul_sub]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact productWithSlot_sub
    (fun i => F i (σ (rowOfPair i)) (σ (columnOfPair i))) _ _ j

private theorem eval_d_polarized {m : ℕ} (p : M) (k : Fin m → ℕ)
    (F : (i : Fin m) → SquareForms S (2*m) (k i)) :
    evalForm p _ (exteriorDerivativeValue S _ (polarizedPfaffianValue k F)) =
      ((2 : ℝ)^m * (m.factorial : ℝ))⁻¹ •
        variationalSum p k (fun i => evalMatrix p (F i)) (fun i => evalMatrix p (matrixDValue (F i))) := by
  simp only [polarizedPfaffianValue, map_smul, map_sum, eval_d_wedgeProduct,
    variationalSum, signReal, evalMatrix_apply, matrixDValue, Matrix.of_apply]

private theorem evalMatrix_degree_cast {r k l : ℕ} (p : M) (h : k = l)
    (A : SquareForms S r k) :
    evalMatrix p (cast (congrArg (SquareForms S r) h) A) = evalMatrix p A := by
  cases h
  rfl

private theorem eval_raisedSlot {m : ℕ} (p : M) (k : Fin m → ℕ)
    (A : SquareForms S (2*m) 1) (F : (i : Fin m) → SquareForms S (2*m) (k i))
    (j i : Fin m) :
    evalMatrix p (raisedSlot k A F j i) =
      if i = j then evalMatrix p (covariantDValue A (F i)) else evalMatrix p (F i) := by
  by_cases h : i = j
  · simpa only [raisedSlot, dite_eq_left h, ite_eq_left h] using
      (evalMatrix_degree_cast p (show k i + 1 = raisedDegree k j i by simp [raisedDegree, h])
        (covariantDValue A (F i)))
  · simpa only [raisedSlot, dite_eq_right h, ite_eq_right h] using
      (evalMatrix_degree_cast p (show k i = raisedDegree k j i by simp [raisedDegree, h]) (F i))

private theorem eval_variations {m : ℕ} (p : M) (k : Fin m → ℕ)
    (A : SquareForms S (2*m) 1) (F : (i : Fin m) → SquareForms S (2*m) (k i)) :
    (∑ j, (-1 : ℝ)^precedingDegree k j •
      evalForm p _ (polarizedPfaffianValue (raisedDegree k j) (raisedSlot k A F j))) =
      ((2 : ℝ)^m * (m.factorial : ℝ))⁻¹ •
        variationalSum p k (fun i => evalMatrix p (F i)) (fun i => evalMatrix p (covariantDValue A (F i))) := by
  let c : ℝ := ((2 : ℝ)^m * (m.factorial : ℝ))⁻¹
  let X (σ : Equiv.Perm (Fin (2*m))) (i : Fin m) :=
    evalForm p (k i) (F i (σ (rowOfPair i)) (σ (columnOfPair i)))
  let Y (σ : Equiv.Perm (Fin (2*m))) (i : Fin m) :=
    evalMatrix p (covariantDValue A (F i)) (σ (rowOfPair i)) (σ (columnOfPair i))
  have ht (j : Fin m) (σ : Equiv.Perm (Fin (2*m))) :
      (List.ofFn fun i => evalForm p (raisedDegree k j i)
        (raisedSlot k A F j i (σ (rowOfPair i)) (σ (columnOfPair i)))).prod =
      productWithSlot (X σ) (Y σ) j := by
    unfold productWithSlot
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext i
    have h := congrArg (fun B : Matrix (Fin (2*m)) (Fin (2*m)) (ExteriorAt S p) =>
      B (σ (rowOfPair i)) (σ (columnOfPair i))) (eval_raisedSlot p k A F j i)
    by_cases hij : i = j
    · subst i
      simpa only [Y, ite_true, evalMatrix_apply, ite_eq_left rfl] using h
    · simpa only [X, ite_eq_right hij, evalMatrix_apply] using h
  simp only [polarizedPfaffianValue, map_smul, map_sum, eval_wedgeProduct, variationalSum]
  change (∑ j, (-1 : ℝ)^precedingDegree k j •
      c • ∑ σ, signReal σ • (List.ofFn fun i => evalForm p (raisedDegree k j i)
        (raisedSlot k A F j i (σ (rowOfPair i)) (σ (columnOfPair i)))).prod) =
    c • ∑ σ, signReal σ • ∑ j, (-1 : ℝ)^precedingDegree k j •
      productWithSlot (X σ) (Y σ) j
  simp_rw [ht, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro j _
  simp only [smul_smul]
  congr 1
  ring

end Variations

section Cancellation

open private rowOfPair columnOfPair from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.Pfaffian

private def columnReplacement {m : ℕ} {R : Type u}
    (F : Fin m → Matrix (Fin (2*m)) (Fin (2*m)) R)
    (σ : Equiv.Perm (Fin (2*m))) (b : Fin 2) (x : Fin (2*m)) (j : Fin m) : R :=
  if b = 0 then F j x (σ (columnOfPair j)) else F j (σ (rowOfPair j)) x

private theorem pairedProduct_replaced {m : ℕ} {R : Type u} [Ring R] [Algebra ℝ R]
    (F : Fin m → Matrix (Fin (2*m)) (Fin (2*m)) R) (σ : Equiv.Perm (Fin (2*m)))
    (j : Fin m) (b : Fin 2) (x : Fin (2*m)) :
    productWithSlot (fun i => F i (σ (rowOfPair i)) (σ (columnOfPair i)))
      (columnReplacement F σ b x) j =
    pairedProduct F (fun t => Pi.basisFun ℝ (Fin (2*m))
      (if t = pairEquiv m ⟨j,b⟩ then x else σ t)) := by
  rw [pairedProduct_apply]
  simp only [productWithSlot, pairBilinear_basis]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  have eqPair (c : Fin 2) :
      (pairEquiv m ⟨i,c⟩ = pairEquiv m ⟨j,b⟩) ↔ i = j ∧ c = b := by
    constructor
    · intro h
      have hh := (pairEquiv m).injective h
      exact ⟨congrArg Sigma.fst hh, congrArg (fun q : Σ _ : Fin m, Fin 2 => q.2) hh⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  rw [← pairEquiv_left i, ← pairEquiv_right i]
  simp only [eqPair]
  fin_cases b <;> by_cases h : i = j <;>
    simp [columnReplacement, h, pairEquiv_left, pairEquiv_right]

private def connectionCorrection {m : ℕ} (p : M) (k : Fin m → ℕ)
    (A : SquareForms S (2*m) 1) (F : (i : Fin m) → SquareForms S (2*m) (k i)) :
    Fin m → Matrix (Fin (2*m)) (Fin (2*m)) (ExteriorAt S p) :=
  fun s => Matrix.of fun i j => ∑ x,
    ((evalForm p 1 (A x i) * evalForm p (k s) (F s x j)) +
      (evalForm p 1 (A x j) * evalForm p (k s) (F s i x)))

private theorem correction_slots {m : ℕ} (p : M) (k : Fin m → ℕ)
    (A : SquareForms S (2*m) 1) (F : (i : Fin m) → SquareForms S (2*m) (k i))
    (σ : Equiv.Perm (Fin (2*m))) (j : Fin m) :
    (-1 : ℝ)^precedingDegree k j • productWithSlot
      (fun i => evalForm p (k i) (F i (σ (rowOfPair i)) (σ (columnOfPair i))))
      (fun i => connectionCorrection p k A F i (σ (rowOfPair i)) (σ (columnOfPair i))) j =
    ∑ b : Fin 2, ∑ x : Fin (2*m), evalForm p 1 (A x (σ (pairEquiv m ⟨j,b⟩))) *
      pairedProduct (fun s => evalMatrix p (F s)) (fun t => Pi.basisFun ℝ (Fin (2*m))
        (if t = pairEquiv m ⟨j,b⟩ then x else σ t)) := by
  let H := fun s => evalMatrix p (F s)
  let X := fun i => evalForm p (k i) (F i (σ (rowOfPair i)) (σ (columnOfPair i)))
  let Y := fun b x i =>
    evalForm p 1 (A x (σ (pairEquiv m ⟨j,b⟩))) * columnReplacement H σ b x i
  have h :
      connectionCorrection p k A F j (σ (rowOfPair j)) (σ (columnOfPair j)) =
      (∑ b : Fin 2, ∑ x : Fin (2*m), Y b x) j := by
    simp only [connectionCorrection, Matrix.of_apply, Finset.sum_apply, Fin.sum_univ_two,
      pairEquiv_left, pairEquiv_right, Y, columnReplacement, ite_true, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      H, evalMatrix_apply, Finset.sum_add_distrib]
  rw [productWithSlot_congr X _ _ j h, productWithSlot_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [productWithSlot_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact (shift_connection_factor p (A x (σ (pairEquiv m ⟨j,b⟩))) k
    (fun i => F i (σ (rowOfPair i)) (σ (columnOfPair i)))
    (columnReplacement H σ b x) j).trans
      (congrArg (evalForm p 1 (A x (σ (pairEquiv m ⟨j,b⟩))) * ·)
        (pairedProduct_replaced H σ j b x))

private theorem variationalSum_correction_zero {m : ℕ} (p : M) (k : Fin m → ℕ)
    (A : SquareForms S (2*m) 1) (F : (i : Fin m) → SquareForms S (2*m) (k i))
    (hA : isSkewValue A) :
    variationalSum p k (fun s => evalMatrix p (F s)) (connectionCorrection p k A F) = 0 := by
  classical
  let H := pairedProduct (fun s => evalMatrix p (F s))
  let e := Pi.basisFun ℝ (Fin (2*m))
  let Z := fun (σ : Equiv.Perm (Fin (2*m))) (i x : Fin (2*m)) =>
    evalForm p 1 (A x i) * H (fun t => (Function.update (⇑e) i (e x)) (σ t))
  have hσ (σ : Equiv.Perm (Fin (2*m))) :
      (∑ j, ∑ b : Fin 2, ∑ x : Fin (2*m), evalForm p 1 (A x (σ (pairEquiv m ⟨j,b⟩))) *
        H (fun t => e (if t = pairEquiv m ⟨j,b⟩ then x else σ t))) =
      ∑ i, ∑ x, Z σ i x := by
    rw [← Fintype.sum_sigma']
    apply Fintype.sum_equiv ((pairEquiv m).trans σ)
    intro q
    apply Finset.sum_congr rfl
    intro x _
    apply congrArg (evalForm p 1 (A x (σ (pairEquiv m q))) * ·)
    apply congrArg (⇑H)
    funext t
    change e (if t = pairEquiv m q then x else σ t) =
      Function.update (⇑e) (σ (pairEquiv m q)) (e x) (σ t)
    by_cases ht : t = pairEquiv m q
    · simp [ht]
    · rw [ite_eq_right ht, Function.update_of_ne (σ.injective.ne ht)]
  have hθ (σ : Equiv.Perm (Fin (2*m))) :
      (∑ j, (-1 : ℝ)^precedingDegree k j • productWithSlot
        (fun i => evalMatrix p (F i) (σ (rowOfPair i)) (σ (columnOfPair i)))
        (fun i => connectionCorrection p k A F i (σ (rowOfPair i)) (σ (columnOfPair i))) j) =
      ∑ i, ∑ x, Z σ i x := by
    refine Eq.trans (Finset.sum_congr rfl ?_) (hσ σ)
    intro j _
    exact correction_slots p k A F σ j
  unfold variationalSum
  simp only [hθ]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x _
  simp only [Z, ← mul_smul_comm, ← Finset.mul_sum]
  by_cases h : i = x
  · subst x
    have hz : evalForm p 1 (A i i) = 0 := by
      have he := congrArg (evalForm p 1) (hA i i)
      rw [map_neg (evalForm (S := S) p 1)] at he
      have hh : (2 : ℝ) • evalForm p 1 (A i i) = 0 := by
        refine (two_smul ℝ _).trans ((congrArg (fun x => x + evalForm p 1 (A i i)) he).trans ?_)
        exact neg_add_cancel _
      exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
    rw [hz, zero_mul]
  · have hz := H.alternatization.map_update_self (v := ⇑e) h
    rw [MultilinearMap.alternatization_apply] at hz
    simp only [MultilinearMap.domDomCongr_apply] at hz
    simp only [signReal, Int.cast_smul_eq_zsmul, ← Units.smul_def, hz, mul_zero]

theorem covariantLeibniz : covariantLeibnizType.{u} := by
  intro n a M _ S m k A F hA _ p
  change evalForm p _ (exteriorDerivativeValue S _ (polarizedPfaffianValue k F)) =
    ∑ j, (-1 : ℝ)^precedingDegree k j •
      evalForm p _ (polarizedPfaffianValue (raisedDegree k j) (raisedSlot k A F j))
  rw [eval_d_polarized, eval_variations]
  apply congrArg (((2 : ℝ)^m * (m.factorial : ℝ))⁻¹ • ·)
  have he :
      (fun i => evalMatrix p (covariantDValue A (F i))) =
        (fun i => evalMatrix p (matrixDValue (F i))) - connectionCorrection p k A F := by
    funext i
    apply Matrix.ext
    intro j l
    exact eval_commutator_entries p A (F i) hA j l
  rw [he, variationalSum_sub, variationalSum_correction_zero p k A F hA, sub_zero]

end Cancellation

section Gauge

/-- The degree-one product gauge law implies the curvature intertwining law.
The proof works before imposing orthogonality on the degree-zero matrix. -/
theorem curvature_gauge_product {r : ℕ} (A B : SquareForms S r 1) (Q : SquareForms S r 0)
    (h : matrixWedgeValue A Q + matrixDValue Q = matrixWedgeValue Q B) (p : M) :
    evalMatrix p (curvatureMatrixValue A) * evalMatrix p Q =
      evalMatrix p Q * evalMatrix p (curvatureMatrixValue B) := by
  let a := evalMatrix p A
  let b := evalMatrix p B
  let q := evalMatrix p Q
  let da := evalMatrix p (matrixDValue A)
  let db := evalMatrix p (matrixDValue B)
  let dq := evalMatrix p (matrixDValue Q)
  have h₁ : a*q + dq = q*b := calc
    a*q + dq = evalMatrix p (matrixWedgeValue A Q + matrixDValue Q) := by
      rw [map_add, evalMatrix_wedge p A Q]
    _ = evalMatrix p (matrixWedgeValue Q B) := congrArg (evalMatrix p) h
    _ = q*b := evalMatrix_wedge p Q B
  have h₂ : da*q - a*dq = dq*b + q*db := calc
    da*q - a*dq = evalMatrix p (matrixDValue (matrixWedgeValue A Q)) := by
      rw [evalMatrix_d_wedge p A Q]
      simp only [a, q, da, dq, pow_one, neg_one_smul, sub_eq_add_neg]
    _ = evalMatrix p (matrixDValue (matrixWedgeValue A Q + matrixDValue Q)) := by
      have h0 : matrixDValue (matrixDValue Q) = (0 : SquareForms S r 2) := matrixD_square Q
      exact congrArg (evalMatrix (k := 2) p) ((matrixD_add (matrixWedgeValue A Q)
        (matrixDValue Q)).trans ((congrArg (matrixDValue (matrixWedgeValue A Q) + ·) h0).trans
          (add_zero _))).symm
    _ = evalMatrix p (matrixDValue (matrixWedgeValue Q B)) := by rw [h]
    _ = dq*b + q*db := by
      rw [evalMatrix_d_wedge p Q B]
      simp only [b, q, db, dq, pow_zero, one_smul]
  change evalMatrix p (matrixDValue A + matrixWedgeValue A A) * evalMatrix p Q =
    evalMatrix p Q * evalMatrix p (matrixDValue B + matrixWedgeValue B B)
  rw [map_add, map_add, evalMatrix_wedge p A A, evalMatrix_wedge p B B]
  change (da+a*a)*q = q*(db+b*b)
  calc
    (da+a*a)*q = (da*q-a*dq) + a*(a*q+dq) := by noncomm_ring
    _ = (dq*b+q*db) + a*(q*b) := by rw [h₂, h₁]
    _ = q*db + (a*q+dq)*b := by noncomm_ring
    _ = q*(db+b*b) := by rw [h₁, mul_add, mul_assoc]

end Gauge

section Closure

open private rowOfPair columnOfPair from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.Pfaffian

private theorem polarized_zero_slot {m : ℕ} (k : Fin m → ℕ)
    (F : (i : Fin m) → SquareForms S (2*m) (k i)) (j : Fin m) (hj : F j = 0)
    (p : M) : evalForm p _ (polarizedPfaffianValue k F) = 0 := by
  simp only [polarizedPfaffianValue, map_smul, map_sum, eval_wedgeProduct]
  suffices h : ∀ σ : Equiv.Perm (Fin (2*m)), (List.ofFn fun i =>
    evalForm p (k i) (F i (σ (rowOfPair i)) (σ (columnOfPair i)))).prod = 0 by
    simp only [h, smul_zero, Finset.sum_const_zero]
  intro σ
  apply List.prod_eq_zero
  refine List.mem_ofFn.mpr ⟨j, ?_⟩
  rw [hj, Matrix.zero_apply, map_zero]

/-- The graded covariant Leibniz rule and Bianchi give closure in each frame. -/
theorem localClosed : localClosedType.{u} := by
  intro n a M _ S m A hA
  let Ω := curvatureMatrixValue A
  let k : Fin m → ℕ := fun _ => 2
  let F : (i : Fin m) → SquareForms S (2*m) (k i) := fun _ => Ω
  have hF : ∀ j, isSkewValue (F j) := fun _ => Geo0702.Euler.Pfaffian.curvatureMatrix_skew A hA
  have hz : covariantDValue A Ω = 0 := bianchi A
  have hd : ∀ p : M, evalForm p _ (exteriorDerivativeValue S _ (polarizedPfaffianValue k F)) = 0 := by
    intro p
    change valueAt p (exteriorDerivativeValue S _ (polarizedPfaffianValue k F)) = _
    rw [covariantLeibniz k A F hA hF p]
    apply Finset.sum_eq_zero
    intro j _
    have hj : raisedSlot k A F j j = 0 := by
      simp only [raisedSlot]
      change cast _ (covariantDValue A Ω) = _
      rw [hz]
      have castZero {r α β : ℕ} (h : α = β) :
          cast (congrArg (SquareForms S r) h) (0 : SquareForms S r α) = 0 := by
        cases h
        rfl
      exact castZero (show 2+1 = raisedDegree k j j by simp [raisedDegree, k])
    rw [show valueAt p (polarizedPfaffianValue (raisedDegree k j) (raisedSlot k A F j)) = 0 from
      polarized_zero_slot _ _ j hj p, smul_zero]
  apply eval_injective
  intro p
  let h : (∑ i, k i) = 2*m := by simp [k, Nat.mul_comm]
  change evalForm p _ (exteriorDerivativeValue S _ (((2 * Real.pi)^m)⁻¹ •
    cast (congrArg (smoothFormValue S) h) (polarizedPfaffianValue k F))) = _
  rw [map_smul, map_smul, eval_d_cast p h, hd, smul_zero, map_zero]

end Closure

end Geo0702.Euler.PfaffianLocalAlgebra
