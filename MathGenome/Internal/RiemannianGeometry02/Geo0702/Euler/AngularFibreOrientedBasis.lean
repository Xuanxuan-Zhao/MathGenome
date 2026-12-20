import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularFibreOrientedBasis
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
import Batteries.Tactic.OpenPrivate

/-! Orthonormal coordinates and the outward-first determinant on a unit fibre. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Geo0702.Euler.AngularFibreOrientedBasis

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open SmoothManifolds.ModelData SmoothManifolds.BundleData
open Specs.Geo0702.Euler.AngularForm
open P202.ConnectionData

universe u v

section OrthonormalCoordinates

variable {r : ℕ} {V : Type u} [AddCommGroup V] [Module ℝ V]
  (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (e : Module.Basis (Fin r) ℝ V)
  (he : ∀ i j, g (e i) (e j) = if i = j then 1 else 0)

include he
theorem pairing_basis (x : V) (j : Fin r) : g x (e j) = e.repr x j := by
  conv_lhs => rw [← e.sum_repr x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem pairing_eq_sum (x y : V) :
    g x y = ∑ j, e.repr x j * e.repr y j := by
  conv_lhs => rw [← e.sum_repr y]
  simp only [map_sum, map_smul, smul_eq_mul, pairing_basis g e he, mul_comm]

/-- The positive orthonormal change-of-basis matrix has determinant one. -/
theorem det_of_positive_orthonormal_change (f : Module.Basis (Fin r) ℝ V)
    (hf : ∀ i j, g (f i) (f j) = if i = j then 1 else 0)
    (ho : e.orientation = f.orientation) :
    (e.toMatrix f).det = 1 := by
  have hp : 0 < (e.toMatrix f).det := by
    rw [← Module.Basis.det_apply]
    exact (Module.Basis.orientation_eq_iff_det_pos e f).mp ho
  have hm : (e.toMatrix f).transpose * e.toMatrix f = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ k, e.repr (f i) k * e.repr (f j) k) = _
    rw [← pairing_eq_sum g e he, hf, Matrix.one_apply]
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
  nlinarith

end OrthonormalCoordinates

section UnitCoordinates

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

private def asGlobalSmooth (f : M → ℝ) (hf : SmoothOnBase S f Set.univ) :
    GlobalSmooth S :=
  ⟨f, (SmoothManifolds.mem_globalSmoothAlgebra_iff S f).mpr
    (fun p => (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr (hf p (Set.mem_univ _)))⟩

private def derivativeOnFunctions (p : M) (v : TangentSpace S p) : GlobalSmooth S →ₗ[ℝ] ℝ :=
  v.val.comp (SmoothManifolds.globalToGerm S p).toLinearMap

private theorem derivativeOnFunctions_apply (p : M) (v : TangentSpace S p) (f : GlobalSmooth S) :
    derivativeOnFunctions p v f = scalarDerivative S f.val p v :=
  (P202.Geometry.ConnectionForms.scalarDerivative_representative _ f p
    Filter.EventuallyEq.rfl v).symm

/-- Differentiating the unit-norm equation gives the orthogonality of every
coordinate tangent vector to the radius. -/
theorem derivative_unit_coordinates (f : Fin r → M → ℝ)
    (hf : ∀ i, SmoothOnBase S (f i) Set.univ)
    (hu : ∀ p, ∑ i, f i p * f i p = 1)
    (p : M) (v : TangentSpace S p) :
    ∑ i, f i p * scalarDerivative S (f i) p v = 0 := by
  let F (i : Fin r) := asGlobalSmooth (f i) (hf i)
  let D := derivativeOnFunctions p v
  have hnorm : ∑ i, F i * F i = (1 : GlobalSmooth S) := by
    apply Subtype.ext
    funext q
    change ((globalSmoothAlgebra S).val (∑ i, F i * F i)) q = 1
    rw [map_sum, Finset.sum_apply]
    exact hu q
  have hd := congrArg D hnorm
  have h1 : D 1 = 0 := by
    change v.val ((SmoothManifolds.globalToGerm S p) 1) = 0
    rw [map_one]
    exact SmoothManifolds.derivation_kills_constants (germEvaluation S p) v 1
  rw [map_sum, h1] at hd
  have hs (i : Fin r) : D (F i * F i) = 2 * (f i p * scalarDerivative S (f i) p v) := by
    change v.val (SmoothManifolds.globalToGerm S p (F i * F i)) = _
    rw [map_mul, v.property]
    change f i p * D (F i) + f i p * D (F i) = _
    rw [derivativeOnFunctions_apply]
    change f i p * scalarDerivative S (f i) p v + f i p * scalarDerivative S (f i) p v = _
    ring
  simp only [hs, ← Finset.mul_sum] at hd
  linarith

end UnitCoordinates

section AreaInvariance

open SmoothManifolds.BundleMetricData

variable {n m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
  {B : SmoothVectorBundle S (2*m) ι E} {g : SmoothFiberMetric B}
  {p : M} [TopologicalSpace (E p)]
  {Q : SmoothManifold (2*m-1) .euclidean (UnitFibre g p)}

omit [TopologicalSpace (E p)] in
private theorem unitCoordinate_change (e f : Module.Basis (Fin (2*m)) ℝ (E p))
    (i : Fin (2*m)) (z : UnitFibre g p) :
    unitCoordinate e i z = ∑ j, (e.toMatrix f) i j * unitCoordinate f j z := by
  change e.repr z.val i = ∑ j, e.repr (f j) i * f.repr z.val j
  conv_lhs => rw [← f.sum_repr z.val]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm]

/-- The outward-first area determinant is unchanged by a positive
orthonormal change of the original fibre basis. -/
theorem sphericalArea_eq_of_positive_orthonormal (hm : 0 < m)
    (e f : Module.Basis (Fin (2*m)) ℝ (E p))
    (he : ∀ i j, g.form p (e i) (e j) = if i = j then 1 else 0)
    (hf : ∀ i j, g.form p (f i) (f j) = if i = j then 1 else 0)
    (ho : e.orientation = f.orientation)
    (hse : ∀ i, SmoothOnBase Q (unitCoordinate e i) Set.univ)
    (hsf : ∀ i, SmoothOnBase Q (unitCoordinate f i) Set.univ)
    (z : UnitFibre g p) (V : Fin (2*m-1) → TangentSpace Q z) :
    sphericalArea hm Q e z V = sphericalArea hm Q f z V := by
  let H := e.toMatrix f
  have hder (i : Fin (2*m)) (w : TangentSpace Q z) :
      scalarDerivative Q (unitCoordinate e i) z w =
        ∑ j, H i j * scalarDerivative Q (unitCoordinate f j) z w := by
    let A := asGlobalSmooth (unitCoordinate e i) (hse i)
    let F (j : Fin (2*m)) := asGlobalSmooth (unitCoordinate f j) (hsf j)
    have heq : A = ∑ j, H i j • F j := by
      apply Subtype.ext
      funext x
      change unitCoordinate e i x = ((globalSmoothAlgebra Q).val (∑ j, H i j • F j)) x
      rw [map_sum, Finset.sum_apply]
      exact unitCoordinate_change e f i x
    have hd := congrArg (derivativeOnFunctions z w) heq
    simp only [map_sum, map_smul, smul_eq_mul, derivativeOnFunctions_apply] at hd
    exact hd
  let C (b : Module.Basis (Fin (2*m)) ℝ (E p)) : Matrix (Fin (2*m)) (Fin (2*m)) ℝ :=
    Matrix.of fun i j => Fin.cases (unitCoordinate b i z)
      (fun k => scalarDerivative Q (unitCoordinate b i) z (V k))
      (Fin.cast (by omega : 2*m = (2*m-1)+1) j)
  change (C e).det = (C f).det
  have hC : C e = H * C f := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [C, Matrix.of_apply]
    generalize Fin.cast (by omega : 2*m = (2*m-1)+1) j = k
    cases k using Fin.cases
    · exact unitCoordinate_change e f i z
    · exact hder i _
  rw [hC, Matrix.det_mul, det_of_positive_orthonormal_change (g.form p) e he f hf ho, one_mul]

end AreaInvariance

section AdaptedBasis

open private normalizedBasis normalizedBasis_ortho normalizedBasis_apply gramVector gramVector_eq
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames

variable {V : Type u} [AddCommGroup V] [Module ℝ V] {r : ℕ}

private theorem det_replace_column (e : Module.Basis (Fin r) ℝ V) (j : Fin r) (w : V) :
    e.det (Function.update e j w) = e.repr w j := by
  rw [Module.Basis.det_apply, Module.Basis.toMatrix_update, Module.Basis.toMatrix_self]
  have h (k : Fin r) : ∑ i : Fin r, e.repr w i • (1 : Matrix (Fin r) (Fin r) ℝ) k i =
      e.repr w k := by simp [Matrix.one_apply, smul_eq_mul]
  conv_lhs => rw [← funext h]
  rw [Matrix.det_updateCol_sum, Matrix.det_one, smul_eq_mul, mul_one]

/-- A unit vector can be the first member of a positive orthonormal basis.
When needed, changing the sign of a later member corrects the orientation. -/
theorem exists_positive_orthonormal_basis_first (h : 1 < r)
    (g : LinearMap.BilinForm ℝ V) (hs : ∀ x y, g x y = g y x)
    (hp : ∀ x ≠ 0, 0 < g x x) (e : Module.Basis (Fin r) ℝ V)
    (o : Orientation ℝ V (Fin r)) (w : V) (hw : g w w = 1) :
    ∃ b : Module.Basis (Fin r) ℝ V,
      b ⟨0, by omega⟩ = w ∧ b.orientation = o ∧ ∀ i j, g (b i) (b j) = if i = j then 1 else 0 := by
  classical
  letI : NeZero r := ⟨by omega⟩
  have hw₀ : w ≠ 0 := by
    intro hz
    simp [hz] at hw
  obtain ⟨j, hj⟩ : ∃ j, e.repr w j ≠ 0 := by
    by_contra! he
    exact hw₀ (e.repr.injective (Finsupp.ext (by simpa using he)))
  let e' := e.reindex (Equiv.swap j 0)
  have hrepr : e'.repr w 0 = e.repr w j := by
    rw [Module.Basis.repr_reindex_apply]
    simp
  let f := Function.update (e' : Fin r → V) 0 w
  have hdet : (e'.toMatrix f).det ≠ 0 := by
    rw [← Module.Basis.det_apply, det_replace_column, hrepr]
    exact hj
  have hli : LinearIndependent ℝ f := by
    have hc : (e'.toMatrix f).col = fun i => e'.equivFun (f i) := rfl
    have hi := Matrix.linearIndependent_cols_of_det_ne_zero hdet
    rw [hc] at hi
    exact hi.of_comp e'.equivFun.toLinearMap
  let _ := e.finiteDimensional_of_finite
  let hdim := (Module.finrank_eq_card_basis e).symm
  let b := basisOfLinearIndependentOfCardEqFinrank' f hli hdim
  have hb : (b : Fin r → V) = f := coe_basisOfLinearIndependentOfCardEqFinrank' f hli hdim
  let c := normalizedBasis g hs hp b
  have hc₀ : c 0 = w := by
    have hb₀ : b 0 = w := by rw [show b 0 = f 0 from congrFun hb 0]; simp [f]
    have hg : gramVector g hs hp b 0 = b 0 := by
      rw [gramVector_eq, show Finset.Iio (0 : Fin r) = ∅ from
        Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => Fin.not_lt_zero i (Finset.mem_Iio.mp hi)),
        Finset.sum_empty, sub_zero]
    change normalizedBasis g hs hp b 0 = w
    rw [normalizedBasis_apply, hg, hb₀, hw, Real.sqrt_one, inv_one, one_smul]
  have hc (i j : Fin r) : g (c i) (c j) = if i = j then 1 else 0 :=
    normalizedBasis_ortho g hs hp b i j
  obtain hpos | hneg := c.orientation_eq_or_eq_neg o
  · exact ⟨c, hc₀, hpos.symm, hc⟩
  · let l : Fin r := ⟨1, h⟩
    let hsign : Fin r → ℝˣ := Function.update 1 l (-1)
    have hl : (0 : Fin r) ≠ l := by intro h; have := congrArg Fin.val h; simp [l] at this
    refine ⟨c.unitsSMul hsign, ?_, ?_, ?_⟩
    · rw [Module.Basis.unitsSMul_apply]
      simp [hsign, hl, hc₀]
    · rw [show (c.unitsSMul hsign).orientation = -c.orientation from c.orientation_neg_single l,
        hneg]
    · intro i j
      simp only [Module.Basis.unitsSMul_apply, Units.smul_def, map_smul, LinearMap.smul_apply,
        smul_eq_mul, hc]
      by_cases hij : i = j
      · subst j
        by_cases hil : i = l <;> simp [hsign, hil]
      · simp [hij]

end AdaptedBasis

end Geo0702.Euler.AngularFibreOrientedBasis
