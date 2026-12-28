import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BChernPoly
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BInvariant
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.PfaffianLocalAlgebra
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.Cartan
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.Chern
open Matrix Polynomial
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.PfaffianAlgebra
open InvariantData FormData InvariantRules
universe u
set_option maxHeartbeats 800000

theorem laws : lawsType := by
  intro ι κ R _ _ _ _ _ _ A B
  unfold total
  refine ⟨?_, ?_, ?_, fun _ => det_isEmpty, ?_⟩
  · rw [add_comm]
    simpa only [Matrix.map_one _ (map_zero C) (map_one C)] using
      natDegree_det_X_add_C_le (factor • A) 1
  · change evalRingHom (1 : R) _ = _
    rw [RingHom.map_det, map_add, map_one]
    congr 2
    ext i j
    change eval (1 : R) (X * C _) = _
    rw [eval_mul, eval_X, eval_C, one_mul]
  · rw [coeff_zero_eq_eval_zero, eval_det_add_X_smul, det_one, eval_one]
  · rw [fromBlocks_smul, fromBlocks_map, fromBlocks_smul, ← fromBlocks_one,
      fromBlocks_add]
    simp only [smul_zero, Matrix.map_zero _ (map_zero C), add_zero, det_fromBlocks_zero₂₁]

variable {n k : ℕ}

private theorem minorTensor (s : Finset (Fin n)) (hs : s.card = k) :
    ∃ T : MultilinearMap ℝ (fun _ : Fin k => Mat n) ℂ,
      ∀ A, T (fun _ => A) =
        ((factor • A).submatrix (Subtype.val : s → Fin n) Subtype.val).det := by
  let e : s ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using hs)
  let row (i : s) : Mat n →ₗ[ℝ] (s → ℂ) :=
    { toFun := fun A j => (factor • A) i j
      map_add' := by intros; funext j; simp [mul_add]
      map_smul' := by intros; funext j; simp [mul_left_comm] }
  let D := (detRowAlternating (n := s) (R := ℂ)).toMultilinearMap.restrictScalars ℝ
  exact ⟨(D.compLinearMap row).domDomCongr e, fun _ => rfl⟩

private theorem conjugate (g : (Mat n)ˣ) (A : Mat n) :
    total (g.val * A * g.inv) = total A := by
  let f : Mat n →+* Matrix (Fin n) (Fin n) ℂ[X] := C.mapMatrix
  let u := Units.map f.toMonoidHom g
  unfold total
  rw [← det_units_conj u (1 + X • (factor • A).map C)]
  change det (1 + X • f (factor • (g.val * A * g.inv))) =
    det (f g.val * (1 + X • f (factor • A)) * f g.inv)
  rw [mul_add, mul_one, add_mul, ← map_mul, g.val_inv, map_one,
    Matrix.mul_smul, Matrix.smul_mul, ← map_mul, ← map_mul,
    Matrix.mul_smul, Matrix.smul_mul]

theorem matrix : matrixType := by
  intro n k
  refine ⟨?_, conjugate⟩
  let S := (Finset.univ : Finset (Fin n)).powersetCard k
  choose T hT using fun s : S => minorTensor s.val (Finset.mem_powersetCard.mp s.prop).2
  refine ⟨Complex.reLm.compMultilinearMap (∑ s : S, T s), ?_⟩
  intro A hA
  have hf : star factor = -factor := by simp [factor, neg_div]
  have he : (factor • A)ᴴ = factor • A := by
    rw [conjTranspose_smul, hf, hA, neg_smul, smul_neg, neg_neg]
  change (((∑ s : S, T s) (fun _ => A)).re : ℂ) = _
  rw [total, coeff_det_one_add_X_smul_eq_sum_minors]
  conv_rhs => rw [← Finset.sum_attach]
  simp only [_root_.sum_apply, hT, Complex.re_sum, Complex.ofReal_sum,
    Finset.attach_eq_univ]
  apply Finset.sum_congr rfl
  intro s _
  apply Complex.conj_eq_iff_re.mp
  change star _ = _
  rw [← det_conjTranspose, conjTranspose_submatrix, he]

variable {d : ℕ} {G : Type u} [TopologicalSpace G] [Group G]
  {L : Manifold d .euclidean G} {H : LieStructure L}

private theorem evalCoordinates (Q : homogeneous H k) (z : Fin d → ℝ) :
    MvPolynomial.eval z (coordinates Q) =
      Q.val (∑ i, z i • lieBasisVector L i) := by
  rw [← BInvariant.polarization_diagonal,
    (polarization Q).map_sum (fun _ i => z i • lieBasisVector L i)]
  simp only [coordinates, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, map_prod,
    MvPolynomial.eval_C, MvPolynomial.eval_X]
  apply Finset.sum_congr rfl
  intro j _
  rw [(polarization Q).map_smul_univ (fun i => z (j i)) (fun i => lieBasisVector L (j i)),
    smul_eq_mul, mul_comm]
  rfl

private theorem evalGeneric (ρ : PrincipalLieAlgebra L →ₗ[ℝ] Mat n)
    (z : Fin d → ℝ) (k : ℕ) :
    MvPolynomial.eval (Complex.ofRealHom ∘ z) ((total (genericMatrix ρ)).coeff k) =
      (total (ρ (∑ i, z i • lieBasisVector L i))).coeff k := by
  simp only [total, coeff_det_one_add_X_smul_eq_sum_minors, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext a b
  change MvPolynomial.eval _ (factor • genericMatrix ρ a.val b.val) =
    factor • (∑ i, ρ (z i • lieBasisVector L i)) a.val b.val
  simp [genericMatrix, Matrix.sum_apply, MvPolynomial.smul_eq_C_mul]

theorem invariant : invariantType.{u} := by
  intro d n G _ _ L H ρ hρ hAd k
  obtain ⟨T, hT⟩ := (matrix (n := n) k).1
  let U := T.compLinearMap (fun _ => ρ)
  let q (x : PrincipalLieAlgebra L) := U (fun _ => x)
  have hq (x) : (q x : ℂ) = (total (ρ x)).coeff k := hT _ (hρ x)
  have hi (g x) : q (Ad L H g x) = q x := by
    obtain ⟨V,hV⟩ := hAd g x
    apply Complex.ofReal_injective
    rw [hq, hq, hV, conjugate]
  let Q : homogeneous H k := ⟨q, ⟨U, fun _ => rfl⟩, hi⟩
  refine ⟨Q, hq, ?_⟩
  apply MvPolynomial.funext_set (fun _ => Set.range Complex.ofRealHom)
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
  intro y hy
  choose z hz using fun i => hy i (Set.mem_univ i)
  rw [show y = Complex.ofRealHom ∘ z from (funext hz).symm,
    MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp, evalCoordinates, evalGeneric]
  exact hq _

open scoped IsMulCommutative

private theorem substitution {A : Type*} [Ring A] [Algebra ℝ A]
    (z : Fin d → A) (hz : ∀ i j, Commute (z i) (z j)) :
    ∃ φ : MvPolynomial (Fin d) ℝ →ₐ[ℝ] A, ∀ i, φ (MvPolynomial.X i) = z i := by
  let B := Algebra.adjoin ℝ (Set.range z)
  let : IsMulCommutative B := Algebra.isMulCommutative_adjoin ℝ (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact hz i j)
  let w (i : Fin d) : B := ⟨z i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  refine ⟨B.val.comp (MvPolynomial.aeval w), fun i => ?_⟩
  rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
  rfl

open Geo0702.Euler.PfaffianLocalAlgebra
open private eval_wedgeProduct from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.PfaffianLocalAlgebra
open SmoothManifolds Specs.Geo0702.Euler.ExteriorCalculus

private theorem evalShift {m k l : ℕ} {M : Type u} [TopologicalSpace M]
    {S : Manifold m .euclidean M} (x : M) (h : k = l) (α : smoothFormValue S k) :
    evalForm x _ (FormRules.shift h α) = evalForm x _ α := by cases h; rfl

theorem forms : formsType.{u} := by
  intro d m r G M _ _ _ L H S F hr x
  let z := fun i => evalForm x r (F i)
  have hz (i j) : Commute (z i) (z j) := by
    have h := ExteriorAlgebraResults.wedge_comm (TangentData.TangentSpace S x) r r
      ((F i).val x) ((F j).val x)
    rw [(hr.mul_right r).neg_one_pow, one_smul] at h
    exact h
  obtain ⟨φ, hφ⟩ := substitution z hz
  refine ⟨φ, hφ, ?_⟩
  intro k Q
  change φ (coordinates Q) = evalForm x _ (evenEval (S := S) Q F)
  simp only [coordinates, evenEval, evalShift, polarizedForm, multilinearWedge, map_sum,
    map_smul, eval_wedgeProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [← List.prod_ofFn, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, hφ, z]

end JointTopology.Bundles.Chern
