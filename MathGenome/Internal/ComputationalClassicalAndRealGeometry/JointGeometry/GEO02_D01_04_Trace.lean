import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D01_04_Trace
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_InvariantDefs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown

namespace JointGeometry.GEO02.Invariants

open MvPolynomial Module
open scoped PowerSeries Polynomial

noncomputable section

variable {k : Type*} [Field k] {n : ℕ}

@[simp]
theorem degreeSubstitution_apply_val (M : Matrix (Fin n) (Fin n) k) (d : ℕ)
    (p : degreePiece k n d) : (degreeSubstitution M d p).val = substitution M p.val :=
  rfl

theorem substitution_one : substitution (1 : Matrix (Fin n) (Fin n) k) = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro j
  classical
  simp [Matrix.one_apply]

theorem substitution_mul (M N : Matrix (Fin n) (Fin n) k) :
    substitution (M * N) = (substitution M).comp (substitution N) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [substitution_X, AlgHom.comp_apply, map_sum, map_smul, Matrix.mul_apply,
    Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

@[simp]
theorem degreeSubstitution_one (d : ℕ) :
    degreeSubstitution (1 : Matrix (Fin n) (Fin n) k) d = 1 := by
  ext p : 1
  exact Subtype.ext (by simp [substitution_one])

theorem degreeSubstitution_mul (M N : Matrix (Fin n) (Fin n) k) (d : ℕ) :
    degreeSubstitution (M * N) d = degreeSubstitution M d * degreeSubstitution N d := by
  ext p : 1
  exact Subtype.ext (by simp [substitution_mul, Module.End.mul_apply])

/-- Exponent vectors indexing the monomials in a homogeneous component. -/
private abbrev DegreeExponents (n d : ℕ) := {a : Fin n →₀ ℕ // a.degree = d}

private theorem degreeExponents_mem (d : ℕ) (a : Fin n →₀ ℕ) :
    a ∈ Finset.finsuppAntidiag Finset.univ d ↔ a.degree = d := by
  simp [Finsupp.degree_eq_sum]

@[instance_reducible] private def degreeExponentsFintype (n d : ℕ) : Fintype (DegreeExponents n d) :=
  Fintype.ofFinset (Finset.finsuppAntidiag Finset.univ d) (degreeExponents_mem d)

private def degreeBasis (d : ℕ) : Basis (DegreeExponents n d) k (degreePiece k n d) :=
  (MvPolynomial.basisRestrictSupport k {a : Fin n →₀ ℕ | a.degree = d}).map
    (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported (Fin n) k d).symm)

private theorem degreeBasis_repr (d : ℕ) (p : degreePiece k n d) (a : DegreeExponents n d) :
    (degreeBasis d).repr p a = p.val.coeff a.val := rfl

private theorem degreeBasis_val (d : ℕ) (a : DegreeExponents n d) :
    ((degreeBasis (k := k) d) a).val = monomial a.val 1 := by
  classical
  rw [degreeBasis, Basis.map_apply, ← Basis.repr_symm_single_one]
  apply MvPolynomial.ext
  intro e
  change ((Finsupp.supportedEquivFinsupp (R := k) {a : Fin n →₀ ℕ | a.degree = d}).symm
    (Finsupp.single a (1 : k))).val e = (monomial a.val (1 : k)).coeff e
  rw [Finsupp.supportedEquivFinsupp_symm_single]
  rfl

private theorem trace_degreeSubstitution (M : Matrix (Fin n) (Fin n) k) (d : ℕ) :
    LinearMap.trace k _ (degreeSubstitution M d) =
      ∑ a ∈ Finset.finsuppAntidiag Finset.univ d,
        (substitution M (monomial a 1)).coeff a := by
  classical
  let := degreeExponentsFintype n d
  rw [LinearMap.trace_eq_matrix_trace k (degreeBasis d)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, degreeBasis_repr,
    degreeSubstitution_apply_val, degreeBasis_val]
  exact (Finset.sum_subtype _ (degreeExponents_mem d)
    (fun a => (substitution M (monomial a 1)).coeff a)).symm

private theorem map_substitution {K : Type*} [Field K] (f : k →+* K)
    (M : Matrix (Fin n) (Fin n) k) (p : MvPolynomial (Fin n) k) :
    MvPolynomial.map f (substitution M p) = substitution (M.map f) (MvPolynomial.map f p) := by
  simp only [substitution, aeval_eq_eval₂Hom, map_eval₂Hom, eval₂Hom_map_hom,
    algebraMap_eq, map_sum, smul_eq_C_mul, map_mul, map_C, map_X, Matrix.map_apply]
  congr 2
  ext x
  simp

private theorem map_trace_degreeSubstitution {K : Type*} [Field K] (f : k →+* K)
    (M : Matrix (Fin n) (Fin n) k) (d : ℕ) :
    f (LinearMap.trace k _ (degreeSubstitution M d)) =
      LinearMap.trace K _ (degreeSubstitution (M.map f) d) := by
  rw [trace_degreeSubstitution, trace_degreeSubstitution, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← coeff_map, map_substitution, map_monomial, map_one]

private theorem denominator_as_det (M : Matrix (Fin n) (Fin n) k) :
    (↑(molienDenominator M) : PowerSeries k) =
      Matrix.det (1 - (PowerSeries.X : PowerSeries k) • M.map PowerSeries.C) := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, molienDenominator, RingHom.map_det,
    map_sub, map_one]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  simp only [Matrix.sub_apply]
  congr 1
  change Polynomial.coeToPowerSeries.ringHom (Polynomial.X * Polynomial.C (M i j)) =
    PowerSeries.X * PowerSeries.C (M i j)
  rw [map_mul, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Polynomial.coe_C]

private theorem map_denominator {K : Type*} [Field K] (f : k →+* K)
    (M : Matrix (Fin n) (Fin n) k) :
    PowerSeries.map f (↑(molienDenominator M) : PowerSeries k) =
      ↑(molienDenominator (M.map f)) := by
  rw [denominator_as_det, denominator_as_det, RingHom.map_det, map_sub, map_one]
  congr 1
  ext i j
  simp [Matrix.smul_apply, smul_eq_mul, PowerSeries.map_X, PowerSeries.map_C]

private theorem trace_diagonal (eigenvalue : Fin n → k) (d : ℕ) :
    LinearMap.trace k _ (degreeSubstitution (Matrix.diagonal eigenvalue) d) =
      ∑ a ∈ Finset.finsuppAntidiag Finset.univ d, ∏ i, eigenvalue i ^ a i := by
  rw [trace_degreeSubstitution]
  apply Finset.sum_congr rfl
  intro a _
  have hx (j : Fin n) : substitution (Matrix.diagonal eigenvalue) (X j) = eigenvalue j • X j := by
    classical
    simp [Matrix.diagonal_apply]
  have hprod : ∏ i ∈ a.support, eigenvalue i ^ a i = ∏ i, eigenvalue i ^ a i := by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  have hsub : substitution (Matrix.diagonal eigenvalue) (monomial a 1) =
      C (∏ i ∈ a.support, eigenvalue i ^ a i) * monomial a 1 := by
    conv_lhs => rw [← prod_X_pow_eq_monomial]
    simp only [map_prod, map_pow, hx, smul_eq_C_mul, mul_pow, Finset.prod_mul_distrib]
    rw [← prod_X_pow_eq_monomial]
  rw [hsub, coeff_C_mul, coeff_monomial]
  simp [hprod]

private theorem denominator_diagonal (eigenvalue : Fin n → k) :
    (↑(molienDenominator (Matrix.diagonal eigenvalue)) : PowerSeries k) =
      ∏ i, (1 - PowerSeries.C (eigenvalue i) * PowerSeries.X) := by
  rw [denominator_as_det, ← Matrix.det_diagonal]
  congr 1
  ext i j
  by_cases h : i = j
  · subst j
    simp [mul_comm]
  · simp [h]

private theorem trace_identity_diagonal (eigenvalue : Fin n → k) :
    PowerSeries.mk (fun d => LinearMap.trace k _ (degreeSubstitution (Matrix.diagonal eigenvalue) d)) *
      (↑(molienDenominator (Matrix.diagonal eigenvalue)) : PowerSeries k) = 1 := by
  let geom (a : k) : PowerSeries k := PowerSeries.rescale a (PowerSeries.mk 1)
  have hgeom (a : k) : geom a * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
    simpa only [geom, map_mul, map_sub, map_one, PowerSeries.rescale_X] using
      congrArg (PowerSeries.rescale a) (PowerSeries.mk_one_mul_one_sub_eq_one k)
  have hseries : PowerSeries.mk (fun d =>
      LinearMap.trace k _ (degreeSubstitution (Matrix.diagonal eigenvalue) d)) = ∏ i, geom (eigenvalue i) := by
    apply PowerSeries.ext
    intro d
    rw [PowerSeries.coeff_mk, trace_diagonal, PowerSeries.coeff_prod]
    simp [geom, PowerSeries.coeff_rescale]
  rw [hseries, denominator_diagonal, ← Finset.prod_mul_distrib]
  simp [hgeom]

private theorem trace_similar (M P D Q : Matrix (Fin n) (Fin n) k)
    (hM : M = P * D * Q) (hQP : Q * P = 1) (d : ℕ) :
    LinearMap.trace k _ (degreeSubstitution M d) =
      LinearMap.trace k _ (degreeSubstitution D d) := by
  rw [hM, degreeSubstitution_mul, degreeSubstitution_mul, LinearMap.trace_mul_cycle,
    ← degreeSubstitution_mul, hQP, degreeSubstitution_one, one_mul]

private theorem denominator_similar (M P D Q : Matrix (Fin n) (Fin n) k)
    (hM : M = P * D * Q) (hPQ : P * Q = 1) :
    (↑(molienDenominator M) : PowerSeries k) = ↑(molienDenominator D) := by
  let F := (PowerSeries.C (R := k)).mapMatrix (m := Fin n)
  let X := (PowerSeries.X : PowerSeries k)
  have hPQ' : F P * F Q = 1 := by rw [← map_mul, hPQ, map_one]
  have h :
      1 - X • F M = F P * (1 - X • F D) * F Q := by
    rw [mul_sub, sub_mul, mul_one, hPQ', mul_smul_comm, smul_mul_assoc,
      ← map_mul, ← map_mul, ← hM]
  rw [denominator_as_det, denominator_as_det]
  change Matrix.det (1 - X • F M) = Matrix.det (1 - X • F D)
  rw [h, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hPQ',
    Matrix.det_one, one_mul]

private theorem exists_similar_diagonal [CharZero k] [IsAlgClosed k]
    (M : Matrix (Fin n) (Fin n) k) {m : ℕ} (hm : 0 < m) (hM : M ^ m = 1) :
    ∃ (P Q : Matrix (Fin n) (Fin n) k) (eigenvalue : Fin n → k),
      P * Q = 1 ∧ Q * P = 1 ∧ M = P * Matrix.diagonal eigenvalue * Q := by
  classical
  -- A finite-order operator has separable minimal polynomial in characteristic zero.
  let std := Pi.basisFun k (Fin n)
  let f : Module.End k (Fin n → k) := Matrix.toLinAlgEquiv std M
  have hf : f ^ m = 1 := by rw [← map_pow, hM, map_one]
  let p : k[X] := Polynomial.X ^ m - Polynomial.C 1
  have hp : Polynomial.aeval f p = 0 := by simp [p, hf]
  have hsep : (minpoly k f).Separable :=
    (Polynomial.separable_X_pow_sub_C (1 : k) (Nat.cast_ne_zero.mpr hm.ne') one_ne_zero).of_dvd
      (minpoly.dvd k f hp)
  have hs := Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree (minpoly.aeval k f)
  let s : Set (Fin n → k) := {w | ∃ a : k, w ∈ f.eigenspace a}
  have hspan : ⊤ ≤ Submodule.span k s := by
    rw [← hs.iSup_eigenspace_eq_top]
    exact iSup_le fun a w hw => Submodule.subset_span ⟨a, hw⟩
  let b := Basis.ofSpan hspan
  let := FiniteDimensional.fintypeBasisIndex b
  have hdim : Module.finrank k (Fin n → k) = n := by simp
  have hcard := (Module.finrank_eq_card_basis b).symm.trans hdim
  let c := b.reindex (Fintype.equivFinOfCardEq hcard)
  have hvec (i : Fin n) : ∃ a : k, f (c i) = a • c i := by
    have hi : c i ∈ Set.range b := by
      change b.reindex (Fintype.equivFinOfCardEq hcard) i ∈ Set.range b
      rw [Basis.reindex_apply]
      exact Set.mem_range_self _
    obtain ⟨a, ha⟩ := Basis.ofSpan_subset hspan hi
    exact ⟨a, Module.End.mem_eigenspace_iff.mp ha⟩
  choose eigenvalue heigen using hvec
  have hdiag : LinearMap.toMatrix c c f = Matrix.diagonal eigenvalue := by
    ext i j
    simp only [LinearMap.toMatrix_apply, heigen, map_smul, Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp_all [eq_comm]
  refine ⟨std.toMatrix c, c.toMatrix std, eigenvalue, Basis.toMatrix_mul_toMatrix_flip _ _,
    Basis.toMatrix_mul_toMatrix_flip _ _, ?_⟩
  rw [← hdiag, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  exact (LinearMap.toMatrix_toLin std std M).symm

/-- The trace series of a finite-group matrix acting by homogeneous substitution. -/
theorem traceSeries {k : Type*} [Field k] [CharZero k] {n : ℕ} {G : Type*} [Group G] [Finite G]
    (A : MatrixRepresentation k n G) (g : G) :
    PowerSeries.mk (fun d => LinearMap.trace k (degreePiece k n d) (degreeSubstitution (A g) d)) =
      (↑(molienDenominator (A g)) : PowerSeries k)⁻¹ := by
  let K := AlgebraicClosure k
  let f : k →+* K := algebraMap k K
  let M := A g
  obtain ⟨m, hm, hg⟩ := (isOfFinOrder_of_finite g).exists_pow_eq_one
  have hM : ((f.mapMatrix (m := Fin n)) M) ^ m = 1 := by
    rw [← map_pow, show M ^ m = 1 by rw [← map_pow, hg, map_one], map_one]
  obtain ⟨P, Q, eigenvalue, hPQ, hQP, hsim⟩ :=
    exists_similar_diagonal (M.map f) hm hM
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).2
  -- Descend the product identity using injectivity on each coefficient.
  apply PowerSeries.map_injective f f.injective
  rw [map_mul, map_one, map_denominator]
  have hseries : PowerSeries.map f (PowerSeries.mk
      (fun d => LinearMap.trace k _ (degreeSubstitution M d))) =
      PowerSeries.mk (fun d => LinearMap.trace K _
        (degreeSubstitution (Matrix.diagonal eigenvalue) d)) := by
    apply PowerSeries.ext
    intro d
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      map_trace_degreeSubstitution, trace_similar _ _ _ _ hsim hQP]
  rw [hseries, denominator_similar _ _ _ _ hsim hPQ]
  exact trace_identity_diagonal eigenvalue

end

end JointGeometry.GEO02.Invariants
