import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.MonomialRank
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.CompanionLoop
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.LinearLoop
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.MonomialRank
open Specs.IndexGeometry.AN10.BasedLoop Specs.IndexGeometry.AN10.CompanionLoop
open D01.LinearLoop Matrix
open Riesz hiding blocks
open scoped Matrix.Norms.L2Operator
open private R BR B affine from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.CompanionLoop
open private orthogonalize from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.LinearLoop
open private ban from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.RieszCut

variable {d k : ℕ}

private def small (X : Blocks ℂ 1 d) : Mat ℂ (d+1) :=
  Matrix.of fun i j => X i j 0 0

private lemma reduceDet (X : Blocks ℂ 1 d) :
    (flatten ℂ 1 d X).det = (small X).det := by
  let e := (splitIndex d 1).trans finSumFinEquiv
  let Y : Matrix (Fin (d+1) × Fin 1) (Fin (d+1) × Fin 1) ℂ :=
    Matrix.of fun i j => X i.1 j.1 i.2 j.2
  change (Matrix.reindex e e Y).det = _
  rw [det_reindex_self, ← det_submatrix_equiv_self
    (Equiv.prodUnique (Fin (d+1)) (Fin 1)).symm Y]
  rfl

private lemma detR (d : ℕ) (z : ℂ) : (flatten ℂ 1 d (R ℂ 1 d z)).det = 1 := by
  rw [reduceDet, det_of_isLowerTriangular]
  · simp [small, R]
  · intro i j h
    change i < j at h
    simp [small, R, not_le.mpr h]

theorem detPencil (hk : k ≤ d) (z : ℂ) : (pencil d k z).det = z^k := by
  let X := blocks d (coeff k) z * R ℂ 1 d z
  have row (i : Fin d) (j : Fin (d+1)) :
      small X i.succ j = if i.succ = j then 1 else 0 := by
    change (B ℂ 1 d z * R ℂ 1 d z) i.succ j 0 0 = _
    rw [BR]
    split <;> simp_all [Matrix.one_apply]
  have top : small X 0 0 = z^k := by
    change (blocks d (coeff k) z * R ℂ 1 d z) 0 0 0 0 = _
    rw [Matrix.mul_apply, Finset.sum_eq_single (⟨k, by omega⟩ : Fin (d+1))]
    · simp [blocks, coeff, R]
    · intro i _ hi
      have h : i.val ≠ k := fun e => hi (Fin.ext e)
      simp [blocks, coeff, h]
    · simp
  unfold pencil companion
  rw [← mul_one (det _), ← detR d z, ← det_mul, ← map_mul, reduceDet]
  change (small X).det = _
  rw [det_of_isUpperTriangular]
  · rw [Fin.prod_univ_succ, top]
    simp [row]
  · intro i j h
    change j < i at h
    cases i using Fin.cases with
    | zero => exact False.elim (Fin.not_lt_zero _ h)
    | succ i => rw [row, ite_eq_right (ne_of_gt h)]

theorem normalize (hk : k ≤ d) (z : ℂ) :
    pencil d k z * Ring.inverse (pencil d k 1) = 1 + (z-1) • slope d k := by
  have hu : IsUnit (pencil d k 1) := by
    rw [isUnit_iff_isUnit_det, detPencil hk, one_pow]
    exact isUnit_one
  have h : pencil d k z = pencil d k 1 + (z-1) • (pencil d k 1 - pencil d k 0) :=
    affine _ _ _
  rw [h, add_mul, smul_mul_assoc, Ring.mul_inverse_cancel _ hu]
  rfl

theorem detSlope (hk : k ≤ d) (z : ℂ) :
    (1 + (z-1) • slope d k).det = z^k := by
  rw [← normalize hk, det_mul, ← nonsing_inv_eq_ringInverse, det_nonsing_inv,
    detPencil hk, detPencil hk, one_pow, Ring.inverse_one, mul_one]

open Polynomial

theorem rootsSlope (hk : k ≤ d) :
    (slope d k).charpoly.roots =
      Multiset.replicate k 1 + Multiset.replicate (1+d*1-k) 0 := by
  let n := 1+d*1
  have hn : k ≤ n := by simp only [n, mul_one]; omega
  have hc : (slope d k).charpoly = (X - C 1)^k * X^(n-k) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply ((Set.finite_singleton (0 : ℂ)).infinite_compl).mono
    intro t ht
    change t ≠ 0 at ht
    change Polynomial.eval t _ = Polynomial.eval t _
    have e : scalar (Fin n) t - slope d k =
        t • (1 + ((1 - t⁻¹) - 1) • slope d k) := by
      have es : scalar (Fin n) t = t • (1 : Mat ℂ n) := by
        ext i j
        by_cases h : i = j <;> simp [scalar_apply, h]
      rw [es, smul_add, smul_smul, show t * (1 - t⁻¹ - 1) = -1 by field_simp; ring,
        neg_one_smul, sub_eq_add_neg]
    rw [eval_charpoly, e, det_smul, detSlope hk, Fintype.card_fin, eval_mul,
      eval_pow, eval_sub, eval_X, eval_C, eval_pow, eval_X]
    rw [show 1 - t⁻¹ = (t-1)/t by field_simp, div_pow,
      show t^n = t^k * t^(n-k) by rw [← pow_add, Nat.add_sub_of_le hn]]
    field_simp
  rw [hc, roots_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ X_ne_zero)),
    roots_pow, roots_pow, roots_X_sub_C, roots_X, Multiset.nsmul_singleton, Multiset.nsmul_singleton]

open ExpandedFA.BanachAlgebra
open ContourCalculus HolomorphicHomomorphism HolomorphicSpectralMapping

/-- On the spectrum {0,1} the contour step agrees pointwise with the coordinate.
The difference need not vanish as a matrix, but all its eigenvalues vanish. -/
private lemma traceCut {n : ℕ} [NeZero n] (b : Mat ℂ n) (hg : Gap b)
    (hs : ∀ w ∈ spectrum ℂ b, w = 0 ∨ w = 1) : (cut b).trace = b.trace := by
  let A := Mat ℂ n
  let f := fun w : ℂ => 1 * id w + (-1) * step w
  have df : DifferentiableOn ℂ f domain :=
    ((differentiableOn_const _).mul differentiableOn_id).add ((differentiableOn_const _).mul ds)
  have he : holomorphicValue A b domain f = b - cut b := by
    unfold f
    refine (scalar_linearity A (ban A) b domain id step 1 (-1) dop hg differentiableOn_id ds).trans ?_
    rw [coordinate A (ban A) b domain dop hg, one_smul, neg_one_smul, sub_eq_add_neg]
    rfl
  have hm : spectrum ℂ (holomorphicValue A b domain f) = f '' spectrum ℂ b :=
    spectral_mapping A (ban A) b domain f dop hg df
  rw [he] at hm
  symm
  apply sub_eq_zero.mp
  rw [← Matrix.trace_sub, Matrix.trace_eq_sum_roots_charpoly]
  apply Multiset.sum_eq_zero
  intro w hw
  have h : w ∈ spectrum ℂ (b - cut b) :=
    mem_spectrum_of_isRoot_charpoly ((mem_roots (charpoly_monic _).ne_zero).mp hw)
  rw [hm] at h
  obtain ⟨x,hx,rfl⟩ := h
  rcases hs x hx with rfl|rfl
  · simp [f, sl (show (0 : ℂ) ∈ left by unfold left; simp)]
  · simp [f, sr (show (1 : ℂ) ∈ right by unfold right; norm_num)]

private lemma rankIdem {n : ℕ} (e : Mat ℂ n) (h : e * e = e) :
    (e.rank : ℂ) = e.trace := by
  have hi : IsIdempotentElem (toLin' e) := by
    change toLin' e ∘ₗ toLin' e = toLin' e
    rw [← toLin'_mul, h]
  rw [← trace_toLin'_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hi).trace]
  rfl

private lemma rankProjection {n : ℕ} (b : Mat ℂ n) (he : cut b * cut b = cut b) :
    (projection b).rank = (cut b).rank := by
  have pe : projection b * cut b = cut b := (orthogonalize he).1
  have ep : cut b * projection b = projection b := (orthogonalize he).2.1
  have h₁ := rank_mul_le_left (cut b) (projection b)
  have h₂ := rank_mul_le_left (projection b) (cut b)
  rw [ep] at h₁
  rw [pe] at h₂
  exact le_antisymm h₁ h₂

set_option maxHeartbeats 600000 in
theorem monomialRank : Expected := by
  intro d k hk
  let b := slope d k
  have hr : b.charpoly.roots =
      Multiset.replicate k 1 + Multiset.replicate (1+d*1-k) 0 := rootsSlope hk
  have ha : admissible b := by
    intro z
    unfold loop b
    rw [isUnit_iff_isUnit_det, detSlope hk]
    exact (isUnit_iff_ne_zero.mpr (Circle.coe_ne_zero z)).pow _
  have hg := (gap_iff b).mp ha
  have ht : (cut b).trace = b.trace := by
    apply traceCut b hg
    intro w hw
    have hw' := (mem_roots b.charpoly_monic.ne_zero).mpr
      (mem_spectrum_iff_isRoot_charpoly.mp hw)
    rw [hr, Multiset.mem_add] at hw'
    rcases hw' with h|h
    · exact Or.inr (Multiset.eq_of_mem_replicate h)
    · exact Or.inl (Multiset.eq_of_mem_replicate h)
  have tk : (cut b).trace = k := by
    rw [ht, trace_eq_sum_roots_charpoly, hr]
    simp [Multiset.sum_replicate]
  have he := (Riesz.splitting _ b hg).1
  have re : (cut b).rank = k := by
    exact_mod_cast (rankIdem _ he).trans tk
  refine ⟨?_, hr, ha, ?_, tk, re, ?_⟩
  · intro z
    refine ⟨normalize hk z, detSlope hk z, ?_⟩
    rw [hr]
    simp [Multiset.prod_replicate, add_comm (1 : ℂ)]
  · rw [tk, hr]
    have s0 : step 0 = 0 := sl (by unfold left; simp)
    have s1 : step 1 = 1 := sr (by unfold right; norm_num)
    simp [Multiset.sum_replicate, s0, s1]
  · exact (rankProjection b he).trans re

end IndexGeometry.AN10.MonomialRank
