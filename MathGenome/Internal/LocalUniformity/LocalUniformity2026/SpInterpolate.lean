import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpInterpolate
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInvariant
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Algebra.Polynomial

open Filter
open scoped BigOperators ContDiff

namespace LocalUniformity.SpInterpolate

open SpInvariantSpec SpInterpolateSpec

universe w u v

noncomputable section

private theorem exp_neg_smul_mul {G : NilpotentLieGroup.{u,v}} (a : ℝ) (X : G.Algebra) :
    G.exp ((-a) • X) * G.exp (a • X) = 1 := by
  let g := G.exp (a • X)
  have h := Bch.integerPower G g (-1)
  have hlog : G.log g = a • X := (Bch.diffeomorphism G).1 _
  simp only [NilpotentLieGroup.realPower, Int.cast_neg, Int.cast_one, hlog, neg_smul,
    one_smul, zpow_neg, zpow_one] at h
  rw [neg_smul, h]
  exact inv_mul_cancel g

private theorem exp_neg_smul_mul' {G : NilpotentLieGroup.{u,v}} (a : ℝ) (X : G.Algebra) :
    G.exp (a • X) * G.exp ((-a) • X) = 1 := by
  simpa only [neg_neg] using exp_neg_smul_mul (-a) X

theorem factorization : factorizationStatement.{w,u,v} := by
  intro ι l R A D U hR hU
  obtain ⟨C, hR⟩ := hR.2.1
  obtain ⟨B, hU⟩ := hU
  filter_upwards [hR, hU] with i hi hs
  have hN : 0 < R.scale i := zero_lt_one.trans hi.1.2.1
  have hC : 0 < C := zero_lt_one.trans_le hi.1.1
  have hy : 0 < R.root i := (div_pos hN hC).trans_le hi.2.1
  have hUi : 0 < U i :=
    (div_pos (Real.rpow_pos_of_pos (Real.log_pos hi.1.2.1) _) (by norm_num)).trans_le hs.1.2.2.1
  intro e t ht
  unfold L₁ L₀
  have harg : U i / R.scale i * (R.scale i / U i * Real.log (t / R.root i)) =
      Real.log (t / R.root i) := by field_simp
  have hcancel : R.root i * (t / R.root i) = t := by field_simp
  rw [harg, Real.exp_log (div_pos ht hy), hcancel, mul_assoc,
    exp_neg_smul_mul, mul_one]

theorem exact_iteration : exactIterationStatement.{w,u,v} := by
  intro ι l R A D U hA hS
  obtain ⟨C, hR⟩ := hA.1.2.1
  obtain ⟨B, hS⟩ := hS
  rcases hA with ⟨_, _, _, _, _, _, _, hIdent⟩
  filter_upwards [hR, hS, hIdent] with i hi hs hId
  intro e j
  have hU : 0 < U i :=
    (div_pos (Real.rpow_pos_of_pos (Real.log_pos hi.1.2.1) _) (by norm_num)).trans_le hs.1.2.2.1
  have hσ : 0 < sigma A U i e := zero_lt_one.trans_le (hs.2 e).1
  let x := fun j : ℕ => R.root i * Real.exp (U i / R.scale i * ((j : ℝ) * sigma A U i e))
  let a := dilation R i (A.center i) (A.sign i) e
  have ha : a = Real.exp (U i / R.scale i * sigma A U i e) := by
    unfold a dilation sigma SpGapsSpec.normalizedGap
    congr 1
    field_simp
  have hx : ∀ j, x (j + 1) = a * x j := by
    intro j
    have harg : U i / R.scale i * (((j + 1 : ℕ) : ℝ) * sigma A U i e) =
        U i / R.scale i * sigma A U i e + U i / R.scale i * ((j : ℝ) * sigma A U i e) := by
      push_cast
      ring
    simp only [x, ha, harg, Real.exp_add]
    ring
  let γ := A.latticeConstant i e
  have hp : A.g i (x j) = iteratedError A U i e j * A.g i (R.root i) * γ ^ j := by
    induction j with
    | zero => simp [x, iteratedError]
    | succ j ih =>
      rw [hx, ((hId.2.2.2 e e.property).2 (x j)).2, ih, pow_succ]
      simp only [iteratedError, x, mul_assoc, γ]
  have he : (R.group i).exp (((j : ℝ) * sigma A U i e) • W A U i e) = γ ^ j := by
    have hscalar : (j : ℝ) * sigma A U i e * (sigma A U i e)⁻¹ = (j : ℝ) := by
      field_simp
    rw [W, smul_smul, hscalar]
    simpa [NilpotentLieGroup.realPower, γ] using Bch.integerPower (R.group i) γ (j : ℤ)
  unfold L₀
  change A.g i (x j) * _ = _
  rw [hp, mul_assoc, ← he, exp_neg_smul_mul', mul_one]


theorem subgroup_factors : subgroupStatement.{w,u,v} := by
  intro ι l R A U hA
  obtain ⟨b, hb⟩ := hA.2.1.2
  filter_upwards [hb, hA.2.2.2.2.2.2.2] with i hi hA
  obtain ⟨_, V, _, _, _, hV, _⟩ := hi
  intro e x
  have hLattice : A.latticeConstant i e ∈ (A.subgroup i : Set (R.group i).G) :=
    (hA.2.2.2 e e.property).1.2
  rw [hV] at hLattice
  obtain ⟨X, hX, hExpX⟩ := hLattice
  have hlog : (R.group i).log (A.latticeConstant i e) ∈ V := by
    rw [← hExpX, (Bch.diffeomorphism (R.group i)).1]
    exact hX
  have hexp (z : ℝ) : (R.group i).exp (z • W A U i e) ∈ A.subgroup i := by
    rw [← SetLike.mem_coe, hV]
    exact ⟨z • W A U i e, V.smul_mem z (V.smul_mem _ hlog), rfl⟩
  have hL (z : ℝ) : L₀ A U i e z ∈ A.subgroup i :=
    (A.subgroup i).mul_mem (hA.2.2.1 _).1 (hexp (-z))
  exact ⟨hexp x, hL x, hL _⟩


section LinearSystem

open NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem system_exp_add (T : V →L[ℝ] V) (x y : ℝ) :
    exp ((x + y) • T) = exp (x • T) * exp (y • T) := by
  rw [add_smul]
  let _ := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℝ] V)
  exact exp_add_of_commute (((Commute.refl T).smul_left x).smul_right y)

private theorem hasDerivAt_system (T : V →L[ℝ] V) (f : ℝ → V)
    (hf : ∀ x, HasDerivAt f (T (f x)) x) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (exp ((-y) • T)) (f y)) 0 x := by
  have hd := (hasDerivAt_exp_smul_const (-T) x).clm_apply (hf x)
  simpa only [smul_neg, neg_smul, mul_neg, neg_apply,
    mul_apply_eq_comp, neg_add_cancel] using hd

private theorem system_solution (T : V →L[ℝ] V) (f : ℝ → V)
    (hf : ∀ x, HasDerivAt f (T (f x)) x) (x : ℝ) :
    f x = (exp (x • T)) (f 0) := by
  have hconst := is_const_of_deriv_eq_zero
    (fun x => (hasDerivAt_system T f hf x).differentiableAt)
    (fun x => (hasDerivAt_system T f hf x).deriv) x 0
  simp only [neg_zero, zero_smul, exp_zero, one_apply_eq_self] at hconst
  rw [← hconst, ← mul_apply_eq_comp, ← system_exp_add, add_neg_cancel,
    zero_smul, exp_zero, one_apply_eq_self]

omit [CompleteSpace V] in
private theorem uniform_sample_inverse [FiniteDimensional ℝ V]
    (E : ℝ → V →L[ℝ] V) (hE : ContinuousAt E 0) (h0 : Function.Injective (E 0)) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧
      ∀ δ : ℝ, |δ| ≤ η → ∀ x : V, ‖x‖ ≤ K * ‖E δ x‖ := by
  have h0' : Function.Injective (E 0).toLinearMap := h0
  let e := (LinearEquiv.ofBijective (E 0).toLinearMap
    ⟨h0', LinearMap.injective_iff_surjective.mp h0'⟩).toContinuousLinearEquiv
  let T := e.symm.toContinuousLinearMap
  let B := max 1 ‖T‖
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left ..)
  have hbase (x : V) : ‖x‖ ≤ B * ‖E 0 x‖ := by
    have h := T.le_opNorm (E 0 x)
    change ‖e.symm (e x)‖ ≤ _ at h
    exact (by simpa only [e.symm_apply_apply] using h : ‖x‖ ≤ ‖T‖ * ‖E 0 x‖).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  have hε : 0 < (2 * B)⁻¹ := by positivity
  have hnear := Metric.continuousAt_iff.mp hE (2 * B)⁻¹ hε
  obtain ⟨r, hr, hclose⟩ := hnear
  refine ⟨r / 2, 2 * B, by positivity, by positivity, ?_⟩
  intro δ hδ x
  have hdist : dist δ 0 < r := by rw [Real.dist_eq, sub_zero]; linarith
  have hdiff : ‖E 0 - E δ‖ ≤ (2 * B)⁻¹ := by
    rw [← dist_eq_norm, dist_comm]
    exact (hclose hdist).le
  have hmove : ‖E 0 x‖ ≤ ‖E δ x‖ + (2 * B)⁻¹ * ‖x‖ := by
    calc
      ‖E 0 x‖ = ‖E δ x + (E 0 - E δ) x‖ := by
        simp only [sub_apply, add_sub_cancel]
      _ ≤ ‖E δ x‖ + ‖(E 0 - E δ) x‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right (((E 0 - E δ).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _))) _
  have h := (hbase x).trans (mul_le_mul_of_nonneg_left hmove hB.le)
  have hhalf : B * (2 * B)⁻¹ = 1 / 2 := by field_simp
  rw [mul_add, ← mul_assoc, hhalf] at h
  linarith

end LinearSystem

section ExponentialPolynomials

open Polynomial
open scoped Polynomial

/-- Differentiation acts by shifting the sequence of derivatives at a fixed point. -/
private def shift : Module.End ℝ (ℕ → ℝ) where
  toFun a n := a (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def jet (f : ℝ → ℝ) (x : ℝ) : ℕ → ℝ :=
  fun k => iteratedDeriv k f x

private def expPoly (ξ : ℝ) (p : ℝ[X]) : ℝ → ℝ :=
  fun x => p.eval x * Real.exp (ξ * x)

private theorem expPoly_smooth (ξ : ℝ) (p : ℝ[X]) : ContDiff ℝ ∞ (expPoly ξ p) := by
  unfold expPoly
  exact (by simpa using p.contDiff_aeval (𝕜 := ℝ) ∞ : ContDiff ℝ ∞ (fun x => p.eval x)).mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private theorem deriv_expPoly_sub (ξ : ℝ) (p : ℝ[X]) :
    (fun x => deriv (expPoly ξ p) x - ξ * expPoly ξ p x) = expPoly ξ p.derivative := by
  funext x
  have hd := (p.hasDerivAt x).mul
    ((Real.hasDerivAt_exp (ξ * x)).comp x ((hasDerivAt_id x).const_mul ξ))
  rw [show deriv (expPoly ξ p) x =
    p.derivative.eval x * Real.exp (ξ * x) +
      p.eval x * (Real.exp (ξ * x) * (ξ * 1)) from hd.deriv]
  unfold expPoly
  ring

private theorem shift_expPoly (ξ : ℝ) (p : ℝ[X]) (x : ℝ) :
    (shift - algebraMap ℝ (Module.End ℝ (ℕ → ℝ)) ξ) (jet (expPoly ξ p) x) =
      jet (expPoly ξ p.derivative) x := by
  funext k
  change iteratedDeriv (k + 1) (expPoly ξ p) x - ξ * iteratedDeriv k (expPoly ξ p) x = _
  rw [← iteratedDeriv_const_mul_field ξ, iteratedDeriv_succ',
    ← iteratedDeriv_fun_sub, deriv_expPoly_sub]
  · rfl
  · exact (ContDiff.deriv' (n := ∞) (by simpa using expPoly_smooth ξ p)).contDiffAt.of_le (ENat.natCast_lt_of_coe_top_le_withTop le_rfl _).le
  · exact (contDiff_const.mul (expPoly_smooth ξ p)).contDiffAt.of_le (ENat.natCast_lt_of_coe_top_le_withTop le_rfl _).le

private theorem shift_pow_expPoly (ξ : ℝ) (p : ℝ[X]) (x : ℝ) (k : ℕ) :
    ((shift - algebraMap ℝ (Module.End ℝ (ℕ → ℝ)) ξ) ^ k) (jet (expPoly ξ p) x) =
      jet (expPoly ξ ((⇑derivative)^[k] p)) x := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, shift_expPoly, ih, Function.iterate_succ_apply]

private def characteristic (J M : ℕ) (δ : ℝ) : ℝ[X] :=
  ∏ m : Fin (M + 1), (X - C ((m : ℝ) * δ)) ^ (J + 1)

private theorem characteristic_monic (J M : ℕ) (δ : ℝ) :
    (characteristic J M δ).Monic :=
  monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _

private theorem characteristic_degree (J M : ℕ) (δ : ℝ) :
    (characteristic J M δ).natDegree = (M + 1) * (J + 1) := by
  rw [characteristic, natDegree_prod_of_monic _ _ (fun _ _ => (monic_X_sub_C _).pow _)]
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

private theorem characteristic_zero (J M : ℕ) :
    characteristic J M 0 = X ^ ((M + 1) * (J + 1)) := by
  simp [characteristic, ← pow_mul, Nat.mul_comm (J + 1)]

private theorem continuous_characteristic_coeff (J M k : ℕ) :
    Continuous (fun δ => (characteristic J M δ).coeff k) := by
  let p : ℝ[X][X] :=
    ∏ m : Fin (M + 1), (X - C (C (m : ℝ) * X)) ^ (J + 1)
  have hp δ : characteristic J M δ = map (evalRingHom δ) p := by
    simp [characteristic, p, Polynomial.map_prod]
  simp_rw [hp, coeff_map]
  exact (p.coeff k).continuous

private theorem jet_annihilator_term {J M : ℕ} (δ x : ℝ) (m : Fin (M + 1))
    (p : ℝ[X]) (hp : p.natDegree ≤ J) :
    (aeval shift (characteristic J M δ)) (jet (expPoly ((m : ℝ) * δ) p) x) = 0 := by
  rw [characteristic, Fintype.prod_eq_mul_prod_compl m, mul_comm, map_mul, Module.End.mul_apply,
    map_pow, map_sub, aeval_X, aeval_C, shift_pow_expPoly,
    iterate_derivative_eq_zero (show p.natDegree < J + 1 by omega)]
  have hz : expPoly ((m : ℝ) * δ) 0 = 0 := by ext z; simp [expPoly]
  have hjet : jet 0 x = 0 := funext fun k => iteratedDeriv_const_zero
  simp [hz, hjet]

private theorem exponentialPolynomial_jet {J M : ℕ} {δ : ℝ} {f : ℝ → ℝ}
    (hf : ExponentialPolynomial J M δ f) :
    ContDiff ℝ ∞ f ∧ ∀ x, (aeval shift (characteristic J M δ)) (jet f x) = 0 := by
  obtain ⟨a, ha⟩ := hf
  let p (m : Fin (M + 1)) : ℝ[X] := ∑ j : Fin (J + 1), C (a j m) * X ^ (j : ℕ)
  have hsum : f = fun x => ∑ m : Fin (M + 1), expPoly ((m : ℝ) * δ) (p m) x := by
    funext x
    rw [ha, Finset.sum_comm]
    simp [p, expPoly, eval_finsetSum, Finset.sum_mul]
  have hp (m : Fin (M + 1)) : (p m).natDegree ≤ J := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.isLt)
  rw [hsum]
  refine ⟨ContDiff.sum fun m _ => expPoly_smooth _ _, fun x => ?_⟩
  have hj : jet (fun x => ∑ m : Fin (M + 1), expPoly ((m : ℝ) * δ) (p m) x) x =
      ∑ m : Fin (M + 1), jet (expPoly ((m : ℝ) * δ) (p m)) x := by
    funext k
    simp only [jet, Finset.sum_apply]
    exact iteratedDeriv_fun_sum fun m _ => (expPoly_smooth _ _).contDiffAt.of_le (ENat.natCast_lt_of_coe_top_le_withTop le_rfl _).le
  rw [hj, map_sum]
  exact Finset.sum_eq_zero fun m _ => jet_annihilator_term δ x m (p m) (hp m)

end ExponentialPolynomials
section CompanionSystem

open Polynomial NormedSpace
open scoped Polynomial

private abbrev States (n : ℕ) := Fin (n + 1) → ℝ

private def companion {n : ℕ} (c : States n) : States n →L[ℝ] States n :=
  ContinuousLinearMap.pi <|
    Fin.lastCases (-(∑ j : Fin (n + 1), c j • ContinuousLinearMap.proj j))
      (fun j => ContinuousLinearMap.proj j.succ)

private theorem continuous_companion {n : ℕ} {c : ℝ → States n} (hc : Continuous c) :
    Continuous (fun δ => companion (c δ)) := by
  -- The dependence on the last row is linear.
  let L : States n →ₗ[ℝ] (States n →L[ℝ] States n) :=
    { toFun := fun c => ContinuousLinearMap.pi (Fin.lastCases
        (-(∑ j : Fin (n + 1), c j • ContinuousLinearMap.proj j)) (fun _ => 0))
      map_add' := by
        intro a b
        ext x i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [add_smul, Finset.sum_add_distrib, add_apply, add_comm]
        · simp
      map_smul' := by
        intro a b
        ext x i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [mul_smul, Finset.mul_sum]
        · simp }
  have heq : ∀ δ, companion (c δ) = companion (0 : States n) + L (c δ) := by
    intro δ
    ext x i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [companion, L, add_apply]
    · simp [companion, L, add_apply]
  simp_rw [heq]
  exact continuous_const.add ((LinearMap.toContinuousLinearMap L).continuous.comp hc)

private theorem shift_pow_apply (k : ℕ) (a : ℕ → ℝ) (j : ℕ) :
    (shift ^ k) a j = a (j + k) := by
  induction k generalizing j a with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    rfl

private theorem jet_recurrence {n : ℕ} {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = n)
    {f : ℝ → ℝ} {x : ℝ} (h : aeval shift p (jet f x) = 0) :
    iteratedDeriv n f x = -(∑ j : Fin n, p.coeff j * iteratedDeriv j f x) := by
  have hsplit : p = (∑ j ∈ Finset.range n, C (p.coeff j) * X ^ j) + X ^ n := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow, hd, Finset.sum_range_succ]
    have h1 : p.coeff n = 1 := by rw [← hd]; exact hp
    simp [h1]
  rw [hsplit, map_add, map_sum] at h
  have hh := congrFun (show ((aeval shift) (∑ j ∈ Finset.range n, C (p.coeff j) * X ^ j) +
    (aeval shift) (X ^ n)) (jet f x) = 0 from by
      simpa only [← map_sum] using h) 0
  have hsum : (∑ j ∈ Finset.range n, p.coeff j * iteratedDeriv j f x) +
      iteratedDeriv n f x = 0 := by
    simpa [map_sum, map_mul, map_pow, LinearMap.sum_apply, Module.End.mul_apply,
      shift_pow_apply, jet, Algebra.algebraMap_eq_smul_one] using hh
  rw [Fin.sum_univ_eq_sum_range (fun j => p.coeff j * iteratedDeriv j f x)]
  linarith

private def smallJet (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : States n :=
  fun j => jet f x j

private theorem jet_system {n : ℕ} {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = n + 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x, aeval shift p (jet f x) = 0) (x : ℝ) :
    HasDerivAt (smallJet n f) (companion (fun j => p.coeff (j : ℕ)) (smallJet n f x)) x := by
  rw [hasDerivAt_pi]
  intro j
  have h (j : Fin (n + 1)) : HasDerivAt (fun t => smallJet n f t j)
      (iteratedDeriv ((j : ℕ) + 1) f x) x := by
    rw [iteratedDeriv_succ]
    exact ((hf.differentiable_iteratedDeriv (j : ℕ) (ENat.natCast_lt_of_coe_top_le_withTop le_rfl _)).differentiableAt).hasDerivAt
  refine Fin.lastCases ?_ (fun j => ?_) j
  · convert h (Fin.last n) using 1
    simpa [companion, smallJet, jet, sum_apply, smul_eq_mul] using (jet_recurrence hp hd (hz x)).symm
  · simpa [companion, smallJet, jet] using h j.castSucc

private theorem jet_polynomial (p : ℝ[X]) (x : ℝ) (k : ℕ) :
    jet (fun t => p.eval t) x k = ((⇑derivative)^[k] p).eval x := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold jet
    rw [iteratedDeriv_succ']
    have h : deriv (fun t => p.eval t) = fun t => p.derivative.eval t :=
      funext fun t => (p.hasDerivAt t).deriv
    rw [h, Function.iterate_succ_apply]
    exact ih _

private theorem jet_polynomial_zero (p : ℝ[X]) (k : ℕ) :
    jet (fun t => p.eval t) 0 k = p.coeff k * (k.factorial : ℝ) := by
  rw [jet_polynomial, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
  simp [Nat.descFactorial_self, mul_comm]

end CompanionSystem
section Sampling

open Polynomial NormedSpace
open scoped Polynomial

private def sampleMap {n : ℕ} (T : States n →L[ℝ] States n) :
    States n →L[ℝ] States n :=
  ContinuousLinearMap.pi fun j : Fin (n + 1) =>
    (ContinuousLinearMap.proj (0 : Fin (n + 1))).comp (exp ((j : ℝ) • T))

private theorem continuous_sampleMap (n : ℕ) :
    Continuous (sampleMap (n := n)) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ (States n →L[ℝ] States n)
  let L : ((j : Fin (n + 1)) → States n →L[ℝ] ℝ) →ₗ[ℝ] States n →L[ℝ] States n :=
    { toFun := ContinuousLinearMap.pi
      map_add' a b := by ext x j; rfl
      map_smul' a b := by ext x j; rfl }
  apply (LinearMap.toContinuousLinearMap L).continuous.comp
  refine continuous_pi fun j => ?_
  exact ((ContinuousLinearMap.compL ℝ (States n) (States n) ℝ
    (ContinuousLinearMap.proj 0)).continuous.comp
    (exp_continuous.comp (continuous_id.const_smul (j : ℝ))))

private def polynomialForJet {n : ℕ} (a : States n) : ℝ[X] :=
  ∑ j : Fin (n + 1), C (a j / ((j : ℕ).factorial : ℝ)) * X ^ (j : ℕ)

private theorem polynomialForJet_degree {n : ℕ} (a : States n) :
    (polynomialForJet a).natDegree < n + 1 := by
  refine Nat.lt_succ_iff.mpr (natDegree_sum_le_of_forall_le _ _ fun j _ => ?_)
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.isLt)

private theorem polynomialForJet_initial {n : ℕ} (a : States n) :
    smallJet n (fun x => (polynomialForJet a).eval x) 0 = a := by
  funext j
  change jet (fun x => (polynomialForJet a).eval x) 0 j = a j
  rw [jet_polynomial_zero, polynomialForJet, finsetSum_coeff]
  have hsingle : (∑ i : Fin (n + 1), (C (a i / ((i : ℕ).factorial : ℝ)) *
      X ^ (i : ℕ)).coeff (j : ℕ)) = a j / ((j : ℕ).factorial : ℝ) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [show (j : ℕ) ≠ (i : ℕ) from fun hh => hij (Fin.ext hh.symm)]
    · simp
  rw [hsingle, div_mul_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero (j : ℕ))]

/-- At zero parameter the system produces exactly the ordinary Taylor polynomials. -/
private theorem sampleMap_companion_zero_injective (n : ℕ) :
    Function.Injective (sampleMap (companion (0 : States n))) := by
  apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective _)
  rw [LinearMap.ker_eq_bot']
  intro a ha
  let p := polynomialForJet a
  let f : ℝ → ℝ := fun x => p.eval x
  have hsys : ∀ x, HasDerivAt (smallJet n f)
      (companion (0 : States n) (smallJet n f x)) x := by
    have h := jet_system (p := (X : ℝ[X]) ^ (n + 1)) ((monic_X).pow _) (natDegree_X_pow _)
      (by simpa [f] using p.contDiff_aeval (𝕜 := ℝ) ∞) (fun x => ?_)
    · have hc : (fun j : Fin (n + 1) => ((X : ℝ[X]) ^ (n + 1)).coeff (j : ℕ)) = 0 := by
        funext j
        simp [coeff_X_pow, Nat.ne_of_lt j.isLt]
      rw [hc] at h
      exact h
    · funext k
      simp only [map_pow, aeval_X, shift_pow_apply, Pi.zero_apply]
      change jet (fun x => p.eval x) x (k + (n + 1)) = 0
      rw [jet_polynomial, iterate_derivative_eq_zero, eval_zero]
      have hp := polynomialForJet_degree a
      change p.natDegree < n + 1 at hp
      omega
  have heval (j : Fin (n + 1)) : p.eval (j : ℝ) = 0 := by
    have h := congrFun (show sampleMap (companion (0 : States n)) a = 0 from ha) j
    have hs := congrFun (system_solution _ _ hsys (j : ℝ)) (0 : Fin (n + 1))
    rw [polynomialForJet_initial a] at hs
    exact hs.trans h
  have hp : p = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    (fun i j h => Fin.ext (by exact_mod_cast h)) heval (by simpa using polynomialForJet_degree a)
  rw [← polynomialForJet_initial a]
  change smallJet n (fun x => p.eval x) 0 = 0
  rw [hp]
  funext j
  simp only [smallJet, jet, eval_zero, Pi.zero_apply, iteratedDeriv_fun_const_zero]

end Sampling
section Estimates

open Polynomial NormedSpace
open scoped Polynomial

private theorem rescale_exponentialPolynomial {J M : ℕ} {δ : ℝ} {f : ℝ → ℝ}
    (hf : ExponentialPolynomial J M δ f) (q : ℝ) :
    ExponentialPolynomial J M (q * δ) (fun x => f (q * x)) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun j m => a j m * q ^ (j : ℕ), fun x => ?_⟩
  change f (q * x) = _
  rw [ha]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
  rw [mul_pow, show (m : ℝ) * δ * (q * x) = (m : ℝ) * (q * δ) * x by ring, mul_assoc (a j m)]
  ring

private theorem iteratedDeriv_projection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →L[ℝ] V) (f : ℝ → V) (hf : ∀ x, HasDerivAt f (T (f x)) x)
    (P : V →L[ℝ] ℝ) (k : ℕ) :
    iteratedDeriv k (fun x => P (f x)) = fun x => P ((T ^ k) (f x)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, pow_succ]
    funext x
    exact ((P.comp (T ^ k)).hasFDerivAt.comp_hasDerivAt x (hf x)).deriv

theorem scalar_interpolation : scalarInterpolationStatement := by
  intro J M
  let n := (M + 1) * (J + 1) - 1
  have hn : n + 1 = (M + 1) * (J + 1) := by
    dsimp [n]
    have : 0 < (M + 1) * (J + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  let T (δ : ℝ) : States n →L[ℝ] States n :=
    companion (fun j => (characteristic J M δ).coeff (j : ℕ))
  have hT : Continuous T := continuous_companion (continuous_pi fun j =>
    continuous_characteristic_coeff J M j)
  have hT0 : T 0 = companion 0 := by
    unfold T
    congr 1
    funext j
    rw [characteristic_zero, ← hn]
    simp [coeff_X_pow, Nat.ne_of_lt j.isLt]
  obtain ⟨η, K, hη, hK, hInv⟩ := uniform_sample_inverse (fun δ => sampleMap (T δ))
    ((continuous_sampleMap n).comp hT).continuousAt
    (by rw [hT0]; exact sampleMap_companion_zero_injective n)
  refine ⟨η, hη, fun k => ?_⟩
  let _ := NormedAlgebra.restrictScalars ℚ ℝ (States n →L[ℝ] States n)
  let E (p : ℝ × ℝ) := (T p.1 ^ k) * exp (p.2 • T p.1)
  have hE : Continuous E :=
    ((hT.comp continuous_fst).pow k).mul
      (exp_continuous.comp (continuous_snd.smul (hT.comp continuous_fst)))
  let I := Set.Icc (-1 : ℝ) 1
  obtain ⟨D, hD⟩ := ((isCompact_Icc : IsCompact I).prod (isCompact_Icc : IsCompact I)).bddAbove_image
    hE.norm.continuousOn
  let D' := max 1 D
  have hD' : 0 < D' := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨D' * K, by positivity, fun δ B R f hδ hB hR hδR hf hs x hx => ?_⟩
  have sys {δ : ℝ} {f : ℝ → ℝ} (h : ExponentialPolynomial J M δ f) :
      ∀ x, HasDerivAt (smallJet n f) (T δ (smallJet n f x)) x :=
    let hJ := exponentialPolynomial_jet h
    jet_system (characteristic_monic J M δ) ((characteristic_degree J M δ).trans hn.symm)
      hJ.1 hJ.2
  have hsample : ‖sampleMap (T δ) (smallJet n f 0)‖ ≤ B := by
    apply (pi_norm_le_iff_of_nonneg hB).2
    intro j
    have hy := congrFun (system_solution _ _ (sys hf) (j : ℝ)) (0 : Fin (n + 1))
    change f (j : ℝ) = sampleMap (T δ) (smallJet n f 0) j at hy
    rw [← hy, Real.norm_eq_abs]
    exact hs (j : ℕ) (hn ▸ j.isLt)
  have hinitial := (hInv δ hδ (smallJet n f 0)).trans (mul_le_mul_of_nonneg_left hsample hK.le)
  let g : ℝ → ℝ := fun y => f (R * y)
  have hg : ExponentialPolynomial J M (R * δ) g := rescale_exponentialPolynomial hf R
  have hRf : ∀ j : ℕ, ∀ y,
      iteratedDeriv j g y = R ^ j * iteratedDeriv j f (R * y) := fun j y =>
    congrFun (iteratedDeriv_comp_const_mul ((exponentialPolynomial_jet hf).1.of_le
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl j).le) R) y
  have hgj : ‖smallJet n g 0‖ ≤ (K * B) * R ^ n := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro j
    change ‖iteratedDeriv (j : ℕ) g 0‖ ≤ _
    rw [hRf, mul_zero, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hj : ‖iteratedDeriv (j : ℕ) f 0‖ ≤ K * B := (norm_le_pi_norm (smallJet n f 0) j).trans hinitial
    rw [mul_comm (K * B)]
    exact mul_le_mul (pow_le_pow_right₀ hR (Nat.lt_succ_iff.mp j.isLt)) hj
      (norm_nonneg _) (by positivity)
  have hy : |x / R| ≤ 1 := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le hR)]
    exact (div_le_one (zero_lt_one.trans_le hR)).2 hx
  have hz : |R * δ| ≤ 1 := by rwa [abs_mul, abs_of_pos (zero_lt_one.trans_le hR), mul_comm]
  have hOp : ‖E (R * δ, x / R)‖ ≤ D' :=
    (hD ⟨_, ⟨abs_le.mp hz, abs_le.mp hy⟩, rfl⟩).trans (le_max_right ..)
  have hrx : R * (x / R) = x := by field_simp
  have hkbound : |iteratedDeriv k g (x / R)| ≤ D' * ((K * B) * R ^ n) := by
    have hproj := congrFun (iteratedDeriv_projection _ _ (sys hg)
      (ContinuousLinearMap.proj (0 : Fin (n + 1))) k) (x / R)
    change iteratedDeriv k g (x / R) =
      ((T (R * δ) ^ k) (smallJet n g (x / R))) 0 at hproj
    rw [hproj, system_solution _ _ (sys hg)]
    change ‖(E (R * δ, x / R) (smallJet n g 0)) 0‖ ≤ _
    exact (norm_le_pi_norm _ _).trans (((E _).le_opNorm _).trans
      (mul_le_mul hOp hgj (norm_nonneg _) hD'.le))
  rw [hRf, hrx, abs_mul, abs_of_nonneg (by positivity)] at hkbound
  change |iteratedDeriv k f x| ≤ (D' * K) * B * R ^ n
  rw [mul_assoc D' K, mul_assoc D' (K * B)]
  exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hR)).trans hkbound

end Estimates
section GroupEstimates

open private eventually_radius_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInvariant
open private lowerCentral_eq_bot from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis
open private fromCoords_repr from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart
open private logCoords_inv from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInvariant

variable {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}

private theorem root_nilpotency (R : RootData.{w,u,v} ι) (i : ι) :
    (R.group i).lowerCentral (R.filtrationDegree + 1) = ⊥ := by
  obtain ⟨L, _⟩ := Bch.logarithmFiltration (R.group i) R.filtrationDegree
    (R.model i).toFilteredLieGroup
  exact lowerCentral_eq_bot L

private theorem logCoords_mul_bound (d s : ℕ) :
    ∃ b : ℕ, ∀ (G : NilpotentLieGroup.{u,v}) (B : Module.Basis (Fin d) ℝ G.Algebra)
      (x y : G.G) (Q : ℝ), (d + 2 : ℝ) ≤ Q → G.lowerCentral (s + 1) = ⊥ →
      (∀ j k m, RationalEntryHeightAtMost (B.repr ⁅B j, B k⁆ m) Q) →
      ‖ChartSpec.logCoords B x‖ ≤ Q → ‖ChartSpec.logCoords B y‖ ≤ Q →
      ‖ChartSpec.logCoords B (x * y)‖ ≤ Q ^ b := by
  obtain ⟨D, C, h⟩ := Chart.multiplication.{u,v} s
  refine ⟨3 * (d + 2) ^ (3 * C), ?_⟩
  intro G B x y Q hQ hs hB hx hy
  have hd : (2 : ℝ) ≤ (d + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hQ₁ : 1 ≤ Q := by linarith
  let M := ⌈Q⌉₊
  have hM : 1 ≤ M := Nat.one_le_ceil_iff.mpr (by linarith)
  have hMQ : Q ≤ (M : ℝ) := Nat.le_ceil _
  have hRat : ChartSpec.RationalBasis B M := by
    intro j k m
    obtain ⟨a, ha, hh⟩ := hB j k m
    exact ⟨a, ha, hh.trans hMQ⟩
  let z : Fin 2 × Fin d → ℝ := fun jm =>
    Fin.cases (ChartSpec.logCoords B x) (fun _ => ChartSpec.logCoords B y) jm.1 jm.2
  have hz : ‖z‖ ≤ (M : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    rintro ⟨j, m⟩
    fin_cases j
    · exact (norm_le_pi_norm (ChartSpec.logCoords B x) m).trans (hx.trans hMQ)
    · exact (norm_le_pi_norm (ChartSpec.logCoords B y) m).trans (hy.trans hMQ)
  have hfrom (x : G.G) : ChartSpec.fromCoords B (ChartSpec.logCoords B x) = G.log x :=
    fromCoords_repr B _
  obtain ⟨p, _, _, _, _, hb⟩ := (h G d M B hs hM hRat).1
  have hprod := (hb z hz).1
  change ‖ChartSpec.logCoords B
    (G.exp (ChartSpec.fromCoords B (ChartSpec.logCoords B x)) *
      G.exp (ChartSpec.fromCoords B (ChartSpec.logCoords B y)))‖ ≤ _ at hprod
  rw [hfrom, hfrom, (Bch.diffeomorphism G).2.1, (Bch.diffeomorphism G).2.1] at hprod
  apply hprod.trans
  have hceil : (M : ℝ) ≤ Q + 1 :=
    (Nat.ceil_lt_add_one (by linarith : 0 ≤ Q)).le
  have hstep : (d + 2 : ℝ) * (M : ℝ) ≤ Q ^ 3 := by
    calc
      _ ≤ Q * (Q + 1) := mul_le_mul hQ hceil (by positivity) (by linarith)
      _ ≤ Q * Q ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        nlinarith [mul_nonneg (show 0 ≤ Q - 2 by linarith) (show 0 ≤ Q + 1 by linarith)]
      _ = Q ^ 3 := by ring
  unfold RationalOpsSpec.iteratedBudget
  push_cast
  rw [pow_mul Q]
  exact pow_le_pow_left₀ (by positivity) hstep _

private theorem sample_in_window (hR : IsRootScale l R) {A : DescentData R} {D : ℕ}
    {U : ι → ℝ} (hS : IsSelected l A D U) (q : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l, ∀ (e : ↥(A.retained i)) (j : ℕ), j ≤ q →
      R.root i * Real.exp (U i / R.scale i * ((j : ℝ) * sigma A U i e)) ∈ window R i K := by
  obtain ⟨C, hC⟩ := hR.2.1
  obtain ⟨B, hS⟩ := hS
  let K₁ := 2 * (q + 1 : ℝ) * max 1 B
  have hK₁ : 0 < K₁ := by
    have : (1 : ℝ) ≤ max 1 B := le_max_left _ _
    positivity
  refine ⟨2 * K₁ * (|C| + 1), by positivity, ?_⟩
  filter_upwards [hC, hS, eventually_radius_le hR K₁ hK₁.le] with i hi hs hr
  have hN : 0 < R.scale i := zero_lt_one.trans hi.1.2.1
  have hCp : 0 < C := zero_lt_one.trans_le hi.1.1
  have hy : 0 < R.root i := (div_pos hN hCp).trans_le hi.2.1
  have hU : 0 < U i :=
    (div_pos (Real.rpow_pos_of_pos (Real.log_pos hi.1.2.1) _) (by norm_num)).trans_le hs.1.2.2.1
  have hr₀ := zero_le_one.trans hi.1.2.2.2.2.1
  intro e j hj
  have hσ := hs.2 e
  let z := U i / R.scale i * ((j : ℝ) * sigma A U i e)
  have hz : 0 ≤ z := mul_nonneg (div_nonneg hU.le hN.le)
    (mul_nonneg (by positivity) (zero_le_one.trans hσ.1))
  have hz' : z ≤ K₁ * R.radius i / R.scale i := by
    unfold z
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hN.le
    have hUb : U i ≤ max 1 B * R.radius i :=
      hs.1.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hr₀)
    have hq : (j : ℝ) ≤ (q : ℝ) + 1 := (by exact_mod_cast hj : (j : ℝ) ≤ q).trans (by linarith)
    have hmul := mul_le_mul hq hσ.2 (zero_le_one.trans hσ.1) (by positivity)
    calc
      _ ≤ (max 1 B * R.radius i) * ((q + 1 : ℝ) * 2) :=
        mul_le_mul hUb hmul (mul_nonneg (by positivity) (zero_le_one.trans hσ.1)) (hU.le.trans hUb)
      _ = K₁ * R.radius i := by unfold K₁; ring
  have hExp := Real.abs_exp_sub_one_le (show |z| ≤ 1 by
    rw [abs_of_nonneg hz]; exact hz'.trans ((div_le_one hN).2 hr))
  change |R.root i * Real.exp z - R.root i| ≤ 2 * K₁ * (|C| + 1) * R.radius i
  rw [← mul_sub_one, abs_mul, abs_of_pos hy]
  rw [abs_of_nonneg hz] at hExp
  calc
    _ ≤ ((|C| + 1) * R.scale i) * (2 * (K₁ * R.radius i / R.scale i)) :=
      mul_le_mul (hi.2.2.trans (by
        rw [abs_of_pos hCp]
        gcongr
        linarith)) (hExp.trans (by gcongr)) (abs_nonneg _) (by positivity)
    _ = _ := by field_simp
private theorem eventual_mul_bound {I : ι → Type*} {P : ι → ℝ}
    (hP : ∀ᶠ i in l, (R.dimension + 2 : ℝ) ≤ P i)
    (hH : ∃ b : ℕ, ∀ᶠ i in l, (R.basis i).structureConstantsHeightAtMost (P i ^ b))
    (x y : (i : ι) → I i → (R.group i).G)
    (hx : ∃ a : ℕ, ∀ᶠ i in l, ∀ j, ‖ChartSpec.logCoords (R.basis i).basis (x i j)‖ ≤ P i ^ a)
    (hy : ∃ a : ℕ, ∀ᶠ i in l, ∀ j, ‖ChartSpec.logCoords (R.basis i).basis (y i j)‖ ≤ P i ^ a) :
    ∃ a : ℕ, ∀ᶠ i in l, ∀ j, ‖ChartSpec.logCoords (R.basis i).basis (x i j * y i j)‖ ≤ P i ^ a := by
  obtain ⟨a, hx⟩ := hx
  obtain ⟨b, hy⟩ := hy
  obtain ⟨c, hh⟩ := hH
  obtain ⟨k, hk⟩ := logCoords_mul_bound.{u,v} R.dimension R.filtrationDegree
  let q := a + b + c + 1
  refine ⟨q * k, ?_⟩
  filter_upwards [hP, hh, hx, hy] with i hp hh hx hy
  have hp₁ : 1 ≤ P i := by linarith
  have hq : ∀ b ≤ q, P i ^ b ≤ P i ^ q := fun b hb => pow_le_pow_right₀ hp₁ hb
  intro j
  rw [pow_mul]
  apply hk (R.group i) (R.basis i).basis _ _ _
    (hp.trans (by simpa using hq 1 (by dsimp [q]; omega))) (root_nilpotency R i)
  · intro j k m
    obtain ⟨v, hv, hval⟩ := hh j k m
    exact ⟨v, hv, hval.trans (hq c (by dsimp [q]; omega))⟩
  · exact (hx j).trans (hq a (by dsimp [q]; omega))
  · exact (hy j).trans (hq b (by dsimp [q]; omega))

private theorem logCoords_inv_norm (i : ι) (x : (R.group i).G) :
    ‖ChartSpec.logCoords (R.basis i).basis x⁻¹‖ = ‖ChartSpec.logCoords (R.basis i).basis x‖ := by
  have h : ChartSpec.logCoords (R.basis i).basis x⁻¹ = -ChartSpec.logCoords (R.basis i).basis x :=
    funext fun m => logCoords_inv _ _ _
  rw [h, norm_neg]

private theorem sample_error_bound {A : DescentData R} {D : ℕ} {U : ι → ℝ}
    (hA : IsDescentState l R A) (hS : IsSelected l A D U) (q : ℕ) :
    ∃ b : ℕ, ∀ᶠ i in l, ∀ (e : ↥(A.retained i)) (j : ℕ), j ≤ q →
      ‖ChartSpec.logCoords (R.basis i).basis
        (A.error i e (R.root i * Real.exp (U i / R.scale i * ((j : ℝ) * sigma A U i e))))‖ ≤
        Real.log (R.scale i) ^ b := by
  obtain ⟨K, hK, hwin⟩ := sample_in_window hA.1 hS q
  obtain ⟨b, hb⟩ := hA.2.2.2.2.2.1 K hK 0
  have hlog := (Real.tendsto_log_atTop.comp hA.1.1).eventually_ge_atTop 1
  refine ⟨b, ?_⟩
  filter_upwards [hb, hwin, hlog] with i hi hw hl
  intro e j hj
  apply (pi_norm_le_iff_of_nonneg (pow_nonneg (zero_le_one.trans hl) b)).2
  intro m
  simpa only [iteratedDeriv_zero, Real.norm_eq_abs, Function.comp_apply] using
    (hi e _ (hw e j hj) m).2

private theorem bounded_samples {A : DescentData R} {D : ℕ} {U : ι → ℝ}
    (hA : IsDescentState l R A) (hS : IsSelected l A D U)
    (hH : ∃ b : ℕ, ∀ᶠ i in l,
      (R.basis i).structureConstantsHeightAtMost (Real.log (R.scale i) ^ b)) :
    ∀ q : ℕ, ∃ b : ℕ, ∀ᶠ i in l, ∀ (e : ↥(A.retained i)) (j : ℕ), j ≤ q →
      ‖ChartSpec.logCoords (R.basis i).basis (L₀ A U i e ((j : ℝ) * sigma A U i e))‖ ≤
        Real.log (R.scale i) ^ b := by
  have hE := exact_iteration l R A D U hA hS
  have hP := (Real.tendsto_log_atTop.comp hA.1.1).eventually_ge_atTop (R.dimension + 2 : ℝ)
  intro q
  induction q with
  | zero =>
    obtain ⟨b, hb⟩ := hA.2.2.2.1
    refine ⟨b, ?_⟩
    filter_upwards [hb, hE] with i hi he
    intro e j hj
    have : j = 0 := by omega
    subst j
    rw [he e 0, iteratedError, one_mul]
    exact hi
  | succ q ih =>
    obtain ⟨c, hc⟩ := sample_error_bound hA hS q
    obtain ⟨b, hb⟩ := ih
    let x (i : ι) (e : ↥(A.retained i)) := A.error i e
      (R.root i * Real.exp (U i / R.scale i * ((q : ℝ) * sigma A U i e)))
    let y (i : ι) (e : ↥(A.retained i)) := L₀ A U i e ((q : ℝ) * sigma A U i e)
    obtain ⟨k, hk⟩ := eventual_mul_bound hP hH x y
      ⟨c, hc.mono fun _ h e => h e q le_rfl⟩ ⟨b, hb.mono fun _ h e => h e q le_rfl⟩
    refine ⟨max b k, ?_⟩
    filter_upwards [hP, hb, hk, hE] with i hp hi hk he
    have hlog : 1 ≤ Real.log (R.scale i) := by
      change (R.dimension + 2 : ℝ) ≤ Real.log (R.scale i) at hp
      linarith [Nat.cast_nonneg (α := ℝ) R.dimension]
    intro e j hj
    by_cases hjq : j ≤ q
    · exact (hi e j hjq).trans (pow_le_pow_right₀ hlog (le_max_left ..))
    · have hj' : j = q + 1 := by omega
      subst j
      have hprod : L₀ A U i e (((q + 1 : ℕ) : ℝ) * sigma A U i e) = x i e * y i e := by
        rw [he e (q + 1)]
        unfold x y
        rw [he e q, iteratedError, mul_assoc]
      rw [hprod]
      exact (hk e).trans (pow_le_pow_right₀ hlog (le_max_right ..))
private theorem bounded_direction {A : DescentData R} {D : ℕ} {U : ι → ℝ}
    (hA : IsDescentState l R A) (hS : IsSelected l A D U)
    (hH : ∃ b : ℕ, ∀ᶠ i in l,
      (R.basis i).structureConstantsHeightAtMost (Real.log (R.scale i) ^ b)) :
    ∃ b : ℕ, ∀ᶠ i in l, ∀ e, ‖(R.basis i).basis.equivFun (W A U i e)‖ ≤ R.scale i ^ b := by
  obtain ⟨C, hC⟩ := hA.1.2.1
  have ⟨B, hs⟩ := hS
  obtain ⟨K, hK, hwin⟩ := sample_in_window hA.1 hS 1
  obtain ⟨d, b, hPoly⟩ := hA.2.2.1
  obtain ⟨b₀, hroot⟩ := hA.2.2.2.1
  obtain ⟨b₁, herror⟩ := sample_error_bound hA hS 0
  have hP := hA.1.1.eventually_ge_atTop (R.dimension + 2 : ℝ)
  have hpromote : ∀ᶠ i in l, 1 ≤ Real.log (R.scale i) ∧ Real.log (R.scale i) ≤ R.scale i :=
    ((Real.tendsto_log_atTop.comp hA.1.1).eventually_ge_atTop 1).and hC |>.mono
      fun i hi => ⟨hi.1, (Real.log_le_sub_one_of_pos (zero_lt_one.trans hi.2.1.2.1)).trans (by linarith)⟩
  have hH' : ∃ b : ℕ, ∀ᶠ i in l, (R.basis i).structureConstantsHeightAtMost (R.scale i ^ b) := by
    obtain ⟨b, hb⟩ := hH
    refine ⟨b, ?_⟩
    filter_upwards [hpromote, hb] with i hp hi
    intro j k m
    obtain ⟨a, ha, hheight⟩ := hi j k m
    exact ⟨a, ha, hheight.trans (pow_le_pow_left₀ (by linarith) hp.2 _)⟩
  let x (i : ι) (e : ↥(A.retained i)) := (A.g i (R.root i))⁻¹
  let y (i : ι) (e : ↥(A.retained i)) := (A.error i e (R.root i))⁻¹
  let z (i : ι) (e : ↥(A.retained i)) :=
    A.g i (R.root i * Real.exp (U i / R.scale i * sigma A U i e))
  have hx : ∃ a : ℕ, ∀ᶠ i in l, ∀ e, ‖ChartSpec.logCoords (R.basis i).basis (x i e)‖ ≤ R.scale i ^ a := by
    refine ⟨b₀, ?_⟩
    filter_upwards [hroot, hpromote] with i hi hp
    intro e
    dsimp only [x]
    rw [logCoords_inv_norm]
    exact hi.trans (pow_le_pow_left₀ (by linarith) hp.2 _)
  have hy : ∃ a : ℕ, ∀ᶠ i in l, ∀ e, ‖ChartSpec.logCoords (R.basis i).basis (y i e)‖ ≤ R.scale i ^ a := by
    refine ⟨b₁, ?_⟩
    filter_upwards [herror, hpromote] with i hi hp
    intro e
    dsimp only [y]
    rw [logCoords_inv_norm]
    exact (by simpa using hi e 0 le_rfl :
      ‖ChartSpec.logCoords (R.basis i).basis (A.error i e (R.root i))‖ ≤ _).trans
        (pow_le_pow_left₀ (by linarith) hp.2 _)
  have hz : ∃ a : ℕ, ∀ᶠ i in l, ∀ e, ‖ChartSpec.logCoords (R.basis i).basis (z i e)‖ ≤ R.scale i ^ a := by
    refine ⟨2 * d + b + 1, ?_⟩
    filter_upwards [hC, hwin, hPoly, hA.1.1.eventually_ge_atTop (|C| + K + 1),
      hA.1.1.eventually_ge_atTop (d + 1 : ℝ), eventually_radius_le hA.1 1 zero_le_one] with
      i hi hw hp hNlarge hd hr
    have hN₁ := hi.1.2.1.le
    have hy₀ : 0 ≤ R.root i := (div_nonneg (by linarith) (by linarith [hi.1.1])).trans hi.2.1
    obtain ⟨X, hX, hp⟩ := hp
    intro e
    let t := R.root i * Real.exp (U i / R.scale i * sigma A U i e)
    have ht : |t - R.root i| ≤ K * R.radius i := by
      simpa [window, t] using hw e 1 le_rfl
    have hsize : |t| ≤ R.scale i ^ 2 := by
      calc
        |t| = |(t - R.root i) + R.root i| := by ring_nf
        _ ≤ |t - R.root i| + |R.root i| := abs_add_le _ _
        _ ≤ K * R.radius i + C * R.scale i := add_le_add ht (by rw [abs_of_nonneg hy₀]; exact hi.2.2)
        _ ≤ K * R.scale i + C * R.scale i := by
          exact add_le_add_left (mul_le_mul_of_nonneg_left (by simpa using hr) hK.le) _
        _ = (K + C) * R.scale i := by ring
        _ ≤ R.scale i ^ 2 := by
          rw [pow_two]
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          rw [abs_of_nonneg (by linarith [hi.1.1])] at hNlarge
          linarith
    change ‖(R.basis i).basis.equivFun ((R.group i).log (A.g i t))‖ ≤ _
    rw [hp t, map_sum]
    calc
      _ ≤ ∑ j : Fin (d + 1), ‖(R.basis i).basis.equivFun (t ^ (j : ℕ) • X j)‖ :=
        norm_sum_le _ _
      _ ≤ (d + 1 : ℝ) * R.scale i ^ (2 * d + b) := by
        have hsum : (∑ _ : Fin (d + 1), R.scale i ^ (2 * d + b)) =
            (d + 1 : ℝ) * R.scale i ^ (2 * d + b) := by simp [nsmul_eq_mul]
        rw [← hsum]
        apply Finset.sum_le_sum
        intro j _
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_pow, pow_add, pow_mul]
        have hpow := (pow_le_pow_left₀ (abs_nonneg t) hsize (j : ℕ)).trans
          (pow_le_pow_right₀ (one_le_pow₀ hN₁) (Nat.lt_succ_iff.mp j.isLt))
        exact mul_le_mul hpow (hX j) (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [pow_succ, mul_comm (d + 1 : ℝ)]
        exact mul_le_mul_of_nonneg_left hd (by positivity)
  obtain ⟨k, hk⟩ := eventual_mul_bound hP hH' (fun i e => x i e * y i e) z
    (eventual_mul_bound hP hH' x y hx hy) hz
  refine ⟨k, ?_⟩
  filter_upwards [hk, hA.2.2.2.2.2.2.2, hC, hs] with i hk hi hc hS
  intro e
  have hU : 0 < U i :=
    (div_pos (Real.rpow_pos_of_pos (Real.log_pos hc.1.2.1) _) (by norm_num)).trans_le hS.1.2.2.1
  have hId := ((hi.2.2.2 e e.property).2 (R.root i)).2
  have hdilate : dilation R i (A.center i) (A.sign i) e =
      Real.exp (U i / R.scale i * sigma A U i e) := by
    unfold dilation sigma SpGapsSpec.normalizedGap
    congr 1
    field_simp
  rw [hdilate, mul_comm (Real.exp _)] at hId
  have hγ : x i e * y i e * z i e = A.latticeConstant i e := by
    unfold x y z
    rw [hId]
    group
  have hb := hk e
  rw [hγ] at hb
  have hσ : 1 ≤ sigma A U i e := (hS.2 e).1
  rw [W, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hσ)).trans hb

end GroupEstimates
section CoordinatePolynomials

open private fromCoords_repr from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart

open MvPolynomial

private theorem substitution_degree {α β : Type*} (p : MvPolynomial α ℚ)
    (F : α → MvPolynomial β ℝ) (k : ℕ) (hF : ∀ a, (F a).totalDegree ≤ k) :
    (eval₂ (C.comp (Rat.castHom ℝ)) F p).totalDegree ≤ k * p.totalDegree := by
  classical
  rw [eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro s hs
  change (C ((p.coeff s : ℚ) : ℝ) * ∏ a ∈ s.support, F a ^ s a).totalDegree ≤ _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ s.support, k * s a := Finset.sum_le_sum fun a _ =>
      (totalDegree_pow _ _).trans (by rw [mul_comm k]; gcongr; exact hF a)
    _ = k * (s.sum fun _ e => e) := by rw [Finsupp.sum, Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (le_totalDegree hs)

private def exponentPair : ℕ × ℕ ↪ (Fin 2 →₀ ℕ) where
  toFun jm := Finsupp.equivFunOnFinite.symm (Fin.cases jm.1 (fun _ => jm.2))
  inj' := by
    intro a b h
    have h' := Finsupp.equivFunOnFinite.symm.injective h
    exact Prod.ext (congrFun h' 0) (congrFun h' 1)

private theorem eval_exponentialPolynomial (q : MvPolynomial (Fin 2) ℝ)
    (k : ℕ) (h : q.totalDegree ≤ k) (δ : ℝ) :
    ExponentialPolynomial k k δ (fun t => eval (Fin.cases t (fun _ => Real.exp (δ * t))) q) := by
  classical
  refine ⟨fun j m => q.coeff (exponentPair ((j : ℕ), (m : ℕ))), ?_⟩
  intro x
  let z : Fin 2 → ℝ := Fin.cases x (fun _ => Real.exp (δ * x))
  let e : Fin (k + 1) × Fin (k + 1) ↪ (Fin 2 →₀ ℕ) :=
    (Function.Embedding.prodMap ⟨Fin.val, Fin.val_injective⟩
      ⟨Fin.val, Fin.val_injective⟩).trans exponentPair
  have hsupport : q.support ⊆ Finset.univ.map e := by
    intro u hu
    have hn : u 0 + u 1 ≤ k := by
      have hu' := (le_totalDegree hu).trans h
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hu'
    refine Finset.mem_map.2 ⟨(⟨u 0, by omega⟩, ⟨u 1, by omega⟩), Finset.mem_univ _, ?_⟩
    ext j
    fin_cases j <;> rfl
  change eval z q = _
  rw [eval_eq, Finset.sum_subset hsupport (fun u _ hnot => by
    rw [notMem_support_iff.mp hnot, zero_mul]), Finset.sum_map]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
  rw [← Finsupp.prod, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  change _ * (x ^ (j : ℕ) * Real.exp (δ * x) ^ (m : ℕ)) = _
  rw [← Real.exp_nat_mul, ← mul_assoc ((m : ℕ) : ℝ), ← mul_assoc (q.coeff _) (x ^ _)]
  rfl

variable {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}

private theorem coordinate_exp_polynomials {A : DescentData R} (U : ι → ℝ)
    (hA : IsDescentState l R A)
    (hH : ∃ b : ℕ, ∀ᶠ i in l,
      (R.basis i).structureConstantsHeightAtMost (Real.log (R.scale i) ^ b)) :
    ∃ J M : ℕ, ∀ᶠ i in l, ∀ e (m : Fin R.dimension),
      ExponentialPolynomial J M (U i / R.scale i)
        (fun x => ChartSpec.logCoords (R.basis i).basis (L₀ A U i e x) m) := by
  obtain ⟨p, C, hBCH⟩ := Chart.multiplication.{u,v} R.filtrationDegree
  obtain ⟨k, b, hPoly⟩ := hA.2.2.1
  obtain ⟨c, hH⟩ := hH
  refine ⟨max 1 k * p, max 1 k * p, ?_⟩
  filter_upwards [hPoly, hH, (Real.tendsto_log_atTop.comp hA.1.1).eventually_ge_atTop 1] with
    i hPoly hH hS
  obtain ⟨V, _, hV⟩ := hPoly
  let B := (R.basis i).basis
  let G := R.group i
  let M := ⌈Real.log (R.scale i) ^ c⌉₊
  have hS : 1 ≤ Real.log (R.scale i) := hS
  have hM : 1 ≤ M := Nat.one_le_ceil_iff.mpr (by positivity)
  have hRat : ChartSpec.RationalBasis B M := by
    intro j k m
    obtain ⟨a, ha, h⟩ := hH j k m
    exact ⟨a, ha, h.trans (Nat.le_ceil _)⟩
  obtain ⟨Q, hQ, _, _, heval, _⟩ := (hBCH G R.dimension M B (root_nilpotency R i) hM hRat).1
  intro e m
  let F : Fin 2 × Fin R.dimension → MvPolynomial (Fin 2) ℝ := fun jm =>
    Fin.cases (∑ j : Fin (k + 1), MvPolynomial.C
        (R.root i ^ (j : ℕ) * B.repr (V j) jm.2) * MvPolynomial.X 1 ^ (j : ℕ))
      (fun _ => MvPolynomial.C (-B.repr (W A U i e) jm.2) * MvPolynomial.X 0) jm.1
  have hF : ∀ a, (F a).totalDegree ≤ max 1 k := by
    rintro ⟨j, m⟩
    fin_cases j
    · change (∑ j : Fin (k + 1), MvPolynomial.C
          (R.root i ^ (j : ℕ) * B.repr (V j) m) * (MvPolynomial.X (1 : Fin 2)) ^ (j : ℕ)).totalDegree ≤ _
      refine (totalDegree_finsetSum _ _).trans ?_
      apply Finset.sup_le
      intro j hj
      exact (totalDegree_mul _ _).trans (by
        rw [totalDegree_C, zero_add, totalDegree_X_pow]
        exact (Nat.lt_succ_iff.mp j.isLt).trans (le_max_right ..))
    · change (MvPolynomial.C (-B.repr (W A U i e) m) * MvPolynomial.X (0 : Fin 2)).totalDegree ≤ _
      exact (totalDegree_mul _ _).trans (by
        simp only [totalDegree_C, totalDegree_X, zero_add]; exact le_max_left ..)
  let q := eval₂ (MvPolynomial.C.comp (Rat.castHom ℝ)) F (Q m)
  have hdeg : q.totalDegree ≤ max 1 k * p :=
    (substitution_degree _ _ _ hF).trans (Nat.mul_le_mul_left _ (hQ m))
  have hf : (fun x => ChartSpec.logCoords B (L₀ A U i e x) m) =
      fun x => eval (Fin.cases x (fun _ => Real.exp (U i / R.scale i * x))) q := by
    funext x
    let z : Fin 2 → ℝ := Fin.cases x (fun _ => Real.exp (U i / R.scale i * x))
    let u := fun j => eval z (F j)
    have heval' : eval z q = ChartSpec.eval (Q m) u := by
      unfold q ChartSpec.eval u
      change eval₂Hom (RingHom.id ℝ) z (eval₂ _ _ _) = _
      rw [eval₂_comp_left]
      congr 1
      ext r
      simp
    rw [heval', ← heval u m]
    have hfirst : (fun j => u (0, j)) = ChartSpec.logCoords B
        (A.g i (R.root i * Real.exp (U i / R.scale i * x))) := by
      funext j
      unfold u F z ChartSpec.logCoords
      simp only [Fin.cases_zero, map_sum, map_mul, eval_C, map_pow, eval_X,
        hV, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, mul_pow]
      have hcases : Fin.cases x (fun _ : Fin 1 => Real.exp (U i / R.scale i * x)) 1 =
          Real.exp (U i / R.scale i * x) := rfl
      rw [hcases]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hsecond : (fun j => u (1, j)) = ChartSpec.logCoords B
        (G.exp ((-x) • W A U i e)) := by
      funext j
      change eval z (MvPolynomial.C (-B.repr (W A U i e) j) * MvPolynomial.X 0) = _
      change _ = B.repr (G.log (G.exp ((-x) • W A U i e))) j
      rw [(Bch.diffeomorphism G).1]
      simp [z, Fin.cases_zero, mul_comm]
    dsimp only at heval ⊢
    have hfrom (a : G.G) : ChartSpec.fromCoords B (ChartSpec.logCoords B a) = G.log a :=
      fromCoords_repr B _
    rw [hfirst, hsecond, hfrom, hfrom,
      (Bch.diffeomorphism G).2.1, (Bch.diffeomorphism G).2.1]
    rfl
  rw [hf]
  exact eval_exponentialPolynomial q _ hdeg _

end CoordinatePolynomials
section LogarithmicWindow

open private eventually_radius_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInvariant

open Set
open scoped Topology

private def logArgument (κ y : ℝ) (t : ℝ) : ℝ := κ * Real.log (t / y)

private theorem logArgument_smooth (κ : ℝ) {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    ContDiffAt ℝ ∞ (logArgument κ y) t :=
  contDiffAt_const.mul ((Real.contDiffAt_log.2 (div_ne_zero ht.ne' hy.ne')).comp t
    (contDiffAt_id.div contDiffAt_const hy.ne'))

private theorem logArgument_deriv_bound (κ : ℝ) {y t : ℝ} (hy : 0 < y) (ht : 1 ≤ t)
    (n : ℕ) :
    |iteratedDeriv (n + 1) (logArgument κ y) t| ≤ |κ| / t * (n.factorial : ℝ) := by
  have ht₀ := zero_lt_one.trans_le ht
  have heq : logArgument κ y =ᶠ[𝓝 t] (fun x => κ * (Real.log x - Real.log y)) :=
    (lt_mem_nhds ht₀).mono fun x hx => by
      simp only [logArgument, Real.log_div (ne_of_gt hx) hy.ne']
  rw [heq.iteratedDeriv_eq, iteratedDeriv_succ']
  have heq' : deriv (fun u => κ * (Real.log u - Real.log y)) =
      (fun x => κ * x⁻¹) := by
    funext x
    rw [deriv_const_mul_field, deriv_sub_const, Real.deriv_log]
  rw [heq', iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate, iter_deriv_inv]
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial),
    abs_of_pos (zpow_pos ht₀ (-1 - (n : ℤ)))]
  have hz : t ^ (-1 - (n : ℤ)) ≤ t⁻¹ := by
    have hle : -1 - (n : ℤ) ≤ (-1 : ℤ) := by omega
    simpa using zpow_le_zpow_right₀ ht hle
  calc
    _ ≤ |κ| * ((n.factorial : ℝ) * t⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (by positivity)) (abs_nonneg _)
    _ = _ := by ring

private theorem log_ratio_bound {t y L : ℝ} (hL : 0 < L) (ht : L ≤ t) (hy : L ≤ y) :
    |Real.log (t / y)| ≤ |t - y| / L := by
  have ht₀ := hL.trans_le ht
  have hy₀ := hL.trans_le hy
  have h1 := Real.log_le_sub_one_of_pos (div_pos ht₀ hy₀)
  have h2 := Real.one_sub_inv_le_log_of_pos (div_pos ht₀ hy₀)
  rw [inv_div] at h2
  have huv : (t - y) / y = t / y - 1 := by field_simp
  have hvu : (y - t) / t = y / t - 1 := by field_simp
  rw [← huv] at h1
  have h2' : -Real.log (t / y) ≤ (y - t) / t := by linarith
  have ha : (t - y) / y ≤ |t - y| / L :=
    (div_le_div_of_nonneg_right (le_abs_self _) hy₀.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hL hy)
  have hb : (y - t) / t ≤ |t - y| / L := by
    rw [← abs_sub_comm]
    exact (div_le_div_of_nonneg_right (le_abs_self _) ht₀.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hL ht)
  exact abs_le.2 ⟨by linarith [h2'.trans hb], h1.trans ha⟩

variable {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}

private theorem window_scales {A : DescentData R} {D : ℕ} {U : ι → ℝ}
    (hR : IsRootScale l R) (hU : IsSelected l A D U) {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ i in l,
      let N := R.scale i
      let S := Real.log N
      let r := R.radius i
      let P := 1 + K * r / U i
      1 ≤ S ∧ 0 < U i ∧ 1 ≤ P ∧ P ≤ S ^ (SpScaleSpec.K0 D + 2) ∧
      (U i)⁻¹ ≤ 2 * S ^ (SpScaleSpec.K0 D) ∧
      2 * (U i / N) ≤ η ∧ (2 * (U i / N)) * P ≤ 1 ∧
      0 < R.root i ∧ ∀ t ∈ window R i C,
        1 ≤ t ∧ N ≤ K * t ∧ |logArgument (N / U i) (R.root i) t| ≤ P := by
  obtain ⟨B, hB⟩ := hR.2.1
  obtain ⟨H, hH⟩ := hU
  let K := max 1 (2 * B * (C + 1))
  let H₁ := max 1 H
  have hK : 1 ≤ K := le_max_left ..
  have hH₁ : 1 ≤ H₁ := le_max_left ..
  have hR₁ := hR.1.eventually_ge_atTop (2 * |B|)
  have hlog := (Real.tendsto_log_atTop.comp hR.1).eventually_ge_atTop (1 + 2 * K * |B|)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hB, hH, hR₁, hlog,
    eventually_radius_le hR (2 * |B| * C) (by positivity),
    eventually_radius_le hR (2 * H₁ / η) (by positivity),
    eventually_radius_le hR (2 * (H₁ + K)) (by positivity)] with i hb hh hn hS hrad hη' hsmall
  rcases hb with ⟨⟨hB₁, hN₁, _, _, hr, hrUpper, _⟩, hy, _⟩
  have hBpos : 0 < B := zero_lt_one.trans_le hB₁
  have hN : 0 < R.scale i := zero_lt_one.trans hN₁
  have hS₁ : 1 ≤ Real.log (R.scale i) := by
    change 1 + 2 * K * |B| ≤ Real.log (R.scale i) at hS
    linarith [mul_nonneg (show 0 ≤ 2 * K by linarith) (abs_nonneg B)]
  have hUpos : 0 < U i :=
    (div_pos (Real.rpow_pos_of_pos (Real.log_pos hN₁) _) (by norm_num)).trans_le hh.1.2.2.1
  have hUup : U i ≤ H₁ * R.radius i :=
    hh.1.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hr))
  have hUinv : (U i)⁻¹ ≤ 2 * Real.log (R.scale i) ^ (SpScaleSpec.K0 D) := by
    have hlower := hh.1.2.2.1
    rw [SpGapsSpec.smallGapCutoff, Real.rpow_neg (by positivity), Real.rpow_natCast] at hlower
    apply (inv_le_comm₀ hUpos (by positivity)).mpr
    convert hlower using 1
    field_simp
  have hRinv : K * R.radius i / U i ≤ (2 * K * B) *
      Real.log (R.scale i) ^ (SpScaleSpec.K0 D + 1) := by
    rw [div_eq_mul_inv, pow_succ]
    have hK₀ : 0 ≤ K := zero_le_one.trans hK
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hrUpper hK₀) hUinv
      (inv_nonneg.mpr hUpos.le) (mul_nonneg hK₀ (mul_nonneg hBpos.le (zero_le_one.trans hS₁)))
    convert hm using 1
    all_goals ring
  have hP : 1 ≤ 1 + K * R.radius i / U i :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (zero_le_one.trans hK) (zero_le_one.trans hr)) hUpos.le)
  have hP' : 1 + K * R.radius i / U i ≤ Real.log (R.scale i) ^ (SpScaleSpec.K0 D + 2) := by
    have hb' : 1 + 2 * K * B ≤ Real.log (R.scale i) := by
      simpa [abs_of_pos hBpos, Function.comp_def] using hS
    rw [show SpScaleSpec.K0 D + 2 = (SpScaleSpec.K0 D + 1) + 1 by omega, pow_succ]
    have hp := one_le_pow₀ (n := SpScaleSpec.K0 D + 1) hS₁
    nlinarith [mul_le_mul_of_nonneg_left hb' (show 0 ≤ Real.log (R.scale i) ^
      (SpScaleSpec.K0 D + 1) by positivity)]
  have hη'' : 2 * (U i / R.scale i) ≤ η := by
    rw [← mul_div_assoc, div_le_iff₀ hN]
    have hrη := mul_le_mul_of_nonneg_left hη' hη.le
    have hη₁ : η * (2 * H₁ / η * R.radius i) = 2 * (H₁ * R.radius i) := by field_simp
    rw [hη₁] at hrη
    exact (mul_le_mul_of_nonneg_left hUup (by norm_num)).trans (by simpa [mul_comm] using hrη)
  have hsmall' : 2 * (U i / R.scale i) * (1 + K * R.radius i / U i) ≤ 1 := by
    have hid : 2 * (U i / R.scale i) * (1 + K * R.radius i / U i) =
        2 * (U i + K * R.radius i) / R.scale i := by field_simp
    rw [hid, div_le_one hN]
    calc
      2 * (U i + K * R.radius i) ≤ 2 * (H₁ * R.radius i + K * R.radius i) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hUup _) (by norm_num)
      _ = 2 * (H₁ + K) * R.radius i := by ring
      _ ≤ _ := hsmall
  have hy₁ : R.scale i / (2 * B) ≤ R.root i := by
    apply le_trans _ hy
    exact div_le_div_of_nonneg_left hN.le hBpos (by linarith)
  refine ⟨hS₁, hUpos, hP, hP', hUinv, hη'', hsmall',
    (div_pos hN (by positivity)).trans_le hy₁, ?_⟩
  intro t ht
  have hclose : |t - R.root i| ≤ C * R.radius i := ht
  have hrad' : C * R.radius i ≤ R.scale i / (2 * B) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * B)]
    rw [abs_of_pos hBpos] at hrad
    convert hrad using 1
    all_goals ring
  have ht' : R.scale i / (2 * B) ≤ t := by
    have hhalf : R.scale i / B = 2 * (R.scale i / (2 * B)) := by field_simp
    linarith [abs_le.mp hclose, hy, hhalf]
  have ht₁ : 1 ≤ t := by
    rw [abs_of_pos hBpos] at hn
    have h := (le_div_iff₀ (by positivity : 0 < 2 * B)).2 (show 1 * (2 * B) ≤ R.scale i by linarith)
    exact h.trans ht'
  have hKt : R.scale i ≤ K * t := by
    have hK' : 2 * B ≤ K := (by nlinarith [mul_nonneg hBpos.le hC.le] :
      2 * B ≤ 2 * B * (C + 1)).trans (le_max_right ..)
    exact ((div_le_iff₀ (by positivity : 0 < 2 * B)).1 ht').trans
      (by rw [mul_comm t]; exact mul_le_mul_of_nonneg_right hK' (by linarith))
  have hlog' := log_ratio_bound (div_pos hN (by positivity : 0 < 2 * B)) ht' hy₁
  have hsize : |logArgument (R.scale i / U i) (R.root i) t| ≤ K * R.radius i / U i := by
    rw [logArgument, abs_mul, abs_of_pos (div_pos hN hUpos)]
    calc
      _ ≤ R.scale i / U i * (C * R.radius i / (R.scale i / (2 * B))) :=
        mul_le_mul_of_nonneg_left (hlog'.trans (div_le_div_of_nonneg_right hclose (by positivity)))
          (by positivity)
      _ = (2 * B * C) * R.radius i / U i := by field_simp
      _ ≤ _ := by
        have hKK : 2 * B * C ≤ K :=
          (by nlinarith : 2 * B * C ≤ 2 * B * (C + 1)).trans (le_max_right ..)
        gcongr
  exact ⟨ht₁, hKt, hsize.trans (by linarith)⟩

end LogarithmicWindow
section Transfer

open Set

private theorem norm_derivative_comp_at {f g : ℝ → ℝ} {t : ℝ} {j : ℕ}
    (ht : 0 < t) (hf : ContDiff ℝ ∞ f) (hg : ContDiffOn ℝ ∞ g (Ioi 0))
    (A B : ℝ)
    (hA : ∀ a ≤ j, |iteratedDeriv a f (g t)| ≤ A)
    (hB : ∀ a, 1 ≤ a → a ≤ j → |iteratedDeriv a g t| ≤ B ^ a) :
    |iteratedDeriv j (fun s => f (g s)) t| ≤ (j.factorial : ℝ) * A * B ^ j := by
  have hs : UniqueDiffOn ℝ (Ioi 0 : Set ℝ) := isOpen_Ioi.uniqueDiffOn
  have ht' : t ∈ Ioi (0 : ℝ) := ht
  have hat (a : ℕ) : ContDiffAt ℝ a g t :=
    ((hg t ht').contDiffAt (isOpen_Ioi.mem_nhds ht')).of_le
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl a).le
  have hout : ContDiffAt ℝ j (f ∘ g) t :=
    (hf.contDiffAt.of_le (ENat.natCast_lt_of_coe_top_le_withTop le_rfl j).le).comp t (hat j)
  have hbound := norm_iteratedFDerivWithin_comp_le hf.contDiffOn hg
    (ENat.natCast_lt_of_coe_top_le_withTop le_rfl j).le uniqueDiffOn_univ hs
    (Set.mapsTo_univ _ _) ht' (C := A) (D := B) (fun a ha => by
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      exact hA a ha) (fun a ha hb => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (hat a) ht',
        norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      exact hB a ha hb)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs hout ht',
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hbound
  exact hbound

variable {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}

private theorem controlled_from_samples {A : DescentData R} {D : ℕ} {U : ι → ℝ}
    (hR : IsRootScale l R) (hU : IsSelected l A D U)
    (hpoly : ∃ J M : ℕ, ∀ᶠ i in l, ∀ e (m : Fin R.dimension),
      ExponentialPolynomial J M (U i / R.scale i)
        (fun x => ChartSpec.logCoords (R.basis i).basis (L₀ A U i e x) m))
    (hSamples : ∀ q : ℕ, ∃ b : ℕ, ∀ᶠ i in l, ∀ e (j : ℕ), j ≤ q →
      ‖ChartSpec.logCoords (R.basis i).basis (L₀ A U i e ((j : ℝ) * sigma A U i e))‖ ≤
        Real.log (R.scale i) ^ b) :
    Controlled l R (L₁ A U) := by
  obtain ⟨J, M, hpoly⟩ := hpoly
  let d := (M + 1) * (J + 1)
  obtain ⟨b, hb⟩ := hSamples d
  obtain ⟨η, hη, hScalar⟩ := scalar_interpolation J M
  have ⟨H, hH⟩ := hU
  intro C hC j
  obtain ⟨K, hK, hwindow⟩ := window_scales hR hU hC hη
  choose F hFpos hF using hScalar
  let F₀ := ∑ a : Fin (j + 1), F a
  have hF₀ (a : ℕ) (ha : a ≤ j) : F a ≤ F₀ :=
    Finset.single_le_sum (f := fun a : Fin (j + 1) => F a) (fun i _ => (hFpos i).le)
      (Finset.mem_univ ⟨a, Nat.lt_succ_of_le ha⟩)
  let n := b + (SpScaleSpec.K0 D + 2) * (d - 1)
  let k := SpScaleSpec.K0 D + 1
  refine ⟨n + k * j + 1, ?_⟩
  have hSlarge : ∀ᶠ i in l, max (2 * K * (j.factorial : ℝ)) ((j.factorial : ℝ) * F₀) ≤
      Real.log (R.scale i) :=
    (Real.tendsto_log_atTop.comp hR.1).eventually_ge_atTop _
  obtain ⟨C₀, hR₀⟩ := hR.2.1
  filter_upwards [hpoly, hb, hwindow, hH, hSlarge, hR₀] with i hi hiSamples hw hs hl hR₀
  rcases hw with ⟨hS, hUi, hP, hP', hUinv, hδ, hδP, hy, hw⟩
  intro e t ht m
  let f := fun x => ChartSpec.logCoords (R.basis i).basis (L₀ A U i e x) m
  let κ := R.scale i / U i
  let P := 1 + K * R.radius i / U i
  let x := logArgument κ (R.root i) t
  let S := Real.log (R.scale i)
  let σ := sigma A U i e
  have hσ : 1 ≤ σ := (hs.2 e).1
  have hσ₂ : σ ≤ 2 := (hs.2 e).2
  have hN : 0 < R.scale i := zero_lt_one.trans hR₀.1.2.1
  have ⟨ht₁, htK, hx⟩ := hw t ht
  have ht₀ := zero_lt_one.trans_le ht₁
  have hf := hi e m
  have hfsm := (exponentialPolynomial_jet hf).1
  have hg := rescale_exponentialPolynomial hf σ
  have hδ₁ : |σ * (U i / R.scale i)| ≤ 2 * (U i / R.scale i) := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hσ₂ (by positivity)
  have hx' : |x / σ| ≤ P := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le hσ)]
    exact (div_le_self (abs_nonneg _) hσ).trans hx
  have hA (a : ℕ) (ha : a ≤ j) : |iteratedDeriv a f x| ≤ F₀ * S ^ n := by
    have hbnd := hF a (σ * (U i / R.scale i)) (S ^ b) P _ (hδ₁.trans hδ)
      (by positivity) hP ((mul_le_mul_of_nonneg_right hδ₁ (zero_le_one.trans hP)).trans hδP)
      hg (fun z hz => by
        rw [mul_comm σ]
        simpa only [Real.norm_eq_abs] using
          (norm_le_pi_norm _ m).trans (hiSamples e z (by dsimp [d]; omega)))
      (x / σ) hx'
    have hsc := congrFun (iteratedDeriv_comp_const_mul
      (hfsm.of_le (ENat.natCast_lt_of_coe_top_le_withTop le_rfl a).le) σ) (x / σ)
    have hxσ : σ * (x / σ) = x := by field_simp
    rw [hsc, hxσ, abs_mul, abs_of_pos (pow_pos (zero_lt_one.trans_le hσ) _)] at hbnd
    refine (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hσ)).trans (hbnd.trans ?_)
    unfold n
    rw [pow_add, pow_mul]
    have hout : 0 ≤ F₀ := (hFpos a).le.trans (hF₀ a ha)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (hF₀ a ha) (by positivity))
      (pow_le_pow_left₀ (zero_le_one.trans hP) hP' _) (by positivity)
      (mul_nonneg hout (by positivity))).trans (by rw [mul_assoc])
  have hArg (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ j) :
      |iteratedDeriv a (logArgument κ (R.root i)) t| ≤ (S ^ k) ^ a := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    have ha'' : (a.factorial : ℝ) ≤ j.factorial := by
      exact_mod_cast Nat.factorial_le (by omega : a ≤ j)
    have hdiv : |κ| / t ≤ K * (U i)⁻¹ := by
      rw [abs_of_pos (div_pos hN hUi)]
      apply (div_le_iff₀ ht₀).2
      rw [div_eq_mul_inv, mul_right_comm]
      exact mul_le_mul_of_nonneg_right htK (inv_nonneg.2 hUi.le)
    calc
      _ ≤ |κ| / t * (a.factorial : ℝ) := logArgument_deriv_bound κ hy ht₁ a
      _ ≤ (K * (2 * S ^ SpScaleSpec.K0 D)) * (j.factorial : ℝ) :=
        mul_le_mul (hdiv.trans (mul_le_mul_of_nonneg_left hUinv (by linarith))) ha''
          (by positivity) (by positivity)
      _ ≤ S ^ k := by
        unfold k
        rw [pow_succ]
        have hl' : 2 * K * (j.factorial : ℝ) ≤ S := (le_max_left ..).trans hl
        convert mul_le_mul_of_nonneg_left hl' (pow_nonneg (zero_le_one.trans hS) (SpScaleSpec.K0 D))
          using 1
        all_goals ring
      _ ≤ _ := by
        simpa only [pow_one] using pow_le_pow_right₀ (one_le_pow₀ hS : 1 ≤ S ^ k) ha
  have hArgSmooth : ContDiffOn ℝ ∞ (logArgument κ (R.root i)) (Ioi 0) :=
    fun s hs => (logArgument_smooth κ hy hs).contDiffWithinAt
  change ContDiffAt ℝ j (fun s => f (logArgument κ (R.root i) s)) t ∧ _
  refine ⟨(hfsm.contDiffAt.of_le (ENat.natCast_lt_of_coe_top_le_withTop le_rfl j).le).comp t
    ((logArgument_smooth κ hy ht₀).of_le (ENat.natCast_lt_of_coe_top_le_withTop le_rfl j).le), ?_⟩
  refine (norm_derivative_comp_at ht₀ hfsm hArgSmooth (F₀ * S ^ n) (S ^ k) hA hArg).trans ?_
  change _ ≤ S ^ (n + k * j + 1)
  have hl' : (j.factorial : ℝ) * F₀ ≤ S := (le_max_right ..).trans hl
  calc
    _ = S ^ n * (S ^ k) ^ j * ((j.factorial : ℝ) * F₀) := by ring
    _ ≤ S ^ n * (S ^ k) ^ j * S := mul_le_mul_of_nonneg_left hl' (by positivity)
    _ = S ^ (n + k * j + 1) := by rw [pow_succ S (n + k * j), pow_add S n, pow_mul S k j]

end Transfer

theorem descent_interpolation : descentInterpolationStatement.{w,u,v} := by
  intro ι l R A D U hA hU
  have hH := hA.1.2.2
  have hp := coordinate_exp_polynomials U hA hH
  have hs := bounded_samples hA hU hH
  exact ⟨bounded_direction hA hU hH, hp, hs, controlled_from_samples hA.1 hU hp hs⟩

end

end LocalUniformity.SpInterpolate
