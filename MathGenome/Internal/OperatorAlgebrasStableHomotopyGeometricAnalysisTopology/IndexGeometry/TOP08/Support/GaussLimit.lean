import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Normed.Group.Tannery
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.GaussLimit
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
open Filter Topology Matrix Complex MeasureTheory
namespace IndexGeometry.TOP08.Gauss
variable {n : ℕ} {A : Mat n} (h : (realMat A).IsHermitian) (hu : IsUnit A.det)

include hu in
lemma eigen_prod : |∏ j, h.eigenvalues j| = 1 := by
  have hd : (realMat A).det = (A.det : ℝ) := ((Int.castRingHom ℝ).map_det A).symm
  rw [h.det_eq_prod_eigenvalues] at hd
  change ∏ j, h.eigenvalues j = _ at hd
  rw [hd]
  rcases Int.isUnit_iff.mp hu with e|e <;> simp [e]

include hu in
lemma eigen_ne (j : Fin n) : h.eigenvalues j ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mp _ j (Finset.mem_univ _)
  intro e
  simpa [e] using eigen_prod h hu

include hu in
lemma remainder_limit (j : Fin n) :
    Tendsto (fun t => remainder h t j) (𝓝[>] 0) (𝓝 ((h.eigenvalues j : ℂ)^2)⁻¹) := by
  have hn : (h.eigenvalues j : ℂ) ≠ 0 := ofReal_ne_zero.mpr (eigen_ne h hu j)
  let f := fun t : ℝ => (-I) / ((h.eigenvalues j : ℂ) * (t - I * h.eigenvalues j))
  have hc : ContinuousAt f 0 := by unfold f; fun_prop (disch := simp [hn])
  have he : f 0 = ((h.eigenvalues j : ℂ)^2)⁻¹ := by
    simp only [f, ofReal_zero, zero_sub]
    field_simp
  rw [← he]
  apply (hc.continuousWithinAt (s := Set.Ioi 0)).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
  have hd : (t : ℂ) - I * h.eigenvalues j ≠ 0 := by
    intro e
    exact (ne_of_gt ht) (by simpa using congrArg Complex.re e)
  unfold f remainder
  field_simp
  linear_combination -(h.eigenvalues j : ℂ) * I_sq

lemma parseval (v : space n) :
    ∑ j, (h.eigenvectorBasis.repr v j)^2 = ‖v‖^2 := by
  simpa [Real.norm_eq_abs] using (EuclideanSpace.norm_sq_eq (h.eigenvectorBasis.repr v)).symm

theorem gaussian_bound : Expected.gaussian_bound := by
  intro n A h hu
  refine ⟨remainder_limit h hu, ?_⟩
  have hb : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ j, b < ((h.eigenvalues j)^2)⁻¹ := by
    rw [eventually_all]
    exact fun j => (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by have := eigen_ne h hu j; positivity)))
  obtain ⟨b,hb0,hb⟩ := (eventually_mem_set.mpr self_mem_nhdsWithin |>.and hb).exists
  change 0 < b at hb0
  have hc := mul_pos Real.pi_pos hb0
  refine ⟨_, hc, ?_, ?_⟩
  · have hi := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := ↑(Real.pi * b)) hc 0 (0 : space n)).norm
    simpa [Complex.norm_exp, ← ofReal_pow, ← ofReal_neg, ← ofReal_mul] using hi
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, b < (remainder h t j).re := by
    rw [eventually_all]
    intro j
    refine (continuous_re.continuousAt.tendsto.comp (remainder_limit h hu j)).eventually (lt_mem_nhds ?_)
    simpa [← ofReal_pow, ← ofReal_inv] using hb j
  filter_upwards [he] with t ht v
  rw [norm_exp, Real.exp_le_exp, neg_mul, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, mul_assoc]
  apply neg_le_neg
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  rw [← parseval h v, Finset.mul_sum, spectralQ, re_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← ofReal_pow, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_right (ht j).le (sq_nonneg _)

lemma coords_mul (v : space n) (i : Fin n) :
    h.eigenvectorBasis.repr ((realMat A).toEuclideanLin v) i =
    h.eigenvalues i * h.eigenvectorBasis.repr v i := by
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
    ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr h) _ _]
  have he : (realMat A).toEuclideanLin (h.eigenvectorBasis i) =
      h.eigenvalues i • h.eigenvectorBasis i :=
    WithLp.ofLp_injective 2 (h.mulVec_eigenvectorBasis i)
  rw [he, real_inner_smul_left]

lemma quad_eq (x : Fin n → ℝ) :
    ∑ i, h.eigenvalues i * (h.eigenvectorBasis.repr (WithLp.toLp 2 x) i)^2 =
    x ⬝ᵥ (realMat A) *ᵥ x := by
  let v : space n := WithLp.toLp 2 x
  have e := h.eigenvectorBasis.repr.inner_map_map v ((realMat A).toEuclideanLin v)
  simp only [PiLp.inner_apply, coords_mul, Real.inner_apply] at e
  convert e using 1
  · apply Finset.sum_congr rfl
    intro i _
    dsimp [v]
    ring
  · unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    rfl

lemma sig_eq :
    signature (realMat A).toBilin' =
    {i | 0 < h.eigenvalues i}.ncard - ({i | h.eigenvalues i < 0}.ncard : ℤ) := by
  have e : (realMat A).toBilin'.toQuadraticMap.Equivalent
      (QuadraticMap.weightedSumSquares ℝ h.eigenvalues) := by
    let b := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
    refine ⟨⟨b.symm.trans (h.eigenvectorBasis.repr.toLinearEquiv.trans b), ?_⟩⟩
    intro x
    change QuadraticMap.weightedSumSquares ℝ h.eigenvalues
      (h.eigenvectorBasis.repr (WithLp.toLp 2 x)).ofLp = (realMat A).toBilin' x x
    simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, ← sq,
      Matrix.toBilin'_apply', quad_eq]
  unfold signature
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares e,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares e]

lemma phase (a : ℝ) (ha : a ≠ 0) :
    (-(I * a)) ^ (-(1/2 : ℂ)) =
      exp (-(Real.log |a| : ℂ)/2 + ↑Real.pi * I / 4 *
        ((if 0 < a then 1 else 0) - (if a < 0 then 1 else 0))) := by
  rw [cpow_def_of_ne_zero (by simp [ha])]
  congr 1
  rcases ha.lt_or_gt with hn|hp
  · rw [abs_of_neg hn, ite_eq_right (not_lt.mpr hn.le), ite_eq_left hn,
      show -(I * (a : ℂ)) = ↑(-a) * I by push_cast; ring,
      log_ofReal_mul (neg_pos.mpr hn) I_ne_zero, log_I]
    ring
  · rw [abs_of_pos hp, ite_eq_left hp, ite_eq_right (not_lt.mpr hp.le),
      show -(I * (a : ℂ)) = ↑a * -I by ring,
      log_ofReal_mul hp (neg_ne_zero.mpr I_ne_zero), log_neg_I]
    ring

theorem factor_limit : Expected.factor_limit := by
  intro n A h hu
  have hc : ContinuousAt (factor h) 0 := by
    unfold factor ContinuousAt
    apply tendsto_finsetProd
    intro j _
    refine ContinuousAt.cpow (f := fun t : ℝ => (t : ℂ) - I * h.eigenvalues j) (g := fun _ => -(1/2 : ℂ)) (a := 0) (by fun_prop) continuousAt_const ?_
    simp [mem_slitPlane_iff, eigen_ne h hu j]
  suffices factor h 0 = exp (↑Real.pi * I * (signature (realMat A).toBilin' : ℂ) / 4) by
    rw [← this]
    exact hc.continuousWithinAt
  unfold factor
  simp only [ofReal_zero, zero_sub, phase _ (eigen_ne h hu _)]
  rw [← exp_sum, sig_eq h]
  congr 1
  have hl : ∑ j, Real.log |h.eigenvalues j| = 0 := by
    rw [← Real.log_prod (fun i _ => abs_ne_zero.mpr (eigen_ne h hu i)),
      ← Finset.abs_prod, eigen_prod h hu, Real.log_one]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_neg_distrib, ← ofReal_sum,
    hl, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  rw [Set.ncard_eq_toFinset_card, Set.ncard_eq_toFinset_card]
  simp
  ring

def term (t : ℝ) (k : ℤ) := Real.exp (-Real.pi * t * (k : ℝ)^2)
def theta (t : ℝ) := ∑' k, term t k

lemma term_sum {t : ℝ} (ht : 0 < t) : Summable (term t) := by
  have hs : Summable fun k : ℕ => term t k := by
    have ha : -Real.pi * t < 0 := by have := Real.pi_pos; nlinarith
    apply (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr ha)).of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    intro k
    rw [ ← Real.exp_nat_mul, Real.exp_le_exp, Int.cast_natCast, mul_comm (k : ℝ)]
    apply mul_le_mul_of_nonpos_left _ ha.le
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) k
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hs, by simpa [term] using hs⟩

lemma theta_inf : Tendsto theta atTop (𝓝 1) := by
  let g := fun k : ℤ => if k = 0 then (1 : ℝ) else 0
  have hsum : ∑' k, g k = 1 := by simp [g]
  rw [← hsum]
  apply tendsto_tsum_of_dominated_convergence (f := term) (term_sum zero_lt_one)
  · intro k
    by_cases hk : k = 0
    · simp [hk, term, g]
    simp only [g, ite_eq_right hk, term]
    have hc : 0 < Real.pi * (k : ℝ)^2 := by positivity
    apply Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_id.atTop_mul_const hc) : Tendsto (fun x : ℝ => x * (Real.pi * (k : ℝ)^2)) atTop atTop) |>.congr'
    exact Eventually.of_forall fun t => by simp; ring_nf
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht k
    rw [term, term, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left ht
      (neg_nonpos.mpr Real.pi_pos.le)) (sq_nonneg _)

lemma theta_zero : Tendsto (fun t => Real.sqrt t * theta t) (𝓝[>] 0) (𝓝 1) := by
  apply (theta_inf.comp tendsto_inv_nhdsGT_zero).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  change theta t⁻¹ = _
  unfold theta term
  rw [Real.tsum_exp_neg_mul_int_sq ht, ← Real.sqrt_eq_rpow, ← mul_assoc,
    mul_one_div_cancel (Real.sqrt_pos.mpr ht).ne', one_mul, div_eq_mul_inv]

lemma product_sum {t : ℝ} (ht : 0 < t) (n : ℕ) :
    HasSum (fun x : Fin n → ℤ => ∏ i, term t (x i)) (theta t ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← (Fin.consEquiv (fun _ : Fin (n+1) => ℤ)).hasSum_iff]
    have hs := term_sum ht
    have hfg := summable_mul_of_summable_norm hs.norm ih.summable.norm
    have hx := hs.hasSum.mul ih hfg
    apply hx.congr_fun
    intro x
    simp [Fin.prod_univ_succ, Fin.consEquiv]

def radial (t : ℝ) (x : Fin n → ℤ) :=
  Real.exp (-Real.pi * t * ‖lattice x‖^2)

lemma radial_sum {t : ℝ} (ht : 0 < t) (n : ℕ) :
    HasSum (radial (n := n) t) (theta t ^ n) := by
  apply (product_sum ht n).congr_fun
  intro x
  simp [radial, EuclideanSpace.norm_sq_eq, lattice, Real.norm_eq_abs, Finset.mul_sum,
    -Finset.sum_neg_distrib, Real.exp_sum, term]

lemma left_eq {t : ℝ} (ht : 0 < t) (n : ℕ) :
    left n t = ↑((Real.sqrt t * theta t)^n) := by
  rw [mul_pow, ← (radial_sum ht n).tsum_eq]
  simp [left, radial, ofReal_tsum]

theorem left_limit : Expected.left_limit := by
  intro n
  have h1 := continuous_ofReal.continuousAt.tendsto.comp (theta_zero.pow n)
  simp only [one_pow, ofReal_one] at h1
  exact h1.congr' (eventually_mem_nhdsWithin.mono fun t ht => (left_eq ht n).symm)

def coeff (t : ℝ) (i : Fin n) :=
  (h.eigenvalues i : ℂ)^2 * remainder h t i

def perturbed (t : ℝ) (x : Fin n → ℤ) :=
  exp (-↑Real.pi * t * spectralQ h (coeff h t) (lattice x))

lemma lattice_mul (x : Fin n → ℤ) :
    lattice (A *ᵥ x) = (realMat A).toEuclideanLin (lattice x) := by
  ext i
  exact (Int.castRingHom ℝ).map_mulVec A x i

lemma quad_int (x : Fin n → ℤ) :
    ∑ i, (h.eigenvalues i : ℂ) * (h.eigenvectorBasis.repr (lattice x) i : ℂ)^2 =
    ((x ⬝ᵥ A *ᵥ x : ℤ) : ℂ) := by
  have he : ((x ⬝ᵥ A *ᵥ x : ℤ) : ℝ) =
      (lattice x).ofLp ⬝ᵥ (realMat A) *ᵥ (lattice x).ofLp := by
    change (Int.castRingHom ℝ) _ = _
    rw [RingHom.map_dotProduct]
    congr 1
    exact funext ((Int.castRingHom ℝ).map_mulVec A x)
  have eq := congrArg Complex.ofReal ((quad_eq h (lattice x).ofLp).trans he.symm)
  push_cast at eq
  exact eq

include hu in
lemma dual_eq (hev : ∀ x : Fin n → ℤ, Even (x ⬝ᵥ A *ᵥ x)) {t : ℝ} (ht : 0 < t) :
    dual h t = (Real.sqrt t : ℂ)^n * ∑' x, perturbed h t x := by
  let e : (Fin n → ℤ) ≃ (Fin n → ℤ) :=
    { toFun := A.mulVec
      invFun := A⁻¹.mulVec
      left_inv := fun x => by rw [mulVec_mulVec, nonsing_inv_mul A hu, one_mulVec]
      right_inv := fun x => by rw [mulVec_mulVec, mul_nonsing_inv A hu, one_mulVec] }
  unfold dual
  rw [← e.tsum_eq]
  congr 1
  apply tsum_congr
  intro x
  change exp (-↑Real.pi * spectralQ h _ (lattice (A *ᵥ x))) = _
  have he : spectralQ h (fun j => ((t : ℂ) - I * h.eigenvalues j)⁻¹) (lattice (A *ᵥ x)) =
      I * ((x ⬝ᵥ A *ᵥ x : ℤ) : ℂ) + t * spectralQ h (coeff h t) (lattice x) := by
    rw [← quad_int h x, lattice_mul]
    unfold spectralQ
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [coords_mul, ofReal_mul]
    have hn := ofReal_ne_zero.mpr (eigen_ne h hu i)
    have ht' := ofReal_ne_zero.mpr ht.ne'
    unfold coeff remainder
    rw [show (t : ℂ) * ((h.eigenvalues i : ℂ)^2 *
      ((((t : ℂ) - I * h.eigenvalues i)⁻¹ - I / h.eigenvalues i) / t) *
      (h.eigenvectorBasis.repr (lattice x) i : ℂ)^2) =
      (h.eigenvalues i : ℂ)^2 *
      (((t : ℂ) - I * h.eigenvalues i)⁻¹ - I / h.eigenvalues i) *
      (h.eigenvectorBasis.repr (lattice x) i : ℂ)^2 by
        rw [← mul_div_assoc, div_mul_eq_mul_div, mul_div_cancel₀ _ ht']]
    ring_nf
    field_simp
    ring
  obtain ⟨k,hk⟩ := hev x
  rw [he, hk, mul_add, exp_add, show -(Real.pi : ℂ) * (I * ↑(k + k)) =
    ↑(-k) * (2 * (Real.pi : ℂ) * I) by push_cast; ring,
    exp_int_mul_two_pi_mul_I, one_mul, ← mul_assoc]
  rfl

def deviation (t : ℝ) := ∑ i, ‖coeff h t i - 1‖

include hu in
lemma deviation_zero : Tendsto (deviation h) (𝓝[>] 0) (𝓝 0) := by
  have hc (i : Fin n) : Tendsto (fun t => coeff h t i) (𝓝[>] 0) (𝓝 1) := by
    have hn := ofReal_ne_zero.mpr (eigen_ne h hu i)
    have e := (remainder_limit h hu i).const_mul ((h.eigenvalues i : ℂ)^2)
    rw [mul_inv_cancel₀ (pow_ne_zero 2 hn)] at e
    exact e
  unfold deviation
  simpa using tendsto_finsetSum (s := Finset.univ)
    (fun i _ => ((hc i).sub_const 1).norm)

lemma quad_error (t : ℝ) (v : space n) :
    ‖spectralQ h (coeff h t) v - (‖v‖ : ℂ)^2‖ ≤ deviation h t * ‖v‖^2 := by
  rw [← ofReal_pow, ← parseval h v, ofReal_sum, spectralQ, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← ofReal_pow, ← sub_one_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact Finset.single_le_sum (f := fun i => ‖coeff h t i - 1‖)
    (fun i _ => norm_nonneg _) (Finset.mem_univ i)

lemma exp_error (z : ℂ) :
    ‖exp z - 1‖ ≤ 2 * ‖z‖ * Real.exp ‖z‖ := by
  have he : 1 ≤ Real.exp ‖z‖ := Real.one_le_exp (norm_nonneg _)
  rcases le_total ‖z‖ 1 with hz|hz
  · exact (norm_exp_sub_one_le hz).trans (le_mul_of_one_le_right (by positivity) he)
  · apply (norm_sub_le _ _).trans
    rw [norm_one]
    nlinarith [norm_exp_le_exp_norm z, Real.exp_pos ‖z‖]

lemma perturb_estimate {u b : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) (hb' : b ≤ 1/4)
    (z : ℂ) (hz : ‖z‖ ≤ b * u) :
    ‖exp (z + ↑(-u)) - ↑(Real.exp (-u))‖ ≤ 8 * b * Real.exp (-u/2) := by
  rw [exp_add, ofReal_exp, ← sub_one_mul, norm_mul, norm_exp, ofReal_re]
  calc
    _ ≤ 2 * (b * u) * Real.exp (u/4) * Real.exp (-u) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply (exp_error z).trans
      gcongr
      nlinarith
    _ = 8 * b * (u/4) * Real.exp (u/4) * Real.exp (-u) := by ring
    _ ≤ 8 * b * Real.exp (u/4) * Real.exp (u/4) * Real.exp (-u) := by
      have he : u/4 ≤ Real.exp (u/4) := by linarith [Real.add_one_le_exp (u/4)]
      gcongr
    _ = _ := by
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      ring_nf

lemma perturb_bound {t : ℝ} (ht : 0 < t) (hb : deviation h t ≤ 1/4) (x : Fin n → ℤ) :
    ‖perturbed h t x - ↑(radial t x)‖ ≤ 8 * deviation h t * radial (t/2) x := by
  let u := Real.pi * t * ‖lattice x‖^2
  let z := -(Real.pi : ℂ) * t *
    (spectralQ h (coeff h t) (lattice x) - (‖lattice x‖ : ℂ)^2)
  have hz : ‖z‖ ≤ deviation h t * u := by
    dsimp [z, u]
    rw [norm_mul, norm_mul, norm_neg, norm_real, norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos ht]
    calc
      _ ≤ Real.pi * t * (deviation h t * ‖lattice x‖^2) := by
        exact mul_le_mul_of_nonneg_left (quad_error h t _) (by positivity)
      _ = _ := by ring
  unfold perturbed radial
  rw [show -Real.pi * (t/2) * ‖lattice x‖^2 = -u/2 by unfold u; ring,
    show -Real.pi * t * ‖lattice x‖^2 = -u by unfold u; ring,
    show -(Real.pi : ℂ) * t * spectralQ h (coeff h t) (lattice x) = z + ↑(-u) by
      unfold z u
      push_cast
      ring]
  exact perturb_estimate (by unfold u; positivity) (by unfold deviation; positivity) hb z hz

include hu in
lemma dual_error (hev : ∀ x : Fin n → ℤ, Even (x ⬝ᵥ A *ᵥ x)) {t : ℝ} (ht : 0 < t)
    (hb : deviation h t ≤ 1/4) :
    ‖dual h t - left n t‖ ≤ 8 * deviation h t * (Real.sqrt t * theta (t/2))^n := by
  let D := fun x : Fin n → ℤ => perturbed h t x - ↑(radial t x)
  have hs := (radial_sum (half_pos ht) n).mul_left (8 * deviation h t)
  have hd : Summable D := .of_norm_bounded hs.summable (perturb_bound h ht hb)
  have hl := Complex.hasSum_ofReal.mpr (radial_sum ht n)
  have hp : HasSum (perturbed h t) ((∑' x, D x) + ↑(theta t ^ n)) := by
    apply (hd.hasSum.add hl).congr_fun
    intro x
    simp [D]
  rw [dual_eq h hu hev ht, hp.tsum_eq, left_eq ht, mul_pow, ofReal_mul, ofReal_pow, ofReal_pow,
    mul_add, add_sub_cancel_right, norm_mul, norm_pow, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hle : ‖∑' x, D x‖ ≤ 8 * deviation h t * theta (t/2)^n :=
    (norm_tsum_le_tsum_norm hd.norm).trans ((hd.norm.tsum_le_tsum (perturb_bound h ht hb) hs.summable).trans_eq hs.tsum_eq)
  exact (mul_le_mul_of_nonneg_left hle (pow_nonneg (Real.sqrt_nonneg t) n)).trans_eq
    (by rw [mul_pow]; ring)

lemma wider_limit : Tendsto (fun t => Real.sqrt t * theta (t/2)) (𝓝[>] 0) (𝓝 (Real.sqrt 2)) := by
  have ht : Tendsto (fun t : ℝ => t/2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using ((nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0) |> tendsto_id.mono_left |> fun h => h.div_const (2 : ℝ))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact half_pos (show 0 < x from hx)
  have he := (theta_zero.comp ht).const_mul (Real.sqrt 2)
  rw [mul_one] at he
  apply he.congr'
  filter_upwards with t
  simp only [Function.comp_apply, ← mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem dual_limit : Expected.dual_limit := by
  intro n A h hu hev
  have ht := ((deviation_zero h hu).const_mul 8).mul (wider_limit.pow n)
  rw [mul_zero, zero_mul] at ht
  have hd : Tendsto (fun t => dual h t - left n t) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [self_mem_nhdsWithin, (deviation_zero h hu).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))] with t ht hb
    exact dual_error h hu hev ht (le_of_lt hb)
  simpa using hd.add (left_limit n)

end IndexGeometry.TOP08.Gauss
