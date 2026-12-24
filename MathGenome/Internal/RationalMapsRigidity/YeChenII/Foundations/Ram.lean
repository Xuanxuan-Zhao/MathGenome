import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Ram
import Mathlib.Analysis.Analytic.Polynomial
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII

open Polynomial Set Filter
open DiskSpec (S sphereFinite sphereInfty)
open scoped BigOperators Topology

def binaryPartialX : RamSpec.binaryPartialX_type := RamSpec.binaryPartialX
def binaryPartialY : RamSpec.binaryPartialY_type := RamSpec.binaryPartialY
def binaryJacobian : RamSpec.binaryJacobian_type := RamSpec.binaryJacobian
def binaryRootMultiplicity : RamSpec.binaryRootMultiplicity_type := RamSpec.binaryRootMultiplicity

open private coeff_dehomogenize natDegree_dehomogenize_le reverseFormPolynomial
  eval_reverseFormPolynomial from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Homogeneous

private theorem coeff_dehomogenize_at {d : ℕ} (A : BinaryForm d) {i : ℕ} (hi : i ≤ d) :
    (dehomogenize A).coeff i = A ⟨i, by omega⟩ :=
  coeff_dehomogenize A ⟨i, by omega⟩

private theorem eulerPolynomial_degree {d : ℕ} (P : Polynomial ℂ) (hP : P.natDegree ≤ d) :
    (C (d : ℂ) * P - X * P.derivative).natDegree ≤ d - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  simp only [coeff_sub, coeff_C_mul]
  cases i with
  | zero =>
    rw [coeff_X_mul_zero, sub_zero]
    have : d = 0 := by omega
    simp [this]
  | succ i =>
    rw [coeff_X_mul, coeff_derivative]
    by_cases h : i + 1 = d
    · rw [← h]
      push_cast
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < i + 1 by omega)]
      ring

private theorem dehom_partialX {d : ℕ} (A : BinaryForm d) :
    dehomogenize (binaryPartialX A) = (dehomogenize A).derivative := by
  ext i
  by_cases hi : i ≤ d - 1
  · rw [coeff_dehomogenize_at _ hi, coeff_derivative]
    change ((i : ℂ) + 1) * (dehomogenize A).coeff (i + 1) = _
    ring
  · have h₁ := natDegree_dehomogenize_le (binaryPartialX A)
    have h₂ := (natDegree_derivative_le (dehomogenize A)).trans
      (Nat.sub_le_sub_right (natDegree_dehomogenize_le A) 1)
    rw [coeff_eq_zero_of_natDegree_lt (show _ < i by omega : (dehomogenize (binaryPartialX A)).natDegree < i),
      coeff_eq_zero_of_natDegree_lt (show _ < i by omega : (dehomogenize A).derivative.natDegree < i)]

private theorem dehom_partialY {d : ℕ} (A : BinaryForm d) :
    dehomogenize (binaryPartialY A) = C (d : ℂ) * dehomogenize A - X * (dehomogenize A).derivative := by
  ext i
  by_cases hi : i ≤ d - 1
  · rw [coeff_dehomogenize_at _ hi, coeff_sub, coeff_C_mul]
    cases i with
    | zero =>
      simp [binaryPartialY, RamSpec.binaryPartialY, dehomogenize]
    | succ i =>
      rw [coeff_X_mul, coeff_derivative]
      change ((d : ℂ) - ((i + 1 : ℕ) : ℂ)) * (dehomogenize A).coeff (i + 1) = _
      push_cast
      ring
  · exact (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
      (natDegree_dehomogenize_le (binaryPartialY A)) (Nat.lt_of_not_ge hi))).trans
      (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
        (eulerPolynomial_degree _ (natDegree_dehomogenize_le A)) (Nat.lt_of_not_ge hi))).symm

private theorem jacobianPoly_degree {d : ℕ} (hd : 2 ≤ d) {P Q : Polynomial ℂ}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) :
    (C (d : ℂ) * (P.derivative * Q - P * Q.derivative)).natDegree ≤ 2 * d - 2 := by
  have hid : C (d : ℂ) * (P.derivative * Q - P * Q.derivative) =
      P.derivative * (C (d : ℂ) * Q - X * Q.derivative) -
        (C (d : ℂ) * P - X * P.derivative) * Q.derivative := by ring
  rw [hid]
  have hp := (natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP 1)
  have hq := (natDegree_derivative_le Q).trans (Nat.sub_le_sub_right hQ 1)
  have hyP := eulerPolynomial_degree P hP
  have hyQ := eulerPolynomial_degree Q hQ
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · apply (natDegree_mul_le (p := _) (q := _)).trans
    omega
  · apply (natDegree_mul_le (p := _) (q := _)).trans
    omega

theorem binaryJacobian_euler : RamSpec.binaryJacobian_euler_type := by
  intro d hd M
  exact dehomogenize_homogenize _ _ (jacobianPoly_degree hd
    (natDegree_dehomogenize_le _) (natDegree_dehomogenize_le _))

private theorem dehom_jacobian_det {d : ℕ} (hd : 2 ≤ d) (M : HomogeneousPair d) :
    dehomogenize (binaryJacobian M) =
      dehomogenize (binaryPartialX M.1) * dehomogenize (binaryPartialY M.2) -
      dehomogenize (binaryPartialY M.1) * dehomogenize (binaryPartialX M.2) := by
  have he : dehomogenize (binaryJacobian M) = C (d : ℂ) *
      ((dehomogenize M.1).derivative * dehomogenize M.2 -
        dehomogenize M.1 * (dehomogenize M.2).derivative) := binaryJacobian_euler hd M
  rw [he, dehom_partialX, dehom_partialX, dehom_partialY, dehom_partialY]
  ring

private theorem eval_reflect_dehom {d : ℕ} (A : BinaryForm d) (w : ℂ) :
    ((dehomogenize A).reflect d).eval w = evalBinaryForm A 1 w := by
  change _ = RatdefsSpec.evalBinaryForm A 1 w
  rw [← eval_reverseFormPolynomial]
  congr 1
  ext i
  by_cases hi : i ≤ d
  · rw [coeff_reflect, revAt_le hi, coeff_dehomogenize_at _ (Nat.sub_le _ _)]
    simp only [reverseFormPolynomial, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single ⟨d - i, by omega⟩]
    · simp [Nat.sub_sub_self hi]
    · intro j _ hj
      refine ite_eq_right fun h => hj (Fin.ext ?_)
      change (j : ℕ) = d - i
      have := j.isLt
      omega
    · simp
  · have ht : d < i := by omega
    rw [coeff_reflect, revAt_eq_self_of_lt ht,
      coeff_eq_zero_of_natDegree_lt ((natDegree_dehomogenize_le A).trans_lt ht)]
    simp only [reverseFormPolynomial, finsetSum_coeff, coeff_monomial]
    symm
    exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

private theorem reflect_jacobian_det {d : ℕ} (hd : 2 ≤ d) (M : HomogeneousPair d) :
    (dehomogenize (binaryJacobian M)).reflect (2 * d - 2) =
      (dehomogenize (binaryPartialX M.1)).reflect (d - 1) *
        (dehomogenize (binaryPartialY M.2)).reflect (d - 1) -
      (dehomogenize (binaryPartialY M.1)).reflect (d - 1) *
        (dehomogenize (binaryPartialX M.2)).reflect (d - 1) := by
  rw [dehom_jacobian_det hd, show 2 * d - 2 = (d - 1) + (d - 1) by omega]
  have hsub (P Q : Polynomial ℂ) (k : ℕ) :
      (P - Q).reflect k = P.reflect k - Q.reflect k := by
    ext j
    simp only [coeff_reflect, coeff_sub]
  rw [hsub, reflect_mul _ _ (natDegree_dehomogenize_le _) (natDegree_dehomogenize_le _),
    reflect_mul _ _ (natDegree_dehomogenize_le _) (natDegree_dehomogenize_le _)]

theorem binaryJacobian_determinant : RamSpec.binaryJacobian_determinant_type := by
  intro d hd M x y
  change evalBinaryForm (binaryJacobian M) x y = _
  have hy (z : ℂ) := congrArg (Polynomial.eval z) (dehom_jacobian_det hd M)
  have hx (z : ℂ) := congrArg (Polynomial.eval z) (reflect_jacobian_det hd M)
  simp only [eval_sub, eval_mul, eval_dehomogenize] at hy
  simp only [eval_sub, eval_mul, eval_reflect_dehom] at hx
  change _ = evalBinaryForm (binaryPartialX M.1) x y * evalBinaryForm (binaryPartialY M.2) x y -
    evalBinaryForm (binaryPartialY M.1) x y * evalBinaryForm (binaryPartialX M.2) x y
  have hpow (a : ℂ) : a ^ (2 * d - 2) = a ^ (d - 1) * a ^ (d - 1) := by
    rw [← pow_add]
    congr 1
    omega
  by_cases h : y = 0
  · subst y
    have hs {k : ℕ} (A : BinaryForm k) : evalBinaryForm A x 0 =
        x ^ k * evalBinaryForm A 1 0 := by
      change RatdefsSpec.evalBinaryForm A x 0 = x ^ k * RatdefsSpec.evalBinaryForm A 1 0
      simpa using evalBinaryForm_scale A x 1 0
    simp only [hs, hpow, hx]
    ring
  · have hs {k : ℕ} (A : BinaryForm k) : evalBinaryForm A x y =
        y ^ k * evalBinaryForm A (x / y) 1 := by
      change RatdefsSpec.evalBinaryForm A x y = y ^ k * RatdefsSpec.evalBinaryForm A (x / y) 1
      simpa [mul_div_cancel₀ _ h] using evalBinaryForm_scale A y (x / y) 1
    have hy' (z : ℂ) : evalBinaryForm (binaryJacobian M) z 1 =
        evalBinaryForm (binaryPartialX M.1) z 1 * evalBinaryForm (binaryPartialY M.2) z 1 -
          evalBinaryForm (binaryPartialY M.1) z 1 * evalBinaryForm (binaryPartialX M.2) z 1 := hy z
    simp only [hs, hpow, hy']
    ring

private theorem reflect_partialY {d : ℕ} (hd : 1 ≤ d) (A : BinaryForm d) :
    (dehomogenize (binaryPartialY A)).reflect (d - 1) =
      ((dehomogenize A).reflect d).derivative := by
  ext i
  rw [coeff_reflect, coeff_derivative, coeff_reflect]
  by_cases hi : i ≤ d - 1
  · have h : i + 1 ≤ d := by omega
    rw [revAt_le hi, revAt_le h, coeff_dehomogenize_at _ (Nat.sub_le _ _)]
    change ((d : ℂ) - ((d - 1 - i : ℕ) : ℂ)) * _ = _ * _
    change ((d : ℂ) - ((d - 1 - i : ℕ) : ℂ)) * (dehomogenize A).coeff (d - 1 - i) = _
    rw [show d - 1 - i = d - (i + 1) by omega, Nat.cast_sub h]
    push_cast
    ring
  · rw [revAt_eq_self_of_lt (by omega : d - 1 < i), revAt_eq_self_of_lt (by omega : d < i + 1),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_dehomogenize_le _) (by omega)),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_dehomogenize_le _) (by omega)), zero_mul]

private theorem reflect_partialX {d : ℕ} (hd : 1 ≤ d) (A : BinaryForm d) :
    (dehomogenize (binaryPartialX A)).reflect (d - 1) =
      C (d : ℂ) * (dehomogenize A).reflect d - X * ((dehomogenize A).reflect d).derivative := by
  have hP : ((dehomogenize A).reflect d).natDegree ≤ d :=
    natDegree_reflect_le.trans (max_le le_rfl (natDegree_dehomogenize_le A))
  ext i
  by_cases hi : i ≤ d - 1
  · rw [coeff_reflect, revAt_le hi, dehom_partialX, coeff_derivative, coeff_sub, coeff_C_mul,
      coeff_reflect, revAt_le (by omega : i ≤ d)]
    have hk : d - 1 - i + 1 = d - i := by omega
    rw [hk]
    have hc : ((d - 1 - i : ℕ) : ℂ) + 1 = (d : ℂ) - (i : ℂ) := by
      rw [← Nat.cast_succ, show (d - 1 - i).succ = d - i from hk, Nat.cast_sub (by omega)]
    rw [hc]
    cases i with
    | zero => simp [mul_comm]
    | succ i =>
      rw [coeff_X_mul, coeff_derivative, coeff_reflect, revAt_le (by omega : i + 1 ≤ d)]
      push_cast
      ring
  · rw [coeff_reflect, revAt_eq_self_of_lt (by omega : d - 1 < i),
      coeff_eq_zero_of_natDegree_lt ((natDegree_dehomogenize_le _).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt ((eulerPolynomial_degree _ hP).trans_lt (by omega))]

private theorem reflect_jacobian_euler {d : ℕ} (hd : 2 ≤ d) (M : HomogeneousPair d) :
    (dehomogenize (binaryJacobian M)).reflect (2 * d - 2) =
      let P := (dehomogenize M.1).reflect d
      let Q := (dehomogenize M.2).reflect d
      C (-(d : ℂ)) * (P.derivative * Q - P * Q.derivative) := by
  rw [reflect_jacobian_det hd, reflect_partialX (by omega), reflect_partialX (by omega),
    reflect_partialY (by omega), reflect_partialY (by omega)]
  dsimp
  rw [map_neg]
  ring

private theorem rat_componentwiseNonconstant {d : ℕ} (f : Rat d) :
    GermSpec.ComponentwiseNonconstant univ f.val := by
  intro x _ h
  apply rat_nonconstant f
  refine ⟨f.val x, funext fun y => h ?_⟩
  rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  trivial

private theorem polyAnalytic (P : Polynomial ℂ) (z : ℂ) :
    AnalyticAt ℂ (fun w => P.eval w) z :=
  (AnalyticOnNhd.eval_polynomial P) z (mem_univ z)

private theorem analyticOrder_eval (P : Polynomial ℂ) (hP : P ≠ 0) (a : ℂ) :
    analyticOrderAt (fun z => P.eval z) a = (P.rootMultiplicity a : ℕ∞) := by
  obtain ⟨Q, hQ⟩ := pow_rootMultiplicity_dvd P a
  have hQa : Q.eval a ≠ 0 := by
    intro h
    have hdiv : X - C a ∣ Q := dvd_iff_isRoot.mpr h
    apply pow_rootMultiplicity_not_dvd hP a
    calc
      _ ∣ (X - C a) ^ P.rootMultiplicity a * Q := by
        rw [pow_succ]
        exact mul_dvd_mul_left _ hdiv
      _ = P := hQ.symm
  apply (polyAnalytic P a).analyticOrderAt_eq_natCast.mpr
  refine ⟨fun z => Q.eval z, polyAnalytic Q a, hQa, Eventually.of_forall fun z => ?_⟩
  calc
    P.eval z = ((X - C a) ^ P.rootMultiplicity a * Q).eval z := congrArg (Polynomial.eval z) hQ
    _ = _ := by simp [smul_eq_mul]

open D12Complex (SphereCoordinate sphereCoordinate)

private theorem chart_order_from_polynomials {d : ℕ} (f : Rat d) (p : S)
    (c : SphereCoordinate) (P Q : Polynomial ℂ) (k : ℂ) (hk : k ≠ 0)
    (hp : p ∈ (sphereCoordinate c).source)
    (hfun : ∀ z, f.val ((sphereCoordinate c).symm z) =
      RatdefsSpec.projectivePoint (P.eval z) (Q.eval z))
    (hnz : ∀ z, P.eval z ≠ 0 ∨ Q.eval z ≠ 0) :
    let W := C k * (P.derivative * Q - P * Q.derivative)
    W ≠ 0 ∧ W.rootMultiplicity (sphereCoordinate c p) = localDegree f.val p - 1 := by
  let a := sphereCoordinate c p
  let t := DegreeDefsSpec.degreeCoordinate (f.val p)
  let g := GermSpec.coordinateMap (M := .sphere) (N := .sphere) c t f.val
  let W := C k * (P.derivative * Q - P * Q.derivative)
  have hval : f.val p = RatdefsSpec.projectivePoint (P.eval a) (Q.eval a) := by
    have h := hfun a
    rw [(sphereCoordinate c).left_inv hp] at h
    exact h
  have horder : analyticOrderAt (deriv g) a = ((localDegree f.val p - 1 : ℕ) : ℕ∞) :=
    (Germs.derivative_order (M := .sphere) (N := .sphere) c t (rat_holomorphic f)
      (rat_componentwiseNonconstant f) (mem_univ p) hp (Germs.chart_valid .sphere (f.val p))).1
  have hquot : ∀ (U V : Polynomial ℂ) (s : ℂ), V.eval a ≠ 0 → s ≠ 0 →
      g =ᶠ[𝓝 a] (fun z => U.eval z / V.eval z) →
      W = C s * (U.derivative * V - U * V.derivative) →
      analyticOrderAt (fun z => W.eval z) a = ((localDegree f.val p - 1 : ℕ) : ℕ∞) := by
    intro U V s hV hs hg hw
    have hv : ∀ᶠ z in 𝓝 a, V.eval z ≠ 0 :=
      (V.continuous.continuousAt.eventually_ne hV)
    let b : ℂ → ℂ := fun z => s * V.eval z ^ 2
    have hb : AnalyticAt ℂ b a := analyticAt_const.mul ((polyAnalytic V a).pow 2)
    have ha : AnalyticAt ℂ (deriv g) a :=
      (((polyAnalytic U a).div (polyAnalytic V a) hV).congr hg.symm).deriv
    have he : (fun z => W.eval z) =ᶠ[𝓝 a] b * deriv g := by
      filter_upwards [hv, hg.deriv] with z hz heq
      have hd : deriv (fun w => U.eval w / V.eval w) z = _ :=
        ((U.hasDerivAt z).div (V.hasDerivAt z) hz).deriv
      change W.eval z = b z * deriv g z
      rw [heq, hd, hw]
      simp only [eval_mul, eval_sub, eval_C, b]
      field_simp
    rw [analyticOrderAt_congr he, analyticOrderAt_mul hb ha,
      hb.analyticOrderAt_eq_zero.mpr (mul_ne_zero hs (pow_ne_zero 2 hV)), zero_add, horder]
  have hw : analyticOrderAt (fun z => W.eval z) a = ((localDegree f.val p - 1 : ℕ) : ℕ∞) := by
    by_cases hz : Q.eval a = 0
    · have hP := (hnz a).resolve_right (not_not_intro hz)
      have ht : t = .reciprocal := by
        simp [t, DegreeDefsSpec.degreeCoordinate, hval, RatdefsSpec.projectivePoint, hz]
      have hg : g =ᶠ[𝓝 a] (fun z => Q.eval z / P.eval z) := by
        filter_upwards [P.continuous.continuousAt.eventually_ne hP] with z hpz
        change sphereCoordinate t (f.val ((sphereCoordinate c).symm z)) = _
        rw [ht, hfun]
        by_cases hqz : Q.eval z = 0
        · simp [RatdefsSpec.projectivePoint, hqz, sphereCoordinate, D12Complex.infinityChart,
            D12Complex.infinityCoordinate, D12Complex.sphereInfty]
        · simp [RatdefsSpec.projectivePoint, hqz, sphereCoordinate, D12Complex.infinityChart,
            D12Complex.infinityCoordinate, D12Complex.sphereFinite, inv_div]
      apply hquot Q P (-k) hP (neg_ne_zero.mpr hk) hg
      dsimp [W]
      rw [map_neg]
      ring
    · have ht : t = .finite := by
        simp [t, DegreeDefsSpec.degreeCoordinate, hval, RatdefsSpec.projectivePoint, hz,
          D12Complex.sphereFinite, DiskSpec.sphereFinite,
          DiskSpec.sphereInfty, D12Complex.sphereInfty]
      have hg : g =ᶠ[𝓝 a] (fun z => P.eval z / Q.eval z) := by
        filter_upwards [Q.continuous.continuousAt.eventually_ne hz] with z hqz
        change sphereCoordinate t (f.val ((sphereCoordinate c).symm z)) = _
        rw [ht, hfun]
        simp only [RatdefsSpec.projectivePoint, ite_eq_right hqz]
        rfl
      exact hquot P Q k hz hk hg rfl
  have hn : W ≠ 0 := by
    intro h
    have htop : analyticOrderAt (fun z => W.eval z) a = ⊤ :=
      analyticOrderAt_eq_top.mpr (Eventually.of_forall fun z => by rw [h, eval_zero])
    rw [htop] at hw
    exact ENat.top_ne_natCast _ hw
  refine ⟨hn, ?_⟩
  rw [analyticOrder_eval W hn] at hw
  exact_mod_cast hw

private theorem jacobian_local {d : ℕ} (hd : 2 ≤ d) (M : AdmissiblePair d) (p : S) :
    dehomogenize (binaryJacobian M.val) ≠ 0 ∧
      binaryRootMultiplicity (binaryJacobian M.val) p =
        localDegree (RatdefsSpec.evalHomogeneousPair M) p - 1 := by
  let f := representedRat (show 1 ≤ d by omega) M
  let P := dehomogenize M.val.1
  let Q := dehomogenize M.val.2
  have hn : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have he : dehomogenize (binaryJacobian M.val) = C (d : ℂ) * (P.derivative * Q - P * Q.derivative) :=
    binaryJacobian_euler hd M.val
  induction p using OnePoint.rec with
  | coe a =>
    have hfun (z : ℂ) : f.val ((sphereCoordinate .finite).symm z) =
        RatdefsSpec.projectivePoint (P.eval z) (Q.eval z) := by
      change RatdefsSpec.projectivePoint (RatdefsSpec.evalBinaryForm M.val.1 z 1)
        (RatdefsSpec.evalBinaryForm M.val.2 z 1) = _
      rw [show P.eval z = RatdefsSpec.evalBinaryForm M.val.1 z 1 from eval_dehomogenize _ _,
        show Q.eval z = RatdefsSpec.evalBinaryForm M.val.2 z 1 from eval_dehomogenize _ _]
    have hnz (z : ℂ) : P.eval z ≠ 0 ∨ Q.eval z ≠ 0 := by
      simp only [P, Q, eval_dehomogenize]
      exact M.property z 1 (by simp)
    have hsrc : (a : S) ∈ (sphereCoordinate .finite).source := OnePoint.coe_ne_infty a
    have h := chart_order_from_polynomials f (a : S) .finite P Q d hn hsrc hfun hnz
    change _ ≠ 0 ∧ (dehomogenize (binaryJacobian M.val)).rootMultiplicity a = _
    rw [he]
    exact h
  | infty =>
    have hz (z : ℂ) : RatdefsSpec.projectivePoint 1 z = (sphereCoordinate .reciprocal).symm z := by
      change RatdefsSpec.projectivePoint 1 z = D12Complex.infinityParametrization z
      simp [RatdefsSpec.projectivePoint, D12Complex.infinityParametrization, one_div,
        DiskSpec.sphereFinite, DiskSpec.sphereInfty]
    have hfun (z : ℂ) : f.val ((sphereCoordinate .reciprocal).symm z) =
        RatdefsSpec.projectivePoint ((P.reflect d).eval z) ((Q.reflect d).eval z) := by
      rw [← hz]
      have hp := evalHomogeneousPair_projectivePoint M 1 z (by simp)
      have hpe : f.val (RatdefsSpec.projectivePoint 1 z) =
          RatdefsSpec.projectivePoint (evalBinaryForm M.val.1 1 z) (evalBinaryForm M.val.2 1 z) := hp
      simpa only [P, Q, eval_reflect_dehom] using hpe
    have hnz (z : ℂ) : (P.reflect d).eval z ≠ 0 ∨ (Q.reflect d).eval z ≠ 0 := by
      simp only [P, Q, eval_reflect_dehom]
      exact M.property 1 z (by simp)
    have hsrc : sphereInfty ∈ (sphereCoordinate .reciprocal).source := (OnePoint.coe_ne_infty (0 : ℂ)).symm
    have h := chart_order_from_polynomials f sphereInfty .reciprocal (P.reflect d) (Q.reflect d)
      (-d : ℂ) (neg_ne_zero.mpr hn) hsrc hfun hnz
    have hr := reflect_jacobian_euler hd M.val
    change (dehomogenize (binaryJacobian M.val)).reflect (2 * d - 2) = _ at hr
    change _ ≠ 0 ∧ ((dehomogenize (binaryJacobian M.val)).reflect (2 * d - 2)).rootMultiplicity 0 = _
    refine ⟨?_, ?_⟩
    · intro hzero
      apply h.1
      rw [← hr, hzero, reflect_zero]
    · rw [hr]
      exact h.2

theorem binaryJacobian_ne_zero : RamSpec.binaryJacobian_ne_zero_type := by
  intro d hd M h
  have hh : binaryJacobian M.val = 0 := h
  apply (jacobian_local hd M sphereInfty).1
  rw [hh]
  simp [dehomogenize, HomogeneousSpec.dehomogenize]

theorem binaryJacobian_divisor : RamSpec.binaryJacobian_divisor_type := by
  intro d hd M p
  exact (jacobian_local hd M p).2

private theorem rootMultiplicity_reflect_zero {P : Polynomial ℂ} {N : ℕ}
    (hP : P ≠ 0) (hN : P.natDegree ≤ N) :
    (P.reflect N).rootMultiplicity 0 = N - P.natDegree := by
  rw [rootMultiplicity_eq_natTrailingDegree']
  apply le_antisymm
  · apply natTrailingDegree_le_of_ne_zero
    rw [coeff_reflect, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hN]
    exact leadingCoeff_ne_zero.mpr hP
  · apply le_natTrailingDegree (reflect_eq_zero_iff.not.mpr hP)
    intro i hi
    rw [coeff_reflect, revAt_le (by omega : i ≤ N)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem rat_total_ramification : RamSpec.rat_total_ramification_type := by
  classical
  intro d hd f
  obtain ⟨_, M, hf⟩ := f.property
  let J := binaryJacobian M.val
  let W := dehomogenize J
  let m (p : S) := localDegree f.val p - 1
  let incl : ℂ ↪ S := ⟨sphereFinite, OnePoint.coe_injective⟩
  let B := W.roots.toFinset.map incl
  have hn := (jacobian_local hd M sphereInfty).1
  have hfin (a : ℂ) : m (sphereFinite a) = W.rootMultiplicity a := by
    change localDegree f.val (sphereFinite a) - 1 = binaryRootMultiplicity J (sphereFinite a)
    rw [hf]
    exact (binaryJacobian_divisor hd M (sphereFinite a)).symm
  have hinf : m sphereInfty = 2 * d - 2 - W.natDegree := by
    have h := (binaryJacobian_divisor hd M sphereInfty).symm
    change localDegree (RatdefsSpec.evalHomogeneousPair M) sphereInfty - 1 =
      (W.reflect (2 * d - 2)).rootMultiplicity 0 at h
    change localDegree f.val sphereInfty - 1 = _
    rw [hf, h]
    exact rootMultiplicity_reflect_zero (show W ≠ 0 from hn) (natDegree_dehomogenize_le J)
  have hBi : sphereInfty ∉ B := by
    intro h
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
    exact OnePoint.coe_ne_infty a ha
  have hB (a : ℂ) : sphereFinite a ∈ B ↔ 0 < m (sphereFinite a) := by
    rw [hfin, rootMultiplicity_pos hn]
    change incl a ∈ W.roots.toFinset.map incl ↔ _
    rw [Finset.mem_map', Multiset.mem_toFinset, mem_roots hn]
  have hsum : ∑ p ∈ B, m p = W.natDegree := by
    change ∑ p ∈ W.roots.toFinset.map incl, m p = _
    rw [Finset.sum_map]
    simp_rw [show ∀ z, m (incl z) = W.rootMultiplicity z from hfin, ← count_roots,
      Multiset.toFinset_sum_count_eq, IsAlgClosed.card_roots_eq_natDegree]
  have hcrit (p : S) : p ∈ DegreeDefsSpec.criticalSet univ f.val ↔ 0 < m p := by
    change (_ ∧ 1 < localDegree f.val p) ↔ 0 < localDegree f.val p - 1
    simp
  let D := if 0 < m sphereInfty then insert sphereInfty B else B
  refine ⟨D, ?_, ?_⟩
  · intro p
    rw [hcrit]
    induction p using OnePoint.rec with
    | coe a =>
      change (sphereFinite a ∈ D) ↔ 0 < m (sphereFinite a)
      by_cases h : 0 < m sphereInfty
      · have hne : sphereFinite a ≠ sphereInfty := OnePoint.coe_ne_infty a
        simpa [D, h, hne] using hB a
      · simpa [D, h] using hB a
    | infty =>
      change (sphereInfty ∈ D) ↔ 0 < m sphereInfty
      by_cases h : 0 < m sphereInfty <;> simp [D, h, hBi]
  · change ∑ p ∈ D, m p = _
    have hdeg : W.natDegree ≤ 2 * d - 2 := natDegree_dehomogenize_le J
    by_cases h : 0 < m sphereInfty
    · rw [show D = insert sphereInfty B by simp [D, h], Finset.sum_insert hBi, hsum, hinf]
      omega
    · rw [show D = B by simp [D, h], hsum]
      omega

theorem rat_exists_two_critical : RamSpec.rat_exists_two_critical_type := by
  classical
  intro d hd f
  obtain ⟨C, hC, hs⟩ := rat_total_ramification hd f
  by_contra hn
  have hne : C.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hs
    omega
  obtain ⟨p, hp⟩ := hne
  have hsingle : C = {p} := by
    ext q
    rw [Finset.mem_singleton]
    refine ⟨fun hq => ?_, fun h => h ▸ hp⟩
    by_contra h
    exact hn ⟨q, p, h, (hC q).mp hq, (hC p).mp hp⟩
  rw [hsingle, Finset.sum_singleton] at hs
  have hle := rat_localDegree_le f p
  change DegreeDefsSpec.localDegree f.val p ≤ d at hle
  omega

theorem rat_iterate_localDegree : RamSpec.rat_iterate_localDegree_type := by
  classical
  intro d f n p
  change localDegree (f.val^[n]) p = ∏ j ∈ Finset.range n, localDegree f.val (f.val^[j] p)
  induction n with
  | zero =>
    obtain ⟨r, hr⟩ := rat_iterate f 0
    change r.val = id at hr
    obtain ⟨B, hB, hs⟩ := rat_fiber_total r p
    have hB' : B = {p} := by
      ext q
      rw [Finset.mem_singleton, hB, hr, id_eq]
    rw [hB', Finset.sum_singleton, hr] at hs
    change localDegree id p = 1 at hs
    simpa using hs
  | succ n ih =>
    obtain ⟨r, hr⟩ := rat_iterate f n
    change r.val = f.val^[n] at hr
    have hcomp : localDegree (f.val ∘ r.val) p = localDegree r.val p * localDegree f.val (r.val p) :=
      Germs.degree_comp (M := .sphere) (N := .sphere) (P := .sphere)
        (rat_holomorphic r) (rat_holomorphic f) (mapsTo_univ _ _)
        (rat_componentwiseNonconstant r) (rat_componentwiseNonconstant f) (mem_univ p)
    rw [hr] at hcomp
    rw [Function.iterate_succ', hcomp, Finset.prod_range_succ, ih]

end YeChenII
