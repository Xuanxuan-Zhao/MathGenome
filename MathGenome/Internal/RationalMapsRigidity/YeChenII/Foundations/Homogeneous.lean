import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ratdefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Homogeneous
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

open scoped BigOperators Topology
open Filter Polynomial

noncomputable section

namespace YeChenII

open HomogeneousSpec (dehomogenize_type homogenize_type substituteBinaryForm_type)

def dehomogenize : dehomogenize_type := HomogeneousSpec.dehomogenize

def homogenize : homogenize_type := HomogeneousSpec.homogenize

def substituteBinaryForm : substituteBinaryForm_type := HomogeneousSpec.substituteBinaryForm

private theorem eval_scale {d : ℕ} (A : BinaryForm d) (c X Y : ℂ) :
    RatdefsSpec.evalBinaryForm A (c * X) (c * Y) =
      c ^ d * RatdefsSpec.evalBinaryForm A X Y :=
  evalBinaryForm_scale A c X Y

private theorem coeff_dehomogenize {d : ℕ} (A : BinaryForm d) (i : Fin (d + 1)) :
    (dehomogenize A).coeff i = A i := by
  classical
  simp only [dehomogenize, HomogeneousSpec.dehomogenize, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [ite_eq_right (fun h => hji (Fin.ext h))]
  · simp

private theorem natDegree_dehomogenize_le {d : ℕ} (A : BinaryForm d) :
    (dehomogenize A).natDegree ≤ d := by
  classical
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  simp only [dehomogenize, HomogeneousSpec.dehomogenize, finsetSum_coeff, coeff_monomial]
  apply Finset.sum_eq_zero
  intro i _
  exact ite_eq_right (by omega)

theorem dehomogenize_homogenize (d : ℕ) (P : Polynomial ℂ) (hP : P.natDegree ≤ d) :
    dehomogenize (homogenize d P) = P := by
  ext i
  by_cases hi : i ≤ d
  · exact coeff_dehomogenize (homogenize d P) ⟨i, Nat.lt_succ_of_le hi⟩
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_dehomogenize_le _).trans_lt (lt_of_not_ge hi)),
        coeff_eq_zero_of_natDegree_lt (hP.trans_lt (lt_of_not_ge hi))]

theorem eval_dehomogenize {d : ℕ} (A : BinaryForm d) (z : ℂ) :
    (dehomogenize A).eval z = RatdefsSpec.evalBinaryForm A z 1 := by
  simp [dehomogenize, HomogeneousSpec.dehomogenize, RatdefsSpec.evalBinaryForm, eval_finsetSum, eval_monomial]

private theorem evalBinaryForm_one_zero {d : ℕ} (A : BinaryForm d) :
    RatdefsSpec.evalBinaryForm A 1 0 = (dehomogenize A).coeff d := by
  change _ = (dehomogenize A).coeff (Fin.last d)
  rw [coeff_dehomogenize]
  classical
  simp only [RatdefsSpec.evalBinaryForm,
    one_pow, one_mul]
  rw [Finset.sum_eq_single (Fin.last d)]
  · simp
  · intro i _ hi
    have : (i : ℕ) ≠ d := fun h => hi (Fin.ext h)
    rw [zero_pow (by omega : d - (i : ℕ) ≠ 0), mul_zero]
  · simp

theorem admissible_iff_dehomogenize {d : ℕ} (hd : 1 ≤ d) (M : HomogeneousPair d) :
    IsAdmissible M ↔
      dehomogenize M.2 ≠ 0 ∧ IsCoprime (dehomogenize M.1) (dehomogenize M.2) ∧
        max (dehomogenize M.1).natDegree (dehomogenize M.2).natDegree = d := by
  let P := dehomogenize M.1
  let Q := dehomogenize M.2
  change IsAdmissible M ↔ Q ≠ 0 ∧ IsCoprime P Q ∧ max P.natDegree Q.natDegree = d
  have hp := natDegree_dehomogenize_le M.1
  have hq := natDegree_dehomogenize_le M.2
  have hcoprime : IsCoprime P Q ↔ ∀ a : ℂ, P.eval a ≠ 0 ∨ Q.eval a ≠ 0 := by
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using
      (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ P Q)
  have hinfty : P.coeff d ≠ 0 ∨ Q.coeff d ≠ 0 ↔ max P.natDegree Q.natDegree = d := by
    constructor
    · intro h
      refine le_antisymm (max_le hp hq) ?_
      exact h.elim (fun h => (le_natDegree_of_ne_zero h).trans (le_max_left ..))
        (fun h => (le_natDegree_of_ne_zero h).trans (le_max_right ..))
    · intro h
      rcases max_cases P.natDegree Q.natDegree with hmax | hmax
      · have hpd : P.natDegree = d := hmax.1.symm.trans h
        left
        rw [← hpd, coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr (by intro hz; rw [hz, natDegree_zero] at hpd; omega)
      · have hqd : Q.natDegree = d := hmax.1.symm.trans h
        right
        rw [← hqd, coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr (by intro hz; rw [hz, natDegree_zero] at hqd; omega)
  constructor
  · intro h
    have hf := hcoprime.mpr (fun z => by
      simpa only [P, Q, eval_dehomogenize] using h z 1 (by simp))
    have hm := hinfty.mp (by simpa only [P, Q, evalBinaryForm_one_zero] using h 1 0 (by simp))
    refine ⟨?_, hf, hm⟩
    intro hQ
    have hu : IsUnit P := hf.isUnit_of_dvd (by rw [hQ]; exact dvd_zero P)
    have hdeg : P.natDegree = 0 := natDegree_eq_of_degree_eq_some (isUnit_iff_degree_eq_zero.mp hu)
    simp [hQ, hdeg] at hm
    omega
  · rintro ⟨_, hC, hmax⟩ X Y hXY
    by_cases hY : Y = 0
    · subst Y
      have hx : X ≠ 0 := by
        intro hx
        exact hXY (by simp [hx])
      have h := hinfty.mpr hmax
      simp only [P, Q, ← evalBinaryForm_one_zero] at h
      simpa only [← eval_scale, mul_one, mul_zero] using
        h.imp (mul_ne_zero (pow_ne_zero d hx)) (mul_ne_zero (pow_ne_zero d hx))
    · have h := hcoprime.mp hC (X / Y)
      simp only [P, Q, eval_dehomogenize] at h
      simpa only [← eval_scale, mul_div_cancel₀ _ hY, mul_one] using
        h.imp (mul_ne_zero (pow_ne_zero d hY)) (mul_ne_zero (pow_ne_zero d hY))

private theorem eval_substitute_at_one {d e : ℕ} (A : BinaryForm d)
    (M : HomogeneousPair e) (X : ℂ) :
    RatdefsSpec.evalBinaryForm (substituteBinaryForm A M) X 1 =
      RatdefsSpec.evalBinaryForm A
        (RatdefsSpec.evalBinaryForm M.1 X 1) (RatdefsSpec.evalBinaryForm M.2 X 1) := by
  let F : Polynomial ℂ := ∑ i : Fin (d + 1),
    C (A i) * (dehomogenize M.1 ^ (i : ℕ) * dehomogenize M.2 ^ (d - (i : ℕ)))
  have hF : F.natDegree ≤ d * e := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_mul_le_of_le (natDegree_pow_le_of_le _ (natDegree_dehomogenize_le M.1))
      (natDegree_pow_le_of_le _ (natDegree_dehomogenize_le M.2))).trans
    rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)]
  change RatdefsSpec.evalBinaryForm (homogenize (d * e) F) X 1 = _
  rw [← eval_dehomogenize, dehomogenize_homogenize _ _ hF]
  simp only [F, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_dehomogenize,
    RatdefsSpec.evalBinaryForm]

theorem eval_substituteBinaryForm {d e : ℕ} (A : BinaryForm d) (M : HomogeneousPair e)
    (X Y : ℂ) :
    RatdefsSpec.evalBinaryForm (substituteBinaryForm A M) X Y =
      RatdefsSpec.evalBinaryForm A
        (RatdefsSpec.evalBinaryForm M.1 X Y) (RatdefsSpec.evalBinaryForm M.2 X Y) := by
  have hnonzero (y : ℂ) (hy : y ≠ 0) :
      RatdefsSpec.evalBinaryForm (substituteBinaryForm A M) X y =
        RatdefsSpec.evalBinaryForm A
          (RatdefsSpec.evalBinaryForm M.1 X y) (RatdefsSpec.evalBinaryForm M.2 X y) := by
    have hscale {n : ℕ} (B : BinaryForm n) :
        RatdefsSpec.evalBinaryForm B X y = y ^ n * RatdefsSpec.evalBinaryForm B (X / y) 1 := by
      simpa only [mul_div_cancel₀ _ hy, mul_one] using eval_scale B y (X / y) 1
    rw [hscale (substituteBinaryForm A M), hscale M.1, hscale M.2, eval_scale,
      ← pow_mul, Nat.mul_comm e d, eval_substitute_at_one]
  -- Polynomial continuity extends the substitution formula across the line Y = 0.
  have heq : (fun y => RatdefsSpec.evalBinaryForm (substituteBinaryForm A M) X y) =
      (fun y => RatdefsSpec.evalBinaryForm A
        (RatdefsSpec.evalBinaryForm M.1 X y) (RatdefsSpec.evalBinaryForm M.2 X y)) := by
    apply Continuous.ext_on (dense_compl_singleton (0 : ℂ))
    · unfold RatdefsSpec.evalBinaryForm
      fun_prop
    · unfold RatdefsSpec.evalBinaryForm
      fun_prop
    · intro y hy
      exact hnonzero y hy
  exact congrFun heq Y

theorem admissiblePair_comp {d e : ℕ} (M : AdmissiblePair d) (N : AdmissiblePair e) :
    ∃ K : AdmissiblePair (d * e),
      K.val = (substituteBinaryForm M.val.1 N.val, substituteBinaryForm M.val.2 N.val) ∧
      RatdefsSpec.evalHomogeneousPair K =
        RatdefsSpec.evalHomogeneousPair M ∘ RatdefsSpec.evalHomogeneousPair N := by
  have hn (X Y : ℂ) (h : (X, Y) ≠ 0) :
      (RatdefsSpec.evalBinaryForm N.val.1 X Y, RatdefsSpec.evalBinaryForm N.val.2 X Y) ≠ 0 := by
    intro hz
    exact (N.property X Y h).elim (fun ha => ha (congrArg Prod.fst hz))
      (fun hb => hb (congrArg Prod.snd hz))
  let K : AdmissiblePair (d * e) :=
    ⟨(substituteBinaryForm M.val.1 N.val, substituteBinaryForm M.val.2 N.val), by
      intro X Y h
      change RatdefsSpec.evalBinaryForm (substituteBinaryForm M.val.1 N.val) X Y ≠ 0 ∨
        RatdefsSpec.evalBinaryForm (substituteBinaryForm M.val.2 N.val) X Y ≠ 0
      simp only [eval_substituteBinaryForm]
      exact M.property _ _ (hn X Y h)⟩
  refine ⟨K, rfl, ?_⟩
  have hcomp (X Y : ℂ) (h : (X, Y) ≠ 0) :
      RatdefsSpec.evalHomogeneousPair K (RatdefsSpec.projectivePoint X Y) =
        (RatdefsSpec.evalHomogeneousPair M ∘ RatdefsSpec.evalHomogeneousPair N)
          (RatdefsSpec.projectivePoint X Y) := by
    change _ = RatdefsSpec.evalHomogeneousPair M
      (RatdefsSpec.evalHomogeneousPair N (RatdefsSpec.projectivePoint X Y))
    rw [evalHomogeneousPair_projectivePoint K X Y h,
      evalHomogeneousPair_projectivePoint N X Y h, evalHomogeneousPair_projectivePoint M _ _ (hn X Y h)]
    change RatdefsSpec.projectivePoint (RatdefsSpec.evalBinaryForm (substituteBinaryForm M.val.1 N.val) X Y)
      (RatdefsSpec.evalBinaryForm (substituteBinaryForm M.val.2 N.val) X Y) = _
    simp only [eval_substituteBinaryForm]
  funext p
  induction p using OnePoint.rec with
  | infty =>
    simpa [RatdefsSpec.projectivePoint, DiskSpec.sphereInfty, D12Complex.sphereInfty] using
      hcomp 1 0 (by simp)
  | coe z =>
    simpa [RatdefsSpec.projectivePoint, DiskSpec.sphereFinite, D12Complex.sphereFinite] using
      hcomp z 1 (by simp)

open D12Complex.LocalQuotientsArithmetic (fill_congr fill_of_analyticAt)
open Specs.D12Complex.Ch07.LocalQuotientsArithmetic.Objects (fill)

private theorem fill_polynomial_quotient (P Q : Polynomial ℂ) (hQ : Q ≠ 0) (a : ℂ)
    (ha : P.eval a ≠ 0 ∨ Q.eval a ≠ 0) :
    fill (fun z => P.eval z / Q.eval z) a = RatdefsSpec.projectivePoint (P.eval a) (Q.eval a) := by
  have hp : AnalyticAt ℂ (fun z => P.eval z) a :=
    AnalyticOnNhd.eval_polynomial P a (Set.mem_univ _)
  have hq : AnalyticAt ℂ (fun z => Q.eval z) a :=
    AnalyticOnNhd.eval_polynomial Q a (Set.mem_univ _)
  by_cases hz : Q.eval a = 0
  · have hp0 := ha.resolve_right (not_not_intro hz)
    have hqTop : meromorphicOrderAt (fun z => Q.eval z) a ≠ ⊤ := by
      intro ht
      have hnz := (eventually_eval_ne_zero_cofinite hQ).filter_mono (nhdsNE_le_cofinite a)
      have hf : ∀ᶠ _ in 𝓝[≠] a, False := by
        filter_upwards [meromorphicOrderAt_eq_top_iff.mp ht, hnz] with z he hn
        exact hn he
      exact (inferInstance : (𝓝[≠] a).NeBot).ne (eventually_false_iff_eq_bot.mp hf)
    have hqPos : 0 < meromorphicOrderAt (fun z => Q.eval z) a := by
      apply (tendsto_zero_iff_meromorphicOrderAt_pos hq.meromorphicAt).mp
      have ht : Tendsto (fun z => Q.eval z) (𝓝[≠] a) (𝓝 (Q.eval a)) :=
        hq.continuousAt.mono_left nhdsWithin_le_nhds
      rwa [hz] at ht
    have hpOrder : meromorphicOrderAt (fun z => P.eval z) a = 0 :=
      hp.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hp0
    have ho : meromorphicOrderAt (fun z => P.eval z / Q.eval z) a < 0 := by
      change meromorphicOrderAt ((fun z => P.eval z) / fun z => Q.eval z) a < 0
      rw [meromorphicOrderAt_div hp.meromorphicAt hq.meromorphicAt, hpOrder]
      open LinearOrderedAddCommGroupWithTop in
      calc
        0 - meromorphicOrderAt (fun z => Q.eval z) a <
            meromorphicOrderAt (fun z => Q.eval z) a - meromorphicOrderAt (fun z => Q.eval z) a :=
          (sub_lt_sub_iff_left_of_ne_top hqTop).mpr hqPos
        _ = 0 := sub_self_eq_zero_of_ne_top hqTop
    simp only [fill, RatdefsSpec.projectivePoint, ite_eq_left ho, ite_eq_left hz]
  · change D12Complex.LocalQuotientsArithmetic.fill ((fun z => P.eval z) / fun z => Q.eval z) a = _
    rw [fill_of_analyticAt (hp.div hq hz)]
    simp only [RatdefsSpec.projectivePoint, ite_eq_right hz]
    rfl

private def reverseFormPolynomial {d : ℕ} (A : BinaryForm d) : Polynomial ℂ :=
  ∑ i : Fin (d + 1), monomial (d - (i : ℕ)) (A i)

private theorem eval_reverseFormPolynomial {d : ℕ} (A : BinaryForm d) (w : ℂ) :
    (reverseFormPolynomial A).eval w = RatdefsSpec.evalBinaryForm A 1 w := by
  simp [reverseFormPolynomial, RatdefsSpec.evalBinaryForm, eval_finsetSum, eval_monomial]

private theorem reverseFormPolynomial_ne_zero {d : ℕ} {A : BinaryForm d}
    (hA : dehomogenize A ≠ 0) : reverseFormPolynomial A ≠ 0 := by
  classical
  intro hz
  apply hA
  have hcoeff (i : Fin (d + 1)) : (reverseFormPolynomial A).coeff (d - (i : ℕ)) = A i := by
    simp only [reverseFormPolynomial, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      refine ite_eq_right fun h => hji (Fin.ext ?_)
      omega
    · simp
  have hzero (i : Fin (d + 1)) : A i = 0 := by rw [← hcoeff, hz, coeff_zero]
  simp [dehomogenize, HomogeneousSpec.dehomogenize, hzero]

theorem evalHomogeneousPair_eq_extension {d : ℕ} (hd : 1 ≤ d) (M : AdmissiblePair d) :
    RatdefsSpec.evalHomogeneousPair M =
      D12Complex.RationalInfinity.extension (dehomogenize M.val.1) (dehomogenize M.val.2) := by
  let P := dehomogenize M.val.1
  let Q := dehomogenize M.val.2
  have hQ : Q ≠ 0 := ((admissible_iff_dehomogenize hd M.val).mp M.property).1
  funext p
  induction p using OnePoint.rec with
  | coe z =>
    change RatdefsSpec.projectivePoint (RatdefsSpec.evalBinaryForm M.val.1 z 1)
      (RatdefsSpec.evalBinaryForm M.val.2 z 1) = fill (fun w => P.eval w / Q.eval w) z
    rw [← eval_dehomogenize, ← eval_dehomogenize, fill_polynomial_quotient _ _ hQ]
    simpa only [P, Q, eval_dehomogenize] using M.property z 1 (by simp)
  | infty =>
    let U := reverseFormPolynomial M.val.1
    let V := reverseFormPolynomial M.val.2
    have hV : V ≠ 0 := reverseFormPolynomial_ne_zero hQ
    -- Multiplying both reciprocal polynomials by w^d gives the (1,w) chart.
    have hgerm : D12Complex.reciprocalPullback (D12Complex.RationalInfinity.rational P Q)
        =ᶠ[𝓝[≠] (0 : ℂ)] fun w => U.eval w / V.eval w := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw : w ≠ 0 := hw
      change P.eval w⁻¹ / Q.eval w⁻¹ = U.eval w / V.eval w
      have hscale (A : BinaryForm d) :
          RatdefsSpec.evalBinaryForm A 1 w = w ^ d * (dehomogenize A).eval w⁻¹ := by
        simpa only [mul_inv_cancel₀ hw, mul_one, eval_dehomogenize] using eval_scale A w w⁻¹ 1
      simp only [P, Q, U, V, eval_reverseFormPolynomial, hscale, mul_div_mul_left _ _ (pow_ne_zero d hw)]
    change RatdefsSpec.projectivePoint (RatdefsSpec.evalBinaryForm M.val.1 1 0)
      (RatdefsSpec.evalBinaryForm M.val.2 1 0) =
        fill (D12Complex.reciprocalPullback (D12Complex.RationalInfinity.rational P Q)) 0
    rw [fill_congr _ _ _ hgerm, fill_polynomial_quotient _ _ hV]
    · simp only [U, V, eval_reverseFormPolynomial]
    · simpa only [U, V, eval_reverseFormPolynomial] using M.property 1 0 (by simp)

private theorem cross_eq_of_projectivePoint_eq {a b c t : ℂ}
    (h : RatdefsSpec.projectivePoint a b = RatdefsSpec.projectivePoint c t) :
    a * t = c * b := by
  by_cases hb : b = 0 <;> by_cases ht : t = 0
  · simp [hb, ht]
  · simp [RatdefsSpec.projectivePoint, hb, ht, DiskSpec.sphereFinite, DiskSpec.sphereInfty,
      D12Complex.sphereFinite, D12Complex.sphereInfty] at h
  · simp [RatdefsSpec.projectivePoint, hb, ht, DiskSpec.sphereFinite, DiskSpec.sphereInfty,
      D12Complex.sphereFinite, D12Complex.sphereInfty] at h
  · exact (div_eq_div_iff hb ht).mp (D12Complex.sphereFinite_injective (by
      simpa only [RatdefsSpec.projectivePoint, ite_eq_right hb, ite_eq_right ht] using h))

private theorem polynomial_pair_proportional {P Q U V : Polynomial ℂ}
    (hQ : Q ≠ 0) (hc : IsCoprime P Q) (hu : IsCoprime U V) (hcross : P * V = U * Q) :
    ∃ c : ℂ, c ≠ 0 ∧ U = C c * P ∧ V = C c * Q := by
  obtain ⟨R, hV⟩ := hc.symm.dvd_of_dvd_mul_left (show Q ∣ P * V from
    ⟨U, by rw [hcross, mul_comm U Q]⟩)
  have hU : U = P * R := by
    apply mul_left_cancel₀ hQ
    calc
      Q * U = P * V := (mul_comm Q U).trans hcross.symm
      _ = Q * (P * R) := by rw [hV]; ring
  have hunit : IsUnit R := hu.isUnit_of_dvd' ⟨P, hU.trans (mul_comm P R)⟩
    ⟨Q, hV.trans (mul_comm Q R)⟩
  have hdeg : R.natDegree = 0 := natDegree_eq_of_degree_eq_some
    (isUnit_iff_degree_eq_zero.mp hunit)
  have hR : R = C (R.coeff 0) := eq_C_of_natDegree_le_zero hdeg.le
  have hc0 : R.coeff 0 ≠ 0 := by
    intro hz
    apply hunit.ne_zero
    rw [hR, hz, map_zero]
  exact ⟨R.coeff 0, hc0, hU.trans ((congrArg (P * ·) hR).trans (mul_comm ..)),
    hV.trans ((congrArg (Q * ·) hR).trans (mul_comm ..))⟩

theorem admissiblePair_unique {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e)
    (M : AdmissiblePair d) (N : AdmissiblePair e)
    (h : RatdefsSpec.evalHomogeneousPair M = RatdefsSpec.evalHomogeneousPair N) :
    ∃ hde : d = e, RatdefsSpec.ScalarEquivalent M (hde.symm ▸ N) := by
  let P := dehomogenize M.val.1
  let Q := dehomogenize M.val.2
  let U := dehomogenize N.val.1
  let V := dehomogenize N.val.2
  obtain ⟨hQ, hcopM, hdegM⟩ : Q ≠ 0 ∧ IsCoprime P Q ∧ max P.natDegree Q.natDegree = d :=
    (admissible_iff_dehomogenize hd M.val).mp M.property
  obtain ⟨_, hcopN, hdegN⟩ : V ≠ 0 ∧ IsCoprime U V ∧ max U.natDegree V.natDegree = e :=
    (admissible_iff_dehomogenize he N.val).mp N.property
  have hcross : P * V = U * Q := by
    apply eq_of_infinite_eval_eq
    have hall (z : ℂ) : (P * V).eval z = (U * Q).eval z := by
      have hz := congrFun h (DiskSpec.sphereFinite z)
      change RatdefsSpec.projectivePoint (RatdefsSpec.evalBinaryForm M.val.1 z 1)
        (RatdefsSpec.evalBinaryForm M.val.2 z 1) =
        RatdefsSpec.projectivePoint (RatdefsSpec.evalBinaryForm N.val.1 z 1)
          (RatdefsSpec.evalBinaryForm N.val.2 z 1) at hz
      rw [← eval_dehomogenize, ← eval_dehomogenize, ← eval_dehomogenize, ← eval_dehomogenize] at hz
      simpa only [eval_mul] using cross_eq_of_projectivePoint_eq hz
    simpa only [hall, Set.ofPred_true] using (Set.infinite_univ : (Set.univ : Set ℂ).Infinite)
  obtain ⟨c, hc, hU, hV⟩ := polynomial_pair_proportional hQ hcopM hcopN hcross
  have hde : d = e := by
    rw [hU, hV, natDegree_C_mul hc, natDegree_C_mul hc] at hdegN
    exact hdegM.symm.trans hdegN
  dsimp only [P, Q, U, V] at hU hV
  clear * - hde hc hU hV
  subst e
  refine ⟨rfl, c, hc, Prod.ext ?_ ?_⟩
  · funext i
    change N.val.1 i = c * M.val.1 i
    have hi := congrArg (fun f : Polynomial ℂ => f.coeff (i : ℕ)) hU
    simpa only [coeff_C_mul, coeff_dehomogenize] using hi
  · funext i
    change N.val.2 i = c * M.val.2 i
    have hi := congrArg (fun f : Polynomial ℂ => f.coeff (i : ℕ)) hV
    simpa only [coeff_C_mul, coeff_dehomogenize] using hi

end YeChenII
