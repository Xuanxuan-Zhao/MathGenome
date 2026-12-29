import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.LayerResidual
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.InnerLayer
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace JointExpansions.AN15.LayerResidual
open InnerLayer Polynomial Finset

private def T (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ i ∈ range n, taylorCoeff f i * x^i

private lemma tbound (f : ℝ → ℝ) (n : ℕ)
    (hf : ContDiffOn ℝ n f (Set.Icc 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - T f n x| ≤ C * x^n := by
  suffices ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - T f n x| ≤ C * x^n by
    obtain ⟨C,h⟩ := this
    exact ⟨|C|, abs_nonneg _, fun x hx => (h x hx).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hx.1 _))⟩
  cases n with
  | zero => simpa [T, Real.norm_eq_abs] using
      isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  | succ n =>
    rw [Nat.cast_succ] at hf
    have ht (x : ℝ) : T f (n+1) x = taylorWithinEval f n (Set.Icc 0 1) 0 x := by
      clear hf
      induction n with
      | zero => simp [T, taylorCoeff]
      | succ n ih =>
        unfold T at *
        rw [sum_range_succ, ih, taylorWithinEval_succ]
        simp only [taylorCoeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
          smul_eq_mul, sub_zero, div_eq_mul_inv]
        ring
    simpa only [ht, sub_zero, Real.norm_eq_abs] using
      exists_taylor_mean_remainder_bound zero_le_one hf

private lemma decay {c κ : ℝ} (h : κ < c) (P : ℝ[X]) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s →
      s^m * |profile c P s| ≤ C * Real.exp (-κ*s) := by
  let D := fun n : ℕ => (n.factorial : ℝ) / (c-κ)^n
  have hp := sub_pos.mpr h
  have hd (n : ℕ) : 0 ≤ D n := by unfold D; positivity
  refine ⟨∑ i ∈ range (P.natDegree+1), |P.coeff i| * D (m+i),
    sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (hd _)), ?_⟩
  intro s hs
  have he (n : ℕ) : s^n * Real.exp (-c*s) ≤ D n * Real.exp (-κ*s) := by
    have hh := Real.pow_div_factorial_le_exp ((c-κ)*s) (by positivity) n
    rw [mul_pow, div_le_iff₀ (by positivity)] at hh
    rw [show -κ*s = (c-κ)*s + -c*s by ring, Real.exp_add, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    unfold D
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm, mul_comm _ (Real.exp _)]
    exact hh
  have eq : P.eval s = ∑ i ∈ range (P.natDegree+1), P.coeff i * s^i := by
    conv => lhs; rw [P.as_sum_range_C_mul_X_pow, eval_finsetSum]
    simp
  rw [profile, abs_mul, abs_of_pos (Real.exp_pos _), eq, ← mul_assoc, sum_mul]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (pow_nonneg hs _)]
  convert mul_le_mul_of_nonneg_left (he (m+i)) (abs_nonneg (P.coeff i)) using 1 <;>
    ring


private lemma productBound {c κ : ℝ} (h : κ < c) (P : ℝ[X]) (m : ℕ)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ m f (Set.Icc 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |(f x - T f m x) * profile c P (x/ε)| ≤
        C * ε^m * Real.exp (-κ*(x/ε)) := by
  obtain ⟨A,hA,ha⟩ := tbound f m hf
  obtain ⟨B,hB,hb⟩ := decay h P m
  refine ⟨A*B, ?_, ?_⟩
  · exact mul_nonneg hA hB
  intro ε hε x hx
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right (ha x hx) (abs_nonneg _)).trans ?_
  have eq : x^m = ε^m * (x/ε)^m := by rw [← mul_pow, mul_div_cancel₀ _ hε.ne']
  rw [eq]
  convert mul_le_mul_of_nonneg_left (hb (x/ε) (div_nonneg hx.1 hε.le))
    (mul_nonneg hA (pow_nonneg hε.le m)) using 1 <;> ring

private lemma pd (c : ℝ) (P : ℝ[X]) (s : ℝ) :
    HasDerivAt (profile c P) (deriv (profile c P) s) s :=
  (((hasDerivAt_id' s).const_mul (-c)).exp.mul (P.hasDerivAt s)).differentiableAt.hasDerivAt

private lemma ds (U : ℕ → ℝ → ℝ) (N : ℕ) (ε : ℝ)
    (hu : ∀ j s, HasDerivAt (U j) (deriv (U j) s) s) (w : ℕ → ℝ) :
    deriv (fun y => ∑ j ∈ range (N+1), w j * U j (y/ε)) =
      fun x => ∑ j ∈ range (N+1), w j * (deriv (U j) (x/ε) * (1/ε)) := by
  funext x
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro j _
  exact ((hu j (x/ε)).comp x ((hasDerivAt_id' x).div_const ε)).const_mul (w j)

private lemma triangle (F : ℕ → ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ range (N+1), ∑ i ∈ range j, F (j-(i+1)) i) =
    ∑ j ∈ range (N+1), ∑ i ∈ range (N-j), F j i := by
  rw [sum_range_succ', sum_range_succ (fun j => ∑ i ∈ range (N-j), F j i)]
  simp only [range_zero, sum_empty, add_zero, Nat.sub_self]
  rw [← sum_range_diag_flip N F]
  apply sum_congr rfl
  intro j _
  rw [← sum_range_reflect (fun i => F i (j-i))]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  congr 1 <;> omega


private lemma cancel (a b : ℝ → ℝ) (d : ℕ → ℝ) (N : ℕ)
    (ha : 0 < a 0) (ε s : ℝ) :
    let U := fun j => profile (a 0) (poly a b d j)
    (∑ j ∈ range (N+1), ε^j * (deriv (deriv (U j)) s + a 0 * deriv (U j) s)) =
      -∑ j ∈ range (N+1), ε^j * ((T a (N-j+1) (ε*s) - a 0) * deriv (U j) s +
        ε * (T b (N-j) (ε*s) * U j s)) := by
  intro U
  let F := fun j i : ℕ => ε^j * (taylorCoeff a (i+1) * (ε*s)^(i+1) * deriv (U j) s +
    ε * (taylorCoeff b i * (ε*s)^i * U j s))
  trans -(∑ j ∈ range (N+1), ∑ i ∈ range j, F (j-(i+1)) i)
  · rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    have eq := (layer_correct a b d ha).2.2 j s
    dsimp only [U]
    rw [eq, mul_neg, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    have ep : ε^j = ε^(j-(i+1)) * ε^(i+1) := by
      rw [← pow_add, Nat.sub_add_cancel (mem_range.mp hi)]
    unfold F U
    rw [ep, mul_pow, mul_pow, pow_succ ε i]
    ring
  rw [triangle]
  congr 1
  apply sum_congr rfl
  intro j _
  unfold T
  rw [sum_range_succ' (fun i => taylorCoeff a i * (ε*s)^i)]
  have e : taylorCoeff a 0 = a 0 := by simp [taylorCoeff]
  rw [e, pow_zero, mul_one, add_sub_cancel_right, sum_mul, sum_mul, mul_sum,
    ← sum_add_distrib, mul_sum]

private def remTerm (a b : ℝ → ℝ) (d : ℕ → ℝ) (N j : ℕ) (ε x : ℝ) :=
  let u := profile (a 0) (poly a b d j)
  ε^j * ((a x - T a (N-j+1) x) * deriv u (x/ε) +
    ε * ((b x - T b (N-j) x) * u (x/ε)))

private lemma identity (a b : ℝ → ℝ) (d : ℕ → ℝ) (N : ℕ)
    (ha : 0 < a 0) (ε x : ℝ) (he : 0 < ε) :
    let u := layerSum a b d N ε
    ε * (ε * deriv (deriv u) x + a x * deriv u x + b x * u x) =
      ∑ j ∈ range (N+1), remTerm a b d N j ε x := by
  let U := fun j => profile (a 0) (poly a b d j)
  have h1 : deriv (layerSum a b d N ε) =
      fun y => ∑ j ∈ range (N+1), (ε^j * (1/ε)) * deriv (U j) (y/ε) := by
    refine (ds U N ε (fun j => pd _ _) (fun j => ε^j)).trans ?_
    funext y
    apply sum_congr rfl
    intro j _
    ring
  have h2 := ds (fun j => deriv (U j)) N ε (by
    intro j s
    unfold U
    rw [deriv_profile]
    exact pd _ _ _) (fun j => ε^j * (1/ε))
  have hc := cancel a b d N ha ε (x/ε)
  dsimp only at hc ⊢
  rw [mul_div_cancel₀ _ he.ne'] at hc
  rw [h1, h2]
  unfold layerSum
  simp only [mul_sum, ← sum_add_distrib]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  refine Eq.trans ?_ (sub_eq_zero.mpr hc)
  rw [sub_neg_eq_add, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold remTerm U
  dsimp only
  field_simp
  ring


private lemma termBound (N : ℕ) (a b : ℝ → ℝ) (d : ℕ → ℝ) (κ : ℝ)
    (ha : ContDiffOn ℝ (N+1 : ℕ) a (Set.Icc 0 1))
    (hb : ContDiffOn ℝ (N+1 : ℕ) b (Set.Icc 0 1))
    (hk : κ < a 0) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (j ≤ N → ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |remTerm a b d N j ε x| ≤ C * ε^(N+1) * Real.exp (-κ*(x/ε))) ∧
      |ε^j * profile (a 0) (poly a b d j) (1/ε)| ≤ C * Real.exp (-κ*(1/ε)) := by
  let P := poly a b d j
  obtain ⟨A,hA,h₁⟩ := productBound hk (shift (a 0) P) (N-j+1) a
    (ha.of_le (Nat.cast_le.mpr (by omega)))
  obtain ⟨B,hB,h₂⟩ := productBound hk P (N-j) b
    (hb.of_le (Nat.cast_le.mpr (by omega)))
  obtain ⟨D,hD,h₃⟩ := decay hk P 0
  refine ⟨max (A+B) D, le_max_of_le_right hD, ?_⟩
  intro ε he he'
  constructor
  · intro hj x hx
    unfold remTerm
    dsimp only
    rw [deriv_profile, abs_mul, abs_of_pos (pow_pos he _)]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg he.le _)).trans ?_
    rw [abs_mul ε, abs_of_pos he]
    refine (mul_le_mul_of_nonneg_left (add_le_add (h₁ ε he x hx)
      (mul_le_mul_of_nonneg_left (h₂ ε he x hx) he.le)) (pow_nonneg he.le j)).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left (A+B) D) (pow_nonneg he.le (N+1)))
      (Real.exp_pos _).le)
    have eq : ε^(N+1) = ε^j * ε^(N-j+1) := by
      rw [← pow_add, show j+(N-j+1) = N+1 by omega]
    rw [eq, pow_succ ε (N-j)]
    exact le_of_eq (by ring)
  · rw [abs_mul, abs_of_pos (pow_pos he _)]
    have hd := h₃ (1/ε) (by positivity)
    rw [pow_zero, one_mul] at hd
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ he.le he')).trans
      (hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))

theorem residual : residualSpec := by
  intro N a b d κ ha hb hκ hk
  choose C hC h using termBound N a b d κ ha hb hk
  let S := ∑ j ∈ range (N+1), C j
  have hs : 0 ≤ S := sum_nonneg (fun j _ => hC j)
  have hl : S ≤ S+1 := by linarith
  refine ⟨S+1, by positivity, ?_⟩
  intro ε he he'
  dsimp only
  constructor
  · intro x hx
    apply le_of_mul_le_mul_left _ he
    conv => lhs; lhs; rw [← abs_of_pos he]
    rw [← abs_mul, identity a b d N (hκ.trans hk) ε x he]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [show ε * ((S+1) * ε^N * Real.exp (-κ*(x/ε))) =
      (S+1) * ε^(N+1) * Real.exp (-κ*(x/ε)) by ring]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hl (pow_nonneg he.le _)) (Real.exp_pos _).le)
    unfold S
    rw [sum_mul, sum_mul]
    exact sum_le_sum fun j hj => (h j ε he he').1 (Nat.le_of_lt_succ (mem_range.mp hj)) x hx
  · unfold layerSum
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le)
    unfold S
    rw [sum_mul]
    exact sum_le_sum fun j _ => (h j ε he he').2

end JointExpansions.AN15.LayerResidual

