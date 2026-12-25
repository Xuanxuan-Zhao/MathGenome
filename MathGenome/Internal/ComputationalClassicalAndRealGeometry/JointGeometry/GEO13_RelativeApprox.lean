import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RelativeApprox
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ApproximateC1
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SmoothIdeal
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Set MvPolynomial
open scoped ContDiff Topology
open Specs.JointGeometry.RealAffine Specs.JointGeometry.RelativeApprox
open JointGeometry.Nash

namespace JointGeometry.RelativeApprox

noncomputable section

private theorem smooth_eval {n : ℕ} (p : Poly n) :
    ContDiff ℝ ∞ (fun x => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : Point n => c))
  | add p q hp hq => simpa only [map_add, Pi.add_apply] using hp.add hq
  | mul_X p i hp =>
    simpa only [map_mul, eval_X, Pi.mul_apply] using hp.mul (contDiff_apply ℝ (fun _ => ℝ) i)

private theorem smoothIdealTuples {n m : ℕ} {L : Set (Point n)} (p : Fin m → Poly n)
    {F : Point n → ℝ} (hc : IsCompact L) (ha : isAlgebraic L) (hn : isNonsingular L)
    (hp : Ideal.span (range p) = vanishingIdeal L) (hF : ContDiff ℝ ∞ F)
    (hzero : ∀ x ∈ L, F x = 0) :
    ∃ H : Fin m → Point n → ℝ, (∀ i, ContDiff ℝ ∞ (H i)) ∧
      (∀ x, F x = ∑ i, eval x (p i) * H i x) ∧
      (HasCompactSupport F → ∀ i, HasCompactSupport (H i)) := by
  let e := coordinates n
  obtain ⟨H, hs, heq, hcs⟩ := @SmoothIdeal.smoothIdealDivision n m L p (F ∘ e)
    hc ha hn hp (hF.comp e.contDiff) (fun z hz => hzero _ hz)
  refine ⟨fun i => H i ∘ e.symm, fun i => (hs i).comp e.symm.contDiff, ?_, ?_⟩
  · intro x
    simpa [e, Function.comp_def] using heq (e.symm x)
  · intro h i
    exact (hcs (h.comp_homeomorph e.toHomeomorph) i).comp_homeomorph e.symm.toHomeomorph

private theorem generator_mem {n m : ℕ} {L : Set (Point n)} {p : Fin m → Poly n}
    (hp : Ideal.span (range p) = vanishingIdeal L) (i : Fin m) : p i ∈ vanishingIdeal L :=
  hp ▸ Ideal.subset_span (mem_range_self i)

private theorem linear_apply_bound {r : ℕ} (A : Point r →L[ℝ] ℝ) {η : ℝ}
    (h : ∀ i : Fin r, |A (Pi.single i 1)| ≤ η) (v : Point r) :
    |A v| ≤ (r : ℝ) * η * ‖v‖ := by
  have he : v = ∑ i : Fin r, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij.symm]
    · simp
  calc
    |A v| = |∑ i : Fin r, v i * A (Pi.single i 1)| := by
      conv_lhs => rw [he]
      simp
    _ ≤ ∑ i : Fin r, |v i * A (Pi.single i 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin r, η * ‖v‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, mul_comm]
      exact mul_le_mul (h i) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i)
        (abs_nonneg _) ((abs_nonneg _).trans (h i))
    _ = _ := by simp [mul_assoc]

private theorem weightedApproximation {n r : ℕ} {K U : Set (Point n)} (hK : IsCompact K)
    (hKU : K ⊆ U) {s : Point n → Point r} {w : Point n → ℝ} {G : Point r → ℝ}
    (hs : ContDiff ℝ ∞ s) (hw : ContDiff ℝ ∞ w) (hG : ContDiff ℝ ∞ G)
    (a b : Point r) (hbox : ∀ x ∈ U, s x ∈ Icc a b)
    {B : ℝ} (hB : ∀ x ∈ U, |w x| ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Poly r,
      (∀ x ∈ U, |w x * eval (s x) P - w x * G (s x)| < ε) ∧
      C1Close K ε (fun x => w x * eval (s x) P) (fun x => w x * G (s x)) := by
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    (hw.continuous_fderiv (by simp)).continuousOn
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hs.continuous_fderiv (by simp)).continuousOn
  let C : ℝ := 1 + |B| + |D| + |M|
  have hC : 0 < C := by dsimp [C]; positivity
  have hBC : B ≤ C := by dsimp [C]; linarith [le_abs_self B, abs_nonneg D, abs_nonneg M]
  have hDC : D ≤ C := by dsimp [C]; linarith [le_abs_self D, abs_nonneg B, abs_nonneg M]
  have hMC : M ≤ C := by dsimp [C]; linarith [le_abs_self M, abs_nonneg B, abs_nonneg D]
  let T : ℝ := C + C * ((r : ℝ) * C)
  have hT : 0 < T := add_pos_of_pos_of_nonneg hC (by positivity)
  have hCT : C ≤ T := le_add_of_nonneg_right (by positivity)
  let η := ε / (T + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  have herror : T * η < ε := by
    dsimp [η]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < T + 1)]
    nlinarith
  obtain ⟨P, hP⟩ := JointGeometry.approximateC1 r a b G hG η hη
  let g : Point r → ℝ := fun y => eval y P
  let E : Point r → ℝ := fun y => g y - G y
  have hE : ContDiff ℝ ∞ E := (smooth_eval P).sub hG
  have hvalue (x : Point n) (hx : x ∈ U) : |E (s x)| ≤ η := (hP _ (hbox x hx)).1.le
  have hpartial (x : Point n) (hx : x ∈ U) (i : Fin r) :
      |fderiv ℝ E (s x) (Pi.single i 1)| ≤ η := by
    have he := (((smooth_eval P).differentiable (by simp) (s x)).hasFDerivAt.sub
      (hG.differentiable (by simp) (s x)).hasFDerivAt).fderiv
    rw [show fderiv ℝ E (s x) = _ from he, sub_apply]
    exact ((hP _ (hbox x hx)).2 i).le
  have hv (x : Point n) (hx : x ∈ U) : |w x * g (s x) - w x * G (s x)| < ε := by
    rw [← mul_sub, abs_mul]
    exact lt_of_le_of_lt
      ((mul_le_mul ((hB x hx).trans (hBC.trans hCT)) (hvalue x hx)
        (abs_nonneg _) hT.le)) herror
  refine ⟨P, hv, fun x hx => ⟨hv x (hKU hx), ?_⟩⟩
  intro j
  let v : Point n := Pi.single j 1
  have hvnorm : ‖v‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    by_cases h : i = j
    · subst i; simp [v]
    · simp [v, Pi.single_eq_of_ne h]
  have hcoeff : |fderiv ℝ w x v| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (by simpa using ((fderiv ℝ w x).unit_le_opNorm v hvnorm).trans ((hD x hx).trans hDC))
  have hscoeff : ‖fderiv ℝ s x v‖ ≤ C :=
    by simpa using ((fderiv ℝ s x).unit_le_opNorm v hvnorm).trans ((hM x hx).trans hMC)
  have hchain := ((hE.differentiable (by simp) (s x)).hasFDerivAt.comp x
    (hs.differentiable (by simp) x).hasFDerivAt)
  have hprod := (hw.differentiable (by simp) x).hasFDerivAt.mul hchain
  have hg' := (hw.mul ((smooth_eval P).comp hs)).differentiable (by simp) x
  have hG' := (hw.mul (hG.comp hs)).differentiable (by simp) x
  have heq : (fun y => w y * E (s y)) = (fun y => w y * g (s y) - w y * G (s y)) :=
    funext fun _ => mul_sub _ _ _
  have hd := (hg'.hasFDerivAt.sub hG'.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => w y * g (s y) - w y * G (s y)) x = _ at hd
  rw [← heq] at hd
  have hpd := hprod.fderiv
  change fderiv ℝ (fun y => w y * E (s y)) x = _ at hpd
  rw [hpd] at hd
  change _ = fderiv ℝ (fun y => w y * g (s y)) x -
    fderiv ℝ (fun y => w y * G (s y)) x at hd
  change |(fderiv ℝ (fun y => w y * g (s y)) x -
    fderiv ℝ (fun y => w y * G (s y)) x) v| < ε
  rw [← hd]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]
  apply lt_of_le_of_lt (abs_add_le ..)
  have hfirst := linear_apply_bound (fderiv ℝ E (s x)) (hpartial x (hKU hx))
    (fderiv ℝ s x v)
  have hEbound : |fderiv ℝ E (s x) (fderiv ℝ s x v)| ≤ (r : ℝ) * C * η := by
    calc
      _ ≤ (r : ℝ) * η * ‖fderiv ℝ s x v‖ := hfirst
      _ ≤ (r : ℝ) * η * C := mul_le_mul_of_nonneg_left hscoeff (by positivity)
      _ = _ := by ring
  have hterm₁ : |E (s x) * fderiv ℝ w x v| ≤ C * η := by
    rw [abs_mul, mul_comm C]
    exact mul_le_mul (hvalue x (hKU hx)) hcoeff (abs_nonneg _) hη.le
  have hterm₂ : |w x * fderiv ℝ E (s x) (fderiv ℝ s x v)| ≤ C * ((r : ℝ) * C * η) := by
    rw [abs_mul]
    exact mul_le_mul ((hB x (hKU hx)).trans hBC) hEbound (abs_nonneg _) hC.le
  have htotal : C * η + C * ((r : ℝ) * C * η) = T * η := by dsimp [T]; ring
  exact (add_le_add hterm₂ hterm₁).trans_lt (by rw [add_comm, htotal]; exact herror)

private theorem abs_sum_sub_le {m : ℕ} (u v : Fin m → ℝ) {η : ℝ}
    (h : ∀ i, |u i - v i| ≤ η) :
    |(∑ i, u i) - ∑ i, v i| ≤ (m : ℝ) * η := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))

private theorem sum_c1 {n m : ℕ} {K : Set (Point n)} {ε η : ℝ}
    {g f : Fin m → Point n → ℝ}
    (hg : ∀ i x, DifferentiableAt ℝ (g i) x) (hf : ∀ i x, DifferentiableAt ℝ (f i) x)
    (h : ∀ i, C1Close K η (g i) (f i)) (hη : (m : ℝ) * η < ε) :
    C1Close K ε (fun x => ∑ i, g i x) (fun x => ∑ i, f i x) := by
  intro x hx
  refine ⟨(abs_sum_sub_le _ _ (fun i => ((h i x hx).1).le)).trans_lt hη, fun j => ?_⟩
  rw [fderiv_fun_sum (fun i _ => hg i x), fderiv_fun_sum (fun i _ => hf i x)]
  simp only [sum_apply]
  exact (abs_sum_sub_le _ _ (fun i => ((h i x hx).2 j).le)).trans_lt hη

private theorem small_term_error (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (m : ℝ) * (ε / ((m : ℝ) + 1)) < ε := by
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < m + 1)]
  nlinarith

theorem polynomialApproximation : PolynomialApproximation := by
  intro n m L p F hc ha hn hp hF hzero a b ε hε
  obtain ⟨H, hH, hsum, _⟩ := smoothIdealTuples p hc ha hn hp hF hzero
  let η : ℝ := ε / ((m : ℝ) + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  have hex (i : Fin m) : ∃ q : Poly n,
      C1Close (Icc a b) η (fun x => eval x (p i) * eval x q) (fun x => eval x (p i) * H i x) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (smooth_eval (p i)).continuous.continuousOn
    obtain ⟨q, _, hq⟩ := weightedApproximation isCompact_Icc (Subset.rfl : Icc a b ⊆ Icc a b)
      contDiff_id (smooth_eval (p i)) (hH i) a b (fun _ hx => hx)
      (fun x hx => by simpa only [Real.norm_eq_abs] using hB x hx) η hη
    exact ⟨q, hq⟩
  choose q hq using hex
  refine ⟨∑ i, p i * q i, Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_right _ _ (generator_mem hp i)), ?_⟩
  simp only [map_sum, map_mul]
  rw [show F = fun x => ∑ i, eval x (p i) * H i x from funext hsum]
  exact sum_c1 (fun i => ((smooth_eval (p i)).mul (smooth_eval (q i))).differentiable (by simp))
    (fun i => ((smooth_eval (p i)).mul (hH i)).differentiable (by simp)) hq (small_term_error m hε)

private def denominator (n : ℕ) : Poly n := 1 + ∑ i : Fin n, X i ^ 2

private theorem eval_denominator {n : ℕ} (x : Point n) :
    eval x (denominator n) = 1 + ∑ i, x i ^ 2 := by simp [denominator]

private theorem denominator_ge_one {n : ℕ} (x : Point n) : 1 ≤ eval x (denominator n) := by
  rw [eval_denominator]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem denominator_pos {n : ℕ} (x : Point n) : 0 < eval x (denominator n) :=
  zero_lt_one.trans_le (denominator_ge_one x)

private theorem coordinate_le_denominator {n : ℕ} (x : Point n) (i : Fin n) :
    |x i| ≤ eval x (denominator n) := by
  have h : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have hs := sq_abs (x i)
  rw [eval_denominator]
  nlinarith [sq_nonneg (|x i| - 1)]

private theorem polynomial_growth {n : ℕ} (p : Poly n) :
    ∃ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |eval x p| ≤ B * eval x (denominator n) ^ k := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, |c|, abs_nonneg c, by simp⟩
  | add p q hp hq =>
    obtain ⟨k, B, hB, hp⟩ := hp
    obtain ⟨l, C, hC, hq⟩ := hq
    refine ⟨k + l, B + C, add_nonneg hB hC, fun x => ?_⟩
    rw [map_add, add_mul]
    exact (abs_add_le ..).trans (add_le_add
      ((hp x).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (denominator_ge_one x) (Nat.le_add_right k l)) hB))
      ((hq x).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (denominator_ge_one x) (Nat.le_add_left l k)) hC)))
  | mul_X p j hp =>
    obtain ⟨k, B, hB, hp⟩ := hp
    refine ⟨k + 1, B, hB, fun x => ?_⟩
    rw [map_mul, eval_X, abs_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (hp x) (coordinate_le_denominator x j) (abs_nonneg _)
      (mul_nonneg hB (pow_nonneg (denominator_pos x).le _))

/-- Affinely rescaled inverse stereographic coordinates, with height in the first slot. -/
private def stereographic {n : ℕ} (x : Point n) : Point (n + 1) :=
  Fin.cons (1 / eval x (denominator n)) (fun j => x j / eval x (denominator n))

private theorem smooth_stereographic {n : ℕ} : ContDiff ℝ ∞ (@stereographic n) := by
  apply contDiff_pi.mpr
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [stereographic, Fin.cons_zero]
    exact (contDiff_const (c := (1 : ℝ))).div (smooth_eval (denominator n))
      (fun x => (denominator_pos x).ne')
  · simp only [stereographic, Fin.cons_succ]
    exact (contDiff_apply ℝ (fun _ => ℝ) i).div (smooth_eval (denominator n))
      (fun x => (denominator_pos x).ne')

private theorem stereographic_mem_box {n : ℕ} (x : Point n) :
    stereographic x ∈ Icc (fun _ => -1) (fun _ => 1) := by
  have h : ∀ j, |stereographic x j| ≤ 1 := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [stereographic, Fin.cons_zero, abs_div, abs_one,
        abs_of_pos (denominator_pos x)]
      exact (div_le_one (denominator_pos x)).mpr (denominator_ge_one x)
    · simp only [stereographic, Fin.cons_succ, abs_div, abs_of_pos (denominator_pos x)]
      exact (div_le_one (denominator_pos x)).mpr (coordinate_le_denominator x i)
  exact ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩

private theorem extend_stereographic {n : ℕ} {H : Point n → ℝ}
    (hH : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) (k : ℕ) :
    ∃ G : Point (n + 1) → ℝ, ContDiff ℝ ∞ G ∧
      ∀ x, G (stereographic x) = eval x (denominator n) ^ k * H x := by
  obtain ⟨M, hM⟩ := hc.isCompact.exists_bound_of_continuousOn (smooth_eval (denominator n)).continuous.continuousOn
  let c : ℝ := 1 / (2 * (|M| + 1))
  have hcpos : 0 < c := by dsimp [c]; positivity
  let inv : Point (n + 1) → Point n := fun y j => y j.succ / y 0
  let cut : Point (n + 1) → ℝ := fun y => Real.smoothTransition (y 0 / c - 1)
  let G : Point (n + 1) → ℝ := fun y => cut y * (eval (inv y) (denominator n) ^ k * H (inv y))
  refine ⟨G, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro y
    by_cases hy : y 0 = 0
    · have hn : ∀ᶠ z in nhds y, z 0 < c :=
        isOpen_lt (continuous_apply 0) continuous_const |>.mem_nhds (by simpa [hy] using hcpos)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hn] with z hz
      have hh : z 0 / c - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one hcpos).mpr hz.le)
      simp [G, cut, Real.smoothTransition.zero_of_nonpos hh]
    · have hi : ContDiffAt ℝ ∞ inv y := by
        apply contDiffAt_pi.mpr
        intro j
        exact (contDiff_apply ℝ (fun _ => ℝ) j.succ).contDiffAt.div
          (contDiff_apply ℝ (fun _ => ℝ) (0 : Fin (n + 1))).contDiffAt hy
      have hcut : ContDiff ℝ ∞ cut := by
        dsimp [cut]
        fun_prop
      exact hcut.contDiffAt.mul
        (((smooth_eval (denominator n)).contDiffAt.comp y hi).pow k |>.mul
          (hH.contDiffAt.comp y hi))
  · intro x
    have hi : inv (stereographic x) = x := by
      ext j
      change (x j / eval x (denominator n)) / (1 / eval x (denominator n)) = x j
      field_simp [(denominator_pos x).ne']
    dsimp only [G]
    rw [hi]
    by_cases hHx : H x = 0
    · simp [hHx]
    · have hle : eval x (denominator n) ≤ |M| + 1 := by
        have hx : x ∈ tsupport H := subset_tsupport _ hHx
        have hb := hM x hx
        rw [Real.norm_eq_abs, abs_of_pos (denominator_pos x)] at hb
        linarith [le_abs_self M]
      have hcut : cut (stereographic x) = 1 := by
        apply Real.smoothTransition.one_of_one_le
        change 1 ≤ (1 / eval x (denominator n)) / c - 1
        have hh := one_div_le_one_div_of_le (denominator_pos x) hle
        have hw : 2 * c ≤ 1 / eval x (denominator n) := by
          convert hh using 1
          dsimp [c]
          field_simp
        linarith [(le_div_iff₀ hcpos).mpr hw]
      rw [hcut, one_mul]

private def QuotientIn {n : ℕ} (I : Ideal (Poly n)) (f : Point n → ℝ) : Prop :=
  ∃ q d : Poly n, q ∈ I ∧ (∀ x, 0 < eval x d) ∧
    ∀ x, f x = eval x q / eval x d

private theorem QuotientIn.add {n : ℕ} {I : Ideal (Poly n)} {f g : Point n → ℝ}
    (hf : QuotientIn I f) (hg : QuotientIn I g) :
    QuotientIn I (fun x => f x + g x) := by
  obtain ⟨p, d, hp, hd, hf⟩ := hf
  obtain ⟨q, e, hq, he, hg⟩ := hg
  refine ⟨p * e + q * d, d * e, I.add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_right _ _ hq),
    fun x => by rw [map_mul]; exact mul_pos (hd x) (he x), fun x => ?_⟩
  change f x + g x = _
  rw [hf, hg, map_add, map_mul, map_mul, map_mul]
  field_simp [(hd x).ne', (he x).ne']

private theorem QuotientIn.mul {n : ℕ} {I : Ideal (Poly n)} {f g : Point n → ℝ}
    (hf : QuotientIn I f) (hg : QuotientIn ⊤ g) :
    QuotientIn I (fun x => f x * g x) := by
  obtain ⟨p, d, hp, hd, hf⟩ := hf
  obtain ⟨q, e, _, he, hg⟩ := hg
  refine ⟨p * q, d * e, Ideal.mul_mem_right _ _ hp,
    fun x => by rw [map_mul]; exact mul_pos (hd x) (he x), fun x => ?_⟩
  change f x * g x = _
  rw [hf, hg, map_mul, map_mul, div_mul_div_comm]

private theorem QuotientIn.sum {n : ℕ} {ι : Type*} {I : Ideal (Poly n)} {f : ι → Point n → ℝ}
    (s : Finset ι) (hf : ∀ i ∈ s, QuotientIn I (f i)) :
    QuotientIn I (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, I.zero_mem, by simp, by simp⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private theorem quotient_stereographic {n : ℕ} (P : Poly (n + 1)) :
    QuotientIn (⊤ : Ideal (Poly n)) (fun x => eval (stereographic x) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 1, trivial, by simp, by simp⟩
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P j hP =>
    have hj : QuotientIn (⊤ : Ideal (Poly n)) (fun x => stereographic x j) := by
      refine Fin.cases ?_ (fun i => ?_) j
      · exact ⟨1, denominator n, trivial, denominator_pos, by simp [stereographic]⟩
      · exact ⟨X i, denominator n, trivial, denominator_pos, by simp [stereographic]⟩
    simpa only [map_mul, eval_X] using hP.mul hj

private theorem weightedQuotient {n : ℕ} (I : Ideal (Poly n)) (p : Poly n) (hp : p ∈ I)
    {H : Point n → ℝ} (hH : ContDiff ℝ ∞ H) (hc : HasCompactSupport H)
    (a b : Point n) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : Point n → ℝ, ContDiff ℝ ∞ g ∧ QuotientIn I g ∧
      (∀ x, |g x - eval x p * H x| < ε) ∧
      C1Close (Icc a b) ε g (fun x => eval x p * H x) := by
  obtain ⟨k, B, _, hpBound⟩ := polynomial_growth p
  obtain ⟨G, hG, hG_eq⟩ := extend_stereographic hH hc k
  let w : Point n → ℝ := fun x => eval x p / eval x (denominator n) ^ k
  have hw : ContDiff ℝ ∞ w := (smooth_eval p).div ((smooth_eval _).pow k)
    (fun x => pow_ne_zero _ (denominator_pos x).ne')
  have hB (x : Point n) (_ : x ∈ (univ : Set (Point n))) : |w x| ≤ B := by
    rw [show w x = _ from rfl, abs_div, abs_of_pos (pow_pos (denominator_pos x) k)]
    exact (div_le_iff₀ (pow_pos (denominator_pos x) k)).mpr (hpBound x)
  obtain ⟨P, hval, hlocal⟩ := weightedApproximation isCompact_Icc (subset_univ (Icc a b))
    smooth_stereographic hw hG (fun _ => -1) (fun _ => 1)
    (fun x _ => stereographic_mem_box x) hB ε hε
  have htarget : (fun x => w x * G (stereographic x)) = fun x => eval x p * H x := by
    funext x
    rw [hG_eq]
    dsimp only [w]
    field_simp [(denominator_pos x).ne']
  rw [htarget] at hlocal
  have hqw : QuotientIn I w :=
    ⟨p, denominator n ^ k, hp, fun x => by rw [map_pow]; exact pow_pos (denominator_pos x) k,
      by simp [w]⟩
  exact ⟨_, hw.mul ((smooth_eval P).comp smooth_stereographic), hqw.mul (quotient_stereographic P),
    fun x => by rw [← congrFun htarget x]; exact hval x (mem_univ x), hlocal⟩

theorem quotientApproximation : QuotientApproximation := by
  intro n m L p F hc ha hn hp hF hzero hcompact a b ε δ hε hδ
  obtain ⟨H, hH, hsum, hHc⟩ := smoothIdealTuples p hc ha hn hp hF hzero
  let η := min ε δ / ((m : ℝ) + 1)
  have hmin : 0 < min ε δ := lt_min hε hδ
  have hη : 0 < η := div_pos hmin (by positivity)
  have hsmall : (m : ℝ) * η < min ε δ := small_term_error m hmin
  choose g hg hq hv hl using fun i =>
    weightedQuotient (vanishingIdeal L) (p i) (generator_mem hp i)
      (hH i) (hHc hcompact i) a b η hη
  obtain ⟨q, d, hqL, hd, hrepr⟩ :=
    QuotientIn.sum Finset.univ (fun i _ => hq i)
  refine ⟨q, d, hqL, hd, fun x => ?_, ?_⟩
  · rw [← hrepr x, hsum x]
    exact (abs_sum_sub_le _ _ (fun i => (hv i x).le)).trans_lt
      (hsmall.trans_le (min_le_left ..))
  · rw [← funext hrepr, show F = fun x => ∑ i, eval x (p i) * H i x from funext hsum]
    exact sum_c1 (fun i => (hg i).differentiable (by simp))
      (fun i => ((smooth_eval (p i)).mul (hH i)).differentiable (by simp)) hl
      (hsmall.trans_le (min_le_right ..))

end
end JointGeometry.RelativeApprox
