import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LocalInverse
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.FiniteModels
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Lengths
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Sel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ResultI

open Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace LocalUniformity.LocalInverse

noncomputable section

open CubeSpec AtomSpec InvSizeSpec
open FiniteModelsSpec (Model Observable Identification)

private theorem gowers_nonneg (j : ℕ) (hj : 0 < j) (I : ShortInterval)
    (a : IntegerSequence) : 0 ≤ intervalGowers j I a :=
  Real.rpow_nonneg (Box.intervalCube_nonneg I a hj).2 _

private theorem gowers_le_one (j : ℕ) (hj : 0 < j) (I : ShortInterval)
    (a : IntegerSequence) (ha : ∀ n, ‖a n‖ ≤ 1) : intervalGowers j I a ≤ 1 := by
  have hm : ‖intervalCubeMean (j := j) I (fun _ => a)‖ ≤ 1 := by
    unfold intervalCubeMean finiteAverage
    by_cases he : (intervalCubes j I).Nonempty
    · refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
      calc
        _ ≤ Finset.expect (intervalCubes j I) (fun _ => (1 : ℝ)) := by
          apply Finset.expect_le_expect
          intro c _
          rw [cornerProduct, norm_prod]
          exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun ω _ => by
            by_cases h : Even ω.card <;> simpa [conjugateAt, conjugate, h] using ha (position c.1 c.2 ω))
        _ = 1 := Finset.expect_const he _
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  unfold intervalGowers
  rw [← Real.one_rpow ((2 ^ j : ℝ)⁻¹)]
  exact Real.rpow_le_rpow (Box.intervalCube_nonneg I a hj).2 ((Complex.re_le_norm _).trans hm)
    (by positivity)

private theorem gowers_mul (j : ℕ) (hj : 0 < j) (I : ShortInterval)
    (a : IntegerSequence) {t : ℝ} (ht : 0 ≤ t) :
    intervalGowers j I (fun n => (t : ℂ) * a n) = t * intervalGowers j I a := by
  have hp (x : ℤ) (h : Fin j → ℤ) :
      cornerProduct (fun _ => fun n => (t : ℂ) * a n) x h =
        (t : ℂ) ^ (2 ^ j : ℕ) * cornerProduct (fun _ => a) x h := by
    have hc (ω : CubeVertex j) (z : ℂ) :
        conjugateAt ω ((t : ℂ) * z) = (t : ℂ) * conjugateAt ω z := by
      by_cases he : Even ω.card <;> simp [conjugateAt, conjugate, he, ← starRingEnd_apply]
    simp [cornerProduct, hc, Finset.prod_mul_distrib, Fintype.card_finset]
  have hm : intervalCubeMean (j := j) I (fun _ => fun n => (t : ℂ) * a n) =
      (t : ℂ) ^ (2 ^ j : ℕ) * intervalCubeMean (j := j) I (fun _ => a) := by
    simp only [intervalCubeMean, finiteAverage, Finset.expect_eq_sum_div_card, hp,
      ← Finset.mul_sum, mul_div_assoc]
  unfold intervalGowers
  rw [hm, ← Complex.ofReal_pow, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Real.mul_rpow (pow_nonneg ht _) (Box.intervalCube_nonneg I a hj).2]
  congr 1
  convert Real.pow_rpow_inv_natCast ht (n := 2 ^ j) (by positivity) using 2
  push_cast
  rfl

private theorem gowers_congr_window (j : ℕ) {I J : ShortInterval}
    (h : I.integers = J.integers) (a : IntegerSequence) :
    intervalGowers j I a = intervalGowers j J a := by
  have hI : intervalCubes j I = intervalCubes j J := by
    apply Finset.ext
    rintro ⟨x, hs⟩
    rw [Cube.mem_intervalCubes, Cube.mem_intervalCubes, h]
  simp only [intervalGowers, intervalCubeMean, hI]

private theorem gowers_measurable (j : ℕ) (H : ℝ) (a : IntegerSequence) :
    Measurable (fun x : ℝ => intervalGowers j ⟨x, H⟩ a) := by
  let endpoints (x : ℝ) : ℤ × ℤ := (⌊x⌋, ⌊x + H⌋)
  let V (z : ℤ × ℤ) := intervalGowers j ⟨(z.1 : ℝ), ((z.2 - z.1 : ℤ) : ℝ)⟩ a
  have hv : (fun x : ℝ => intervalGowers j ⟨x, H⟩ a) = V ∘ endpoints := by
    funext x
    apply gowers_congr_window
    simp [ShortInterval.integers, endpoints]
  rw [hv]
  exact (measurable_of_countable V).comp
    (Int.measurable_floor.prodMk (Int.measurable_floor.comp (measurable_id.add_const H)))

private abbrev widen {N : NilpotentLieGroup.{0,0}} {k l : ℕ}
    (M : FilteredNilmanifold N k) (hkl : k ≤ l) : FilteredNilmanifold N l :=
  { M with trivial := fun i hi => M.trivial i (hkl.trans_lt hi) }

private abbrev widenBasis {N : NilpotentLieGroup.{0,0}} {k l d : ℕ}
    {M : FilteredNilmanifold N k} (hkl : k ≤ l) (B : AdaptedIntegralBasis M d) :
    AdaptedIntegralBasis (widen M hkl) d :=
  { B with adapted_tail := B.adapted_tail }

private theorem widen_quotientDistance {N : NilpotentLieGroup.{0,0}} {k l d : ℕ}
    {M : FilteredNilmanifold N k} (hkl : k ≤ l) (B : AdaptedIntegralBasis M d)
    (a b : M.Quotient) :
    (widenBasis hkl B).quotientDistance a b = B.quotientDistance a b := by
  have hcost (x y : N.G) (v : List N.G) :
      (widenBasis hkl B).chainCost x v y = B.chainCost x v y := by
    induction v generalizing x with
    | nil => rfl
    | cons z v ih =>
      change (widenBasis hkl B).stepCost x z + (widenBasis hkl B).chainCost z v y =
        B.stepCost x z + B.chainCost z v y
      rw [ih]
      rfl
  have hdist (x y : N.G) :
      (widenBasis hkl B).chainDistance x y = B.chainDistance x y := by
    simp only [AdaptedIntegralBasis.chainDistance, hcost]
  simp only [AdaptedIntegralBasis.quotientDistance, hdist]

private def widenPolynomial {N : NilpotentLieGroup.{0,0}} {k l : ℕ}
    {M : FilteredNilmanifold N k} (hkl : k ≤ l) (p : M.AdaptedPolynomial) :
    (widen M hkl).AdaptedPolynomial where
  coefficient i := if h : i.val < k + 1 then p.coefficient ⟨i.val, h⟩ else 0
  mem_layer i := by
    split
    · rename_i h
      exact p.mem_layer ⟨i.val, h⟩
    · change N.exp 0 ∈ M.layer _
      rw [(ExpDerivative.exponential N).1.1]
      exact (M.layer _).one_mem

private theorem widenPolynomial_eval {N : NilpotentLieGroup.{0,0}} {k l : ℕ}
    {M : FilteredNilmanifold N k} (hkl : k ≤ l) (p : M.AdaptedPolynomial) (t : ℝ) :
    FilteredLieGroup.AdaptedPolynomial.eval (widenPolynomial hkl p) t =
      FilteredLieGroup.AdaptedPolynomial.eval p t := by
  unfold FilteredLieGroup.AdaptedPolynomial.eval
  congr 1
  let a (i : ℕ) := t ^ i • (if h : i < k + 1 then p.coefficient ⟨i, h⟩ else 0)
  calc
    _ = ∑ i ∈ Finset.range (l + 1), a i := Fin.sum_univ_eq_sum_range a (l + 1)
    _ = ∑ i ∈ Finset.range (k + 1), a i := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i _ hi
      dsimp only [a]
      rw [dite_eq_right (fun h => hi (Finset.mem_range.mpr h)), smul_zero]
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [a]
      rw [dite_eq_left i.isLt]

private structure FixedTest (k : ℕ) where
  dim : ℕ
  model : Model.{0,0} k dim
  observable : model.space.Quotient → ℂ
  fixed : IsFixedObservable model.basis observable

private theorem pull_observable {k d : ℕ} {A B : Model.{0,0} k d}
    (E : Identification A B) {K : ℝ} {F : B.space.Quotient → ℂ} (hF : Observable B K F) :
    Observable A K (F ∘ E.quotient) := by
  have hLip (C : ℝ) :
      (∀ x y, ‖(F ∘ E.quotient) x - (F ∘ E.quotient) y‖ ≤
        C * A.basis.quotientDistance x y) ↔
      (∀ x y, ‖F x - F y‖ ≤ C * B.basis.quotientDistance x y) := by
    constructor
    · intro h x y
      obtain ⟨x, rfl⟩ := E.quotient.surjective x
      obtain ⟨y, rfl⟩ := E.quotient.surjective y
      rw [E.quotient_dist]
      exact h x y
    · intro h x y
      simpa only [Function.comp_apply, E.quotient_dist] using h (E.quotient x) (E.quotient y)
  obtain ⟨hunit, ⟨C, hC, h⟩, hbound⟩ := hF
  refine ⟨fun x => hunit _, ⟨C, hC, (hLip C).mpr h⟩, ?_⟩
  unfold AdaptedIntegralBasis.lipschitzNorm at *
  simp_rw [hLip]
  have hr : Set.range (fun x => ‖(F ∘ E.quotient) x‖) = Set.range (fun x => ‖F x‖) :=
    E.quotient.surjective.range_comp (fun x => ‖F x‖)
  rwa [show (⨆ x, ‖(F ∘ E.quotient) x‖) = ⨆ x, ‖F x‖ from congrArg sSup hr]

private theorem fixed_net (k d : ℕ) (hk : 1 ≤ k) (K ζ : ℝ)
    (hK : 2 ≤ K) (hζ : 0 < ζ) (hζ₁ : ζ ≤ 1) :
    ∃ (ι : Type) (_ : Fintype ι) (T : ι → FixedTest k),
      ∀ (e : ℕ), e ≤ d → ∀ (A : Model.{0,0} k e),
        A.basis.structureConstantsHeightAtMost K →
        ∀ (F : A.space.Quotient → ℂ), Observable A K F →
          ∀ p : A.space.AdaptedPolynomial,
            ∃ (i : ι) (q : (T i).model.space.AdaptedPolynomial),
              ∀ n, ‖nilsequence F p n - nilsequence (T i).observable q n‖ ≤ ζ := by
  classical
  obtain ⟨_, hmodels⟩ := FiniteModels.modelCount.{0,0} k
  obtain ⟨m, L, hL, _⟩ := hmodels d K hK
  obtain ⟨_, hnet⟩ := FiniteModels.observableNet.{0,0} k
  choose r G hG hcover _ using fun i : Fin m =>
    hnet d K hK (L i).1 (hL.1 i).1 (L i).2 (hL.1 i).2 ζ hζ hζ₁
  let T (i : Σ i : Fin m, Fin (r i)) : FixedTest k :=
    ⟨(L i.1).1, (L i.1).2, G i.1 i.2, hk, (hG i.1 i.2).2.1, (hG i.1 i.2).1⟩
  refine ⟨_, inferInstance, T, ?_⟩
  intro e he A hA F hF p
  obtain ⟨i, hi, hdata⟩ := hL.2 e he A
    ((FiniteModels.complexityFloor A (by linarith : 0 ≤ K)).2 hA)
  subst e
  obtain ⟨E⟩ := FiniteModels.identification (L i).2 A hdata
  obtain ⟨a, ha⟩ := hcover i (F ∘ E.quotient) (pull_observable E hF)
  let q := E.polynomial.symm p
  refine ⟨⟨i, a⟩, q, fun n => ?_⟩
  have hnil := congrFun (E.nilsequence F q) n
  rw [show E.polynomial q = p from E.polynomial.apply_symm_apply p] at hnil
  rw [hnil]
  exact ha _

private theorem norm_sum_bound (I : ShortInterval) {a : IntegerSequence}
    (h : ∀ n ∈ I.integers, ‖a n‖ ≤ 1) :
    ‖∑ n ∈ I.integers, a n‖ ≤ (I.integers.card : ℝ) :=
  (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum h)

private theorem sum_close (I : ShortInterval) (b a c : IntegerSequence)
    (hb : ∀ n, ‖b n‖ ≤ 1) {ζ : ℝ} (h : ∀ n, ‖a n - c n‖ ≤ ζ) :
    ‖∑ n ∈ I.integers, b n * conjugate (a n)‖ ≤
      ‖∑ n ∈ I.integers, b n * conjugate (c n)‖ + I.integers.card * ζ := by
  have he :
      (∑ n ∈ I.integers, b n * conjugate (a n)) -
        (∑ n ∈ I.integers, b n * conjugate (c n)) =
          ∑ n ∈ I.integers, b n * conjugate (a n - c n) := by
    simp only [← Finset.sum_sub_distrib, conjugate, star_sub, mul_sub]
  rw [add_comm]
  apply sub_le_iff_le_add.mp
  calc
    _ ≤ ‖(∑ n ∈ I.integers, b n * conjugate (a n)) -
          (∑ n ∈ I.integers, b n * conjugate (c n))‖ := norm_sub_norm_le _ _
    _ ≤ _ := by
      rw [he]
      refine (norm_sum_le _ _).trans ?_
      simpa [nsmul_eq_mul] using
        (Finset.sum_le_sum (s := I.integers) fun n _ => show
          ‖b n * conjugate (a n - c n)‖ ≤ ζ from by
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hb n)).trans
            (by change ‖star (a n - c n)‖ ≤ ζ; rw [norm_star]; exact h n))

private theorem lip_norm_nonneg {k e : ℕ} (A : Model.{0,0} k e)
    (F : A.space.Quotient → ℂ) : 0 ≤ A.basis.lipschitzNorm F := by
  unfold AdaptedIntegralBasis.lipschitzNorm
  exact add_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _)
    (Real.sInf_nonneg fun _ h => h.1)

private def FixedTest.corr {k : ℕ} (T : FixedTest k) (b : ArithmeticSequence) (x H : ℝ) : ℝ :=
  localCorrelation (conjugateObservable T.observable) b x H

private theorem FixedTest.corr_nonneg {k : ℕ} (T : FixedTest k)
    (b : ArithmeticSequence) (x H : ℝ) : 0 ≤ T.corr b x H :=
  Real.iSup_nonneg (fun _ => norm_nonneg _)

private theorem fixed_detection (j : ℕ) (hj : 2 ≤ j)
    (δ : ℝ) (hδ : 0 < δ) (hδ₂ : δ < 1 / 2) :
    ∃ (η H₀ : ℝ) (_ : 0 < η) (ι : Type) (_ : Fintype ι) (T : ι → FixedTest (j - 1)),
      ∀ (b : ArithmeticSequence), OneBounded b → ∀ (x H : ℝ), H₀ ≤ H →
        δ ≤ intervalGowers j ⟨x, H⟩ (zeroExtend b) →
          ∃ i, η * H ≤ (T i).corr b x H := by
  obtain ⟨C, hC⟩ := ResultI.inverse_on_interval hj
  let A := inverseParameter δ
  let P := power A C
  let η := Real.exp (-P)
  have hA : 0 ≤ A := by
    dsimp [A, inverseParameter]
    have h : 1 ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by linarith)
    linarith [Real.log_nonneg h]
  have hP : 0 ≤ P := pow_nonneg hA _
  have hη : 0 < η := Real.exp_pos _
  have hη₁ : η ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hP)
  let D : ℕ := ⌈P⌉₊
  let K := 2 + Real.exp P
  obtain ⟨ι, hι, T, hT⟩ := fixed_net (j - 1) D (by omega) K (η / 2)
    (by dsimp [K]; linarith [Real.exp_pos P]) (by positivity) (by linarith)
  refine ⟨η / 4, Real.exp P + 2, by positivity, ι, hι, T, ?_⟩
  intro b hb x H hH hu
  let I : ShortInterval := ⟨x, H⟩
  let N := I.integers.card
  have hH₂ : 2 ≤ H := by linarith [Real.exp_pos P]
  have hclose := (abs_lt.mp (Lengths.interval_card I (by change 0 ≤ H; linarith))).1
  change -1 < (N : ℝ) - H at hclose
  have hN : 0 < (N : ℝ) := by linarith
  have hlong : LongEnough A C N := ⟨by exact_mod_cast hN,
    (Real.le_log_iff_exp_le hN).mpr (by linarith)⟩
  have hbz (n : ℤ) : ‖zeroExtend b n‖ ≤ 1 := by
    unfold zeroExtend
    split
    · exact hb _ (Int.pos_iff_toNat_pos.mp ‹0 < n›)
    · simp
  obtain ⟨a, ha, hcorr⟩ := hC δ hδ hδ₂ I hlong (zeroExtend b)
    (fun n _ => hbz n) hu
  obtain ⟨G, k, hk, M, d, B, F, R, hR, hd, hheight, hlog, hLip, hunit, p, rfl⟩ := ha
  let W : Model.{0,0} (j - 1) d := ⟨G, widen M hk, widenBasis hk B⟩
  have hD : d ≤ D := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact (hd.trans_eq (Real.rpow_natCast A C)).trans (Nat.le_ceil P)
  have hLip0 : 0 ≤ B.lipschitzNorm F :=
    lip_norm_nonneg (⟨G, M, B⟩ : Model.{0,0} k d) F
  have hsize : 2 + R + B.lipschitzNorm F ≤ Real.exp P :=
    (Real.log_le_iff_le_exp (by linarith)).mp (hlog.trans_eq (Real.rpow_natCast A C))
  have hheight' : W.basis.structureConstantsHeightAtMost K := by
    intro i i' l
    obtain ⟨q, hq, hr⟩ := hheight i i' l
    exact ⟨q, hq, hr.trans (by dsimp [K]; linarith)⟩
  have hFW : Observable W K F := by
    have hL : B.lipschitzNorm F ≤ K := by dsimp [K]; linarith
    obtain ⟨L, hL₀, hL'⟩ := hLip
    refine ⟨hunit, ⟨L, hL₀, ?_⟩, ?_⟩
    · intro x y
      change ‖F x - F y‖ ≤ L * (widenBasis hk B).quotientDistance x y
      rw [widen_quotientDistance]
      exact hL' x y
    · change (widenBasis hk B).lipschitzNorm F ≤ K
      simpa only [AdaptedIntegralBasis.lipschitzNorm, widen_quotientDistance] using hL
  obtain ⟨i, q, hnear⟩ := hT d hD W hheight' F hFW (widenPolynomial hk p)
  have hnear' n : ‖ControlledSpec.orbit F p n - nilsequence (T i).observable q n‖ ≤ η / 2 := by
    have heq : nilsequence (M := W.space) F (widenPolynomial hk p) n =
        ControlledSpec.orbit F p n := by
      unfold nilsequence ControlledSpec.orbit
      exact congrArg (fun z : G.G => F (QuotientGroup.mk z)) (widenPolynomial_eval hk p n)
    rw [← heq]
    exact hnear n
  have hdrop := sum_close I (zeroExtend b) _ _ hbz hnear'
  have hraw := hcorr
  rw [finiteAverage, Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast] at hraw
  have hsum := (le_div_iff₀ hN).mp hraw
  have hout :
      ‖∑ n ∈ I.integers, zeroExtend b n * conjugate (nilsequence (T i).observable q n)‖ ≤
        (T i).corr b x H := by
    unfold FixedTest.corr localCorrelation
    apply le_ciSup _ q
    refine ⟨(N : ℝ), ?_⟩
    rintro _ ⟨v, rfl⟩
    apply norm_sum_bound
    intro n _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hbz n)).trans
      (by simpa [conjugateObservable, nilsequence, conjugate] using ((T i).fixed.2.2
        (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval v (n : ℝ)))))
  refine ⟨i, ?_⟩
  have hhalf : H / 2 ≤ (N : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hhalf hη.le
  change η * (N : ℝ) ≤ _ at hsum
  change _ ≤ _ + (N : ℝ) * (η / 2) at hdrop
  nlinarith

private theorem zeroExtend_mul (t : ℝ) (b : ArithmeticSequence) (n : ℤ) :
    zeroExtend (fun m => (t : ℂ) * b m) n = (t : ℂ) * zeroExtend b n := by
  by_cases hn : 0 < n <;> simp [zeroExtend, hn]

private theorem localUniformity_mul {k : ℕ} {N : NilpotentLieGroup.{0,0}}
    {M : FilteredNilmanifold N k} (F : M.Quotient → ℂ)
    (b : ArithmeticSequence) (X H : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    localUniformity F (fun m => (t : ℂ) * b m) X H = t * localUniformity F b X H := by
  unfold localUniformity localCorrelation
  simp_rw [zeroExtend_mul, mul_assoc, ← Finset.mul_sum, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, ← Real.mul_iSup_of_nonneg ht]
  exact integral_const_mul _ _

/-- Above the threshold, the sum of the fixed correlations bounds the
normalized Gowers norm pointwise after rescaling. Integrate this estimate
to obtain the finite family bound on the mean. -/
private theorem mean_bound {j : ℕ} (hj : 0 < j) {ι : Type} [Fintype ι]
    (T : ι → FixedTest (j - 1)) (b : ArithmeticSequence) (hb : OneBounded b)
    {X H δ η : ℝ} (hH : 0 < H) (hHX : H ≤ X) (hδ : 0 < δ) (hη : 0 < η)
    (hdetect : ∀ x, δ ≤ intervalGowers j ⟨x, H⟩ (zeroExtend b) →
      ∃ i, η * H ≤ (T i).corr b x H) :
    (∫ x in Icc X (2 * X), intervalGowers j ⟨x, H⟩ (zeroExtend b)) / X ≤
      δ + η⁻¹ * ∑ i, localUniformity (conjugateObservable (T i).observable) b X H / (X * H) := by
  have hX : 0 < X := hH.trans_le hHX
  have hbz (n : ℤ) : ‖zeroExtend b n‖ ≤ 1 := by
    unfold zeroExtend
    split
    · exact hb _ (Int.pos_iff_toNat_pos.mp ‹0 < n›)
    · simp
  let U (x : ℝ) := intervalGowers j ⟨x, H⟩ (zeroExtend b)
  let V (i : ι) (x : ℝ) := (T i).corr b x H
  let μ := volume.restrict (Icc X (2 * X))
  have hiU : Integrable U μ := by
    apply IntegrableOn.of_bound (C := 1) measure_Icc_lt_top
      (gowers_measurable j H (zeroExtend b)).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_of_nonneg (gowers_nonneg j hj _ _)]
      exact gowers_le_one j hj _ _ hbz)
  have hiV (i : ι) : Integrable (V i) μ :=
    (Sel.localCorrelation (T i).model.basis _ (Atoms.conjugateFixedObservable
      (T i).model.basis _ (T i).fixed) b hb).2 X H hH hHX
  let c : ℝ := (η * H)⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have pointwise (x : ℝ) : U x ≤ δ + c * ∑ i, V i x := by
    have hV (i : ι) : 0 ≤ V i x := (T i).corr_nonneg b x H
    by_cases hu : δ ≤ U x
    · obtain ⟨i, hi⟩ := hdetect x hu
      have hs := hi.trans (Finset.single_le_sum (fun i _ => hV i) (Finset.mem_univ i))
      have h₁ : 1 ≤ c * ∑ i, V i x := by
        dsimp [c]
        rw [← div_eq_inv_mul]
        exact (le_div_iff₀ (mul_pos hη hH)).mpr (by simpa using hs)
      linarith [gowers_le_one j hj ⟨x, H⟩ (zeroExtend b) hbz]
    · have : 0 ≤ c * ∑ i, V i x := mul_nonneg hc (Finset.sum_nonneg fun i _ => hV i)
      linarith
  have : IsFiniteMeasure μ := ⟨by
    dsimp [μ]
    rw [Measure.restrict_apply_univ]
    exact measure_Icc_lt_top⟩
  have hiS : Integrable (fun x => ∑ i, V i x) μ :=
    integrable_finsetSum Finset.univ (fun i _ => hiV i)
  have hiC : Integrable (fun _ : ℝ => δ) μ := integrable_const _
  have hcmp := integral_mono hiU (hiC.add (hiS.const_mul c)) pointwise
  change (∫ x, U x ∂μ) ≤ (∫ x, (δ + c * ∑ i, V i x) ∂μ) at hcmp
  rw [integral_add hiC (hiS.const_mul c), integral_const_mul,
    integral_finsetSum _ (fun i _ => hiV i), integral_const] at hcmp
  have hvol : μ.real univ = X := by
    dsimp [μ, Measure.real]
    rw [Measure.restrict_apply_univ]
    change volume.real (Icc X (2 * X)) = X
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  rw [hvol, smul_eq_mul] at hcmp
  apply (div_le_iff₀ hX).mpr
  refine hcmp.trans_eq ?_
  simp_rw [localUniformity, ← Finset.sum_div]
  change X * δ + c * ∑ i, (∫ x, V i x ∂μ) =
    (δ + η⁻¹ * ((∑ i, ∫ x, V i x ∂μ) / (X * H))) * X
  dsimp [c]
  field_simp [hX.ne', hH.ne', hη.ne']

set_option maxHeartbeats 700000 in
/-- Fixed-test vanishing implies mean local Gowers vanishing. -/
theorem meanGowers : LocalInverseSpec.meanGowersStatement := by
  intro j hj b X H hb _ hH had htest
  let t : ℝ := 1 / 3
  let f (m : ℕ) (n : ℕ) := (t : ℂ) * b m n
  have ht : 0 ≤ t := by norm_num [t]
  have hf (m : ℕ) : OneBounded (f m) := by
    intro n hn
    dsimp [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    dsimp [t]
    linarith [hb m n hn]
  have hscale m x :
      intervalGowers j ⟨x, H m⟩ (zeroExtend (f m)) =
        t * intervalGowers j ⟨x, H m⟩ (zeroExtend (b m)) := by
    rw [show zeroExtend (f m) = fun n => (t : ℂ) * zeroExtend (b m) n from
      funext (zeroExtend_mul t (b m))]
    exact gowers_mul j (by omega) _ _ ht
  have hlim : Tendsto (fun m => (∫ x in Icc (X m) (2 * X m),
      intervalGowers j ⟨x, H m⟩ (zeroExtend (f m))) / X m) atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      filter_upwards [had] with m hm
      have hn : 0 ≤ (∫ x in Icc (X m) (2 * X m),
          intervalGowers j ⟨x, H m⟩ (zeroExtend (f m))) / X m :=
        div_nonneg (integral_nonneg (fun x => gowers_nonneg j (by omega) _ _))
          (hm.1.le.trans hm.2)
      exact ha.trans_le hn
    · intro ε hε
      let δ : ℝ := min (ε / 2) (1 / 4)
      have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
      have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
      have hδ₂ : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
      obtain ⟨η, H₀, hη, ι, hι, T, hT⟩ := fixed_detection j hj δ hδ hδ₂
      let _ : Fintype ι := hι
      let W (i : ι) (m : ℕ) :=
        localUniformity (conjugateObservable (T i).observable) (f m) (X m) (H m) /
          (X m * H m)
      have hW (i : ι) : Tendsto (W i) atTop (𝓝 0) := by
        have h := htest (j - 1) le_rfl (T i).model.group (T i).model.space
          (T i).dim (T i).model.basis _
          (Atoms.conjugateFixedObservable (T i).model.basis _ (T i).fixed)
        simpa only [W, f, localUniformity_mul _ _ _ _ ht, mul_div_assoc, mul_zero] using
          tendsto_const_nhds.mul h
      have hWS : Tendsto (fun m => ∑ i, W i m) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ (fun i _ => hW i)
      have hR : Tendsto (fun m => δ + η⁻¹ * ∑ i, W i m) atTop (𝓝 δ) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hWS)
      filter_upwards [had, (tendsto_atTop.1 hH) H₀, (tendsto_order.1 hR).2 ε hδε]
        with m hm hmH hmε
      exact (mean_bound (by omega) T (f m) (hf m) hm.1 hm.2 hδ hη
        (fun x hx => hT (f m) (hf m) x (H m) hmH hx)).trans_lt hmε
  have heq m :
      (∫ x in Icc (X m) (2 * X m), intervalGowers j ⟨x, H m⟩ (zeroExtend (b m))) / X m =
      3 * ((∫ x in Icc (X m) (2 * X m), intervalGowers j ⟨x, H m⟩ (zeroExtend (f m))) / X m) := by
    simp_rw [hscale, integral_const_mul, ← mul_div_assoc]
    ring
  simp_rw [heq]
  simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul hlim

end

end LocalUniformity.LocalInverse
