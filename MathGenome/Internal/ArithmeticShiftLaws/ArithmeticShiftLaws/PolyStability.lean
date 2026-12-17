import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PolyStability
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeParts
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Normalization
open scoped BigOperators InnerProductSpace
open Finset

namespace ArithmeticShiftLaws.PolyStability

open CoreSpec PrimePartsSpec BalancedColour.Specs BandDetectionSpec BinExperimentSpec
  MaxDetScaleSpec NormalizeDataSpec WideAnnulusSpec PolyStabilitySpec NormalizationSpec

noncomputable section

private lemma replacement_additive {m y : ℕ} (A : ℕ → Row m) :
    IsAdditive (replaceLargePowers y A) ∧
      ∀ p k : ℕ, p.Prime → 0 < k →
        replaceLargePowers y A (p ^ k) = if p ≤ y then A (p ^ k) else k • A p := by
  obtain ⟨_, hadd, hpow⟩ := primePowerSum_spec ∅
    (fun p k => if p ≤ y then A (p ^ k) else k • A p)
  exact ⟨hadd, fun p k hp hk => hpow p k hp (notMem_empty p) hk⟩

private lemma squareTail (y N : ℕ) (hy : 0 < y) :
    ∑ p ∈ Ioc y N, 1 / (p : ℝ) ^ 2 ≤ 1 / (y : ℝ) := by
  have telescope (K : ℕ) :
      ∑ i ∈ range K, 1 / ((y : ℝ) + i + 1) ^ 2 ≤
        1 / (y : ℝ) - 1 / ((y : ℝ) + K) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, Nat.cast_succ, ← add_assoc]
      have hpos : (0 : ℝ) < (y : ℝ) + K := by positivity
      have hstep (x : ℝ) (hx : 0 < x) :
          1 / (x + 1) ^ 2 ≤ 1 / x - 1 / (x + 1) := by
        have hx' : 0 < x + 1 := by positivity
        field_simp
        nlinarith
      linarith [hstep _ hpos]
  have heq : Ioc y N = Ico (y + 1) (N + 1) := by ext i; simp only [mem_Ioc, mem_Ico]; omega
  rw [heq, sum_Ico_eq_sum_range]
  simpa only [Nat.add_sub_add_right, Nat.cast_add, Nat.cast_one, add_right_comm] using
    (telescope (N - y)).trans (sub_le_self _ (by positivity))

private lemma replacement_bound {m y N : ℕ} (A : ℕ → Row m) (hA : IsAdditive A)
    (hy : 0 < y) :
    (((Icc 1 N).filter fun n => replaceLargePowers y A n ≠ A n).card : ℝ) ≤
      (1 / (y : ℝ)) * N := by
  classical
  let label (p k : ℕ) := A (p ^ k)
  have hone : A 1 = 0 := by
    have h : A 1 = A 1 + A 1 := by simpa using hA 1 1 (by decide) (by decide) (by decide)
    apply add_left_cancel (a := A 1)
    simpa only [add_zero] using h.symm
  have hexp (n : ℕ) (hn : 0 < n) : A n = primePowerSum ∅ label n :=
    primePowerSum_unique ∅ label A hone (fun i j hi hj _ _ hij => hA i j hi hj hij)
      (fun _ _ _ _ _ => rfl) n hn (fun p hp => False.elim (notMem_empty p hp))
  let multiples (p : ℕ) := (Icc 1 N).filter fun n => p ^ 2 ∣ n
  have hsub : (Icc 1 N).filter (fun n => replaceLargePowers y A n ≠ A n) ⊆
      (Ioc y N).biUnion multiples := by
    intro n hn
    by_contra h
    obtain ⟨hnI, hne⟩ := mem_filter.mp hn
    have hnpos : 0 < n := (mem_Icc.mp hnI).1
    apply hne
    rw [hexp n hnpos]
    unfold replaceLargePowers primePowerSum
    apply sum_congr rfl
    intro p hp
    have hpF := (mem_filter.mp hp).1
    have hpP := Nat.prime_of_mem_primeFactors hpF
    dsimp only
    split_ifs with hpy
    · rfl
    · have hlt : primeExponent p n < 2 := by
        by_contra! hk
        apply h
        exact mem_biUnion.mpr ⟨p, mem_Ioc.mpr
          ⟨lt_of_not_ge hpy, (Nat.le_of_mem_primeFactors hpF).trans (mem_Icc.mp hnI).2⟩,
          mem_filter.mpr ⟨hnI, (hpP.pow_dvd_iff_le_factorization hnpos.ne').mpr hk⟩⟩
      have hk : primeExponent p n = 1 := by
        have hle : 1 ≤ primeExponent p n :=
          (hpP.pow_dvd_iff_le_factorization hnpos.ne').mp (by simpa using Nat.dvd_of_mem_primeFactors hpF)
        omega
      simp [hk, label]
  calc
    _ ≤ ∑ p ∈ Ioc y N, ((multiples p).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ p ∈ Ioc y N, (1 / (p : ℝ) ^ 2) * N := by
      apply sum_le_sum
      intro p _
      have hI : Icc 1 N = Ioc 0 N := by ext n; simp only [mem_Icc, mem_Ioc]; omega
      simp only [multiples, hI, Nat.Ioc_filter_dvd_card_eq_div]
      rw [one_div, inv_mul_eq_div, ← Nat.cast_pow]
      exact Nat.cast_div_le
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (squareTail y N hy) (by positivity)

private lemma initial_mass (N y : ℕ) :
    bandMass (N.primesLE.filter (· ≤ y)) ≤ (y : ℝ) := by
  let S := N.primesLE.filter (· ≤ y)
  have hsub : S ⊆ Icc 1 y := by
    intro p hp
    obtain ⟨hpN, hpy⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hpN).2.pos, hpy⟩
  calc
    bandMass S ≤ ∑ _ ∈ S, (1 : ℝ) := by
      apply sum_le_sum
      intro p hp
      exact div_le_one_of_le₀ (by exact_mod_cast (mem_Icc.mp (hsub hp)).1) (by positivity)
    _ ≤ y := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (card_le_card hsub).trans (by simp)

private lemma retained_contribution {N y m : ℕ} {α : ℝ} {E : Finset ℕ}
    (hE : E ⊆ N.primesLE) (hy : N.primesLE.filter (· ≤ y) ⊆ E)
    (hlarge : ∀ p ∈ N.primesLE, (N : ℝ) ^ α < p → p ∈ E)
    (A : ℕ → Row m) {n : ℕ} (hn : n ∈ Icc 1 N) :
    replaceLargePowers y A n =
      primeContribution (primePool N α E) A n + replaceLargePowers y A (primePart E n) := by
  classical
  let P := primePool N α E
  have hprime : IsPrimeSet E := fun p hp => (Nat.mem_primesLE.mp (hE hp)).2
  obtain ⟨hr, hv, hsupp, havoid, hcop, hmul⟩ :=
    primeParts_spec E n hprime (mem_Icc.mp hn).1
  let v := primeFreePart E n
  let r := primePart E n
  have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
  have hpv (p : ℕ) : p ∈ v.primeFactors ↔ p ∈ n.primeFactors ∧ p ∉ E := by
    rw [Nat.mem_primeFactors_of_ne_zero (show v ≠ 0 from hv.ne'),
      Nat.mem_primeFactors_of_ne_zero hn0]
    constructor
    · rintro ⟨hp, hpd⟩
      exact ⟨⟨hp, hpd.trans (hmul ▸ dvd_mul_left v r)⟩, fun he => havoid p he hpd⟩
    · rintro ⟨⟨hp, hpd⟩, hpe⟩
      rw [← hmul] at hpd
      exact ⟨hp, (hp.dvd_mul.mp hpd).resolve_left (fun h => hpe (hsupp p hp h))⟩
  have hpool (p : ℕ) (hp : p ∈ n.primeFactors) : p ∈ P ↔ p ∉ E := by
    have hpN := Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp hn).2, Nat.prime_of_mem_primeFactors hp⟩
    simp only [P, primePool, mem_filter, mem_range, Nat.lt_succ_iff]
    constructor
    · exact fun h => h.2.2
    · intro h
      have hle : (p : ℝ) ≤ (N : ℝ) ^ α := le_of_not_gt fun hh => h (hlarge p hpN hh)
      exact ⟨Nat.le_floor hle, Nat.prime_of_mem_primeFactors hp, h⟩
  have hfilter : v.primeFactors = P.filter (· ∈ n.primeFactors) := by
    ext p
    rw [hpv, mem_filter]
    exact ⟨fun h => ⟨(hpool p h.1).mpr h.2, h.1⟩, fun h => ⟨h.2, (hpool p h.2).mp h.1⟩⟩
  have hv_eq : replaceLargePowers y A v = primeContribution P A n := by
    change replaceLargePowers y A v = ∑ p ∈ P, primeExponent p n • A p
    simp only [replaceLargePowers, PrimePartsSpec.primePowerSum, notMem_empty,
      not_false_eq_true, filter_true]
    rw [← sum_filter_add_sum_filter_not P (· ∈ n.primeFactors)]
    rw [← hfilter]
    have hz : ∑ p ∈ P.filter (· ∉ n.primeFactors), primeExponent p n • A p = 0 := by
      apply sum_eq_zero
      intro p hp
      have hp0 : primeExponent p n = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using (mem_filter.mp hp).2)
      simp [hp0]
    rw [hz, add_zero]
    apply sum_congr rfl
    intro p hp
    obtain ⟨hpn, hpe⟩ := (hpv p).mp hp
    have hpy : ¬ p ≤ y := fun h => hpe (hy (mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hpn).trans (mem_Icc.mp hn).2,
        Nat.prime_of_mem_primeFactors hpn⟩, h⟩))
    have hpr : primeExponent p r = 0 := by
      apply Finsupp.notMem_support_iff.mp
      rw [Nat.support_factorization]
      exact fun h => hpe (hsupp p (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h))
    have hk : primeExponent p n = primeExponent p v := by
      change n.factorization p = v.factorization p
      rw [← hmul, Nat.factorization_mul hr.ne' hv.ne', Finsupp.add_apply]
      change primeExponent p r + primeExponent p v = primeExponent p v
      rw [hpr, zero_add]
    simp only [ite_eq_right hpy, hk]
  have hadd := (replacement_additive (y := y) A).1 r v hr hv hcop
  rw [hmul, hv_eq, add_comm] at hadd
  exact hadd

private def padLinear (m : ℕ) : Row m →ₗ[ℝ] Row (m + 1) where
  toFun := pad
  map_add' x y := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [pad]
  map_smul' c x := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [pad]

private def unpadLinear (m : ℕ) : Row (m + 1) →ₗ[ℝ] Row m where
  toFun := unpad
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma unpad_pad {m : ℕ} (x : Row m) : unpadLinear m (padLinear m x) = x := by
  ext i
  change Fin.lastCases 0 (fun j => x j) i.castSucc = x i
  simp

private lemma inverse_coordinates {m d : ℕ} {P : Finset ℕ} {a : ℕ → Row m}
    (coords : Coordinates P (fun p => pad (a p)) d) (B : Matrix (Fin d) (Fin d) ℝ)
    (hB : B.det ≠ 0) :
    ∃ J : Row d →ₗ[ℝ] Row m, Function.Injective J ∧
      LinearMap.range J = Submodule.span ℝ (Set.range fun p : P => a p.val) ∧
      ∀ v, J (matrixMul B v) = unpad (coords.inclusion v) := by
  let L := (unpadLinear m).comp coords.inclusion
  let F : Row d →ₗ[ℝ] Row d := B.toLpLin 2 2
  let G : Row d →ₗ[ℝ] Row d := (B⁻¹).toLpLin 2 2
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have hGF : G.comp F = LinearMap.id := by
    change (B⁻¹).toLpLin 2 2 ∘ₗ B.toLpLin 2 2 = _
    rw [← Matrix.toLpLin_mul_same, B.nonsing_inv_mul hu, Matrix.toLpLin_one]
  have hFG : F.comp G = LinearMap.id := by
    change B.toLpLin 2 2 ∘ₗ (B⁻¹).toLpLin 2 2 = _
    rw [← Matrix.toLpLin_mul_same, B.mul_nonsing_inv hu, Matrix.toLpLin_one]
  have hleft : Function.LeftInverse G F := fun x => DFunLike.congr_fun hGF x
  have hright : Function.RightInverse G F := fun x => DFunLike.congr_fun hFG x
  have hsub : LinearMap.range coords.inclusion ≤ LinearMap.range (padLinear m) := by
    rw [coords.range_eq, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact ⟨a p, rfl⟩
  have hrestore (v : Row d) : padLinear m (L v) = coords.inclusion v := by
    obtain ⟨x, hx⟩ := hsub (LinearMap.mem_range_self coords.inclusion v)
    change padLinear m (unpadLinear m (coords.inclusion v)) = _
    rw [← hx, unpad_pad]
  have hL : Function.Injective L := fun x y h =>
    coords.injective ((hrestore x).symm.trans ((congrArg (padLinear m) h).trans (hrestore y)))
  refine ⟨L.comp G, hL.comp hright.injective, ?_, fun v => ?_⟩
  · rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hleft.surjective, Submodule.map_top,
      LinearMap.range_comp, coords.range_eq, Submodule.map_span]
    congr 1
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun p => unpad_pad (a p))
  · change L (G (F v)) = _
    rw [hleft v]
    rfl

private lemma sum_inclusion {d m : ℕ} {P : Finset ℕ} {a : ℕ → Row m}
    (coords : Coordinates P (fun p => pad (a p)) d) (n : ℕ) :
    unpad (coords.inclusion (primeContribution P coords.labels n)) =
      primeContribution P a n := by
  change ((unpadLinear m).comp coords.inclusion) (∑ p ∈ P, primeExponent p n • coords.labels p) = _
  rw [map_sum]
  apply sum_congr rfl
  intro p hp
  rw [map_nsmul, LinearMap.comp_apply, coords.label_eq p hp]
  change primeExponent p n • unpadLinear m (padLinear m (a p)) = _
  rw [unpad_pad]

private lemma row_sum_basis {d : ℕ} (v : Row d) :
    ∑ j : Fin d, v j • (EuclideanSpace.basisFun (Fin d) ℝ) j = v := by
  simpa using ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.sum_repr v)

open MvPolynomial in
private lemma affine_polynomial {m d : ℕ} (J : Row d →ₗ[ℝ] Row m) (b : Row m)
    (c : ℂ) (p : WideAnnulusSpec.Polynomial m) :
    ∃ q : WideAnnulusSpec.Polynomial d, q.totalDegree ≤ p.totalDegree ∧
      ∀ v, evaluate q v = c * evaluate p (J v + b) := by
  classical
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let g (i : Fin m) : WideAnnulusSpec.Polynomial d :=
    C (b i : ℂ) + ∑ j : Fin d, C (J (e j) i : ℂ) * X j
  let H := eval₂Hom C g
  have hg (i : Fin m) : (g i).totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul _ _).trans (by simp)
  refine ⟨C c * H p, (totalDegree_mul _ _).trans ?_, fun v => ?_⟩
  · rw [totalDegree_C, zero_add]
    change (eval₂Hom C g p).totalDegree ≤ p.totalDegree
    conv_lhs => rw [p.as_sum, map_sum]
    apply totalDegree_finsetSum_le
    intro s hs
    rw [eval₂Hom_monomial]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finsupp.prod]
    exact (totalDegree_finsetProd _ _).trans
      ((sum_le_sum fun j _ => (totalDegree_pow _ _).trans
          (by simpa using Nat.mul_le_mul_left (s j) (hg j))).trans (le_totalDegree hs))
  · have hj : J v = ∑ j : Fin d, v j • J (e j) := by
      conv_lhs => rw [← row_sum_basis v, map_sum]
      simp only [map_smul, e]
    have hcoord (i : Fin m) : (g i).eval (fun j => (v j : ℂ)) = ((J v + b) i : ℂ) := by
      have hi := congrArg (fun x : Row m => x i) hj
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at hi
      simp [g, hi, Complex.ofReal_sum, mul_comm, add_comm]
    let E := MvPolynomial.eval (fun j => (v j : ℂ))
    change E (C c * H p) = c * evaluate p (J v + b)
    rw [map_mul, show E (C c) = c from eval_C c]
    change c * E (eval₂ C g p) = _
    rw [← eval_assoc g]
    change c * MvPolynomial.eval (fun i => E (g i)) p = _
    rw [show (fun i => E (g i)) = (fun i => ((J v + b) i : ℂ)) from funext hcoord]
    rfl

private lemma eval_contDiff {d : ℕ} (p : WideAnnulusSpec.Polynomial d) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (evaluate p) := by
  let L (i : Fin d) : Row d →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d => ℝ) i)
  exact (AnalyticOnNhd.eval_continuousLinearMap' L p).contDiff

private lemma real_line_derivative (j : ℕ) (p : Polynomial ℂ) :
    iteratedDeriv j (fun t : ℝ => p.eval (t : ℂ)) =
      fun t : ℝ => (Polynomial.derivative^[j] p).eval (t : ℂ) := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    have hd : deriv (fun t : ℝ => p.eval (t : ℂ)) =
        fun t : ℝ => p.derivative.eval (t : ℂ) :=
      funext fun t => ((p.hasDerivAt (t : ℂ)).comp_ofReal).deriv
    rw [iteratedDeriv_succ', hd, ih, Function.iterate_succ_apply]

open MvPolynomial in
private lemma line_polynomial {d : ℕ} (p : WideAnnulusSpec.Polynomial d) (x u : Row d) :
    ∃ L : Polynomial ℂ, L.natDegree ≤ p.totalDegree ∧
      ∀ t : ℝ, L.eval (t : ℂ) = evaluate p (x + t • u) := by
  let g (i : Fin d) : Polynomial ℂ :=
    Polynomial.C (x i : ℂ) + Polynomial.C (u i : ℂ) * Polynomial.X
  let L := eval₂Hom Polynomial.C g p
  refine ⟨L, ?_, fun t => ?_⟩
  · have hg (i : Fin d) : (g i).natDegree ≤ 1 := by
      unfold g
      exact Polynomial.natDegree_add_le_of_degree_le (by simp)
        (by simpa using Polynomial.natDegree_C_mul_X_pow_le (u i : ℂ) 1)
    change (eval₂Hom Polynomial.C g p).natDegree ≤ p.totalDegree
    conv_lhs => rw [p.as_sum, map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro s hs
    rw [eval₂Hom_monomial]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Finsupp.prod]
    exact (Polynomial.natDegree_prod_le _ _).trans
      ((sum_le_sum fun i _ => Polynomial.natDegree_pow_le_of_le (s i) (hg i)).trans
        (by simpa only [Finsupp.sum, mul_one] using le_totalDegree hs))
  · change Polynomial.evalRingHom (t : ℂ) (eval₂Hom Polynomial.C g p) = _
    rw [coe_eval₂Hom, eval₂_comp_left]
    have hC : (Polynomial.evalRingHom (t : ℂ)).comp Polynomial.C = RingHom.id ℂ := by ext z; simp
    rw [hC]
    have he (i : Fin d) : (Polynomial.evalRingHom (t : ℂ) ∘ g) i =
        ((x + t • u) i : ℂ) := by
      change (Polynomial.C (x i : ℂ) + Polynomial.C (u i : ℂ) * Polynomial.X).eval
        (t : ℂ) = _
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
      ring
    rw [show (Polynomial.evalRingHom (t : ℂ) ∘ g) = _ from funext he]
    rfl

private lemma polynomial_increment {d D : ℕ} (p : WideAnnulusSpec.Polynomial d)
    (hp : p.totalDegree ≤ D) (x u : Row d) :
    evaluate p (x + u) - evaluate p x =
      ∑ j ∈ Icc 1 D, (j.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ j (evaluate p) x (fun _ => u) := by
  obtain ⟨L, hL, heval⟩ := line_polynomial p x u
  let S : ℝ →L[ℝ] Row d := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  have hline : (fun t : ℝ => L.eval (t : ℂ)) = (fun v => evaluate p (v + x)) ∘ S := by
    funext t
    simpa [S, Function.comp_def, add_comm] using heval t
  have hcd : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun v => evaluate p (v + x)) :=
    (eval_contDiff p).comp (contDiff_id.add contDiff_const)
  have hcoef (j : ℕ) :
      L.coeff j = (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j (evaluate p) x (fun _ => u) := by
    have hder := congrFun (real_line_derivative j L) (0 : ℝ)
    rw [hline] at hder
    simp only [iteratedDeriv, S.iteratedFDeriv_comp_right hcd 0 (by simp),
      ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero,
      iteratedFDeriv_comp_add_right, zero_add, Complex.ofReal_zero, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self] at hder
    have hder' : iteratedFDeriv ℝ j (evaluate p) x (fun _ => u) =
        (j.factorial : ℝ) • L.coeff j := by
      simpa [S, Complex.real_smul, smul_eq_mul, mul_comm] using hder
    rw [hder', smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have heval1 := L.eval_eq_sum_range' (n := D + 1) (by omega) (1 : ℂ)
  have hsplit : range (D + 1) = insert 0 (Icc 1 D) := by
    ext j
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [hsplit, sum_insert (by simp)] at heval1
  have h1 : L.eval 1 = evaluate p (x + u) := by simpa using heval 1
  have h0 : L.coeff 0 = evaluate p x := by simpa [← Polynomial.coeff_zero_eq_eval_zero] using heval 0
  simp only [one_pow, mul_one] at heval1
  rw [← h1, heval1, ← h0, add_sub_cancel_left]
  exact sum_congr rfl fun j _ => hcoef j

private lemma relative_increment {d D : ℕ} (p : WideAnnulusSpec.Polynomial d)
    (hp : p.totalDegree ≤ D) (x u : Row d) {ρ : ℝ} (hρ : 0 < ρ) (hu : ‖u‖ ≤ ρ)
    (hx : ∑ j ∈ Icc 1 D, ρ ^ j * ‖iteratedFDeriv ℝ j (evaluate p) x‖ ≤ ‖evaluate p x‖) :
    ‖evaluate p (x + u) - evaluate p x‖ ≤ (‖u‖ / ρ) * ‖evaluate p x‖ := by
  let a := ‖u‖ / ρ
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a ≤ 1 := (div_le_one hρ).2 hu
  rw [polynomial_increment p hp]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Icc 1 D, a * (ρ ^ j * ‖iteratedFDeriv ℝ j (evaluate p) x‖) := by
      apply sum_le_sum
      intro j hj
      let F := iteratedFDeriv ℝ j (evaluate p) x
      have hbound : ‖F (fun _ => u)‖ ≤ ‖F‖ * ‖u‖ ^ j := by
        simpa using F.le_opNorm (fun _ => u)
      have hfac : (j.factorial : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast j.factorial_pos)
      have hpow : a ^ j ≤ a := by
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by have := (mem_Icc.mp hj).1; omega⟩
        rw [pow_succ]
        exact mul_le_of_le_one_left ha (pow_le_one₀ ha ha')
      have he : ‖u‖ = a * ρ := (div_mul_cancel₀ _ hρ.ne').symm
      calc
        ‖(j.factorial : ℝ)⁻¹ • F (fun _ => u)‖ ≤ ‖F (fun _ => u)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_left (norm_nonneg _) hfac
        _ ≤ ‖F‖ * ‖u‖ ^ j := hbound
        _ = a ^ j * (ρ ^ j * ‖F‖) := by rw [he, mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ ≤ a * ‖evaluate p x‖ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hx ha

private lemma stable_outside {N D d : ℕ} {ε ρ : ℝ} (hN : 0 < N)
    (hε : 0 < ε) (hρ : 0 < ρ) (q : ℕ → WideAnnulusSpec.Polynomial d)
    (hq : ∀ r, (q r).totalDegree ≤ D) (r : ℕ → ℕ) (Y : ℕ → Row d)
    (hrel : 0 < d →
      (((Icc 1 N).filter fun n =>
        q (r n) ≠ 0 ∧ ‖evaluate (q (r n)) (Y n)‖ ≤
          ∑ j ∈ Icc 1 D, ρ ^ j * ‖iteratedFDeriv ℝ j (evaluate (q (r n))) (Y n)‖).card : ℝ)
        < ε * N) :
    ∃ bad : Finset ℕ, bad ⊆ Icc 1 N ∧ (bad.card : ℝ) < ε * N ∧
      ∀ n ∈ Icc 1 N \ bad, ∀ u : Row d, ‖u‖ ≤ ρ →
        ‖evaluate (q (r n)) (Y n + u) - evaluate (q (r n)) (Y n)‖ ≤
          (‖u‖ / ρ) * ‖evaluate (q (r n)) (Y n)‖ := by
  classical
  by_cases hd : 0 < d
  · let bad := (Icc 1 N).filter fun n =>
      q (r n) ≠ 0 ∧ ‖evaluate (q (r n)) (Y n)‖ ≤
        ∑ j ∈ Icc 1 D, ρ ^ j * ‖iteratedFDeriv ℝ j (evaluate (q (r n))) (Y n)‖
    refine ⟨bad, filter_subset _ _, hrel hd, fun n hn u hu => ?_⟩
    by_cases hzero : q (r n) = 0
    · simp [hzero, evaluate]
    · apply relative_increment (q (r n)) (hq _) (Y n) u hρ hu
      have ⟨hnI, hnB⟩ := mem_sdiff.mp hn
      exact le_of_lt (lt_of_not_ge fun h => hnB (mem_filter.mpr ⟨hnI, hzero, h⟩))
  · obtain rfl : d = 0 := by omega
    refine ⟨∅, empty_subset _, by simpa using mul_pos hε (Nat.cast_pos.mpr hN), ?_⟩
    intro n _ u _
    have hu : u = 0 := by ext i; exact Fin.elim0 i
    simp [hu]

theorem polyStability_conditional (normalize : normalizationStatement) :
    polyStabilityStatement := by
  classical
  intro m D ε hε hε'
  obtain ⟨y, hy⟩ := exists_nat_gt (max 1 (1 / ε))
  have hypos : 0 < y := by
    have h : (1 : ℝ) < y := (le_max_left _ _).trans_lt hy
    exact Nat.cast_pos.mp ((show (0 : ℝ) < 1 by norm_num).trans h)
  have hyε : 1 / (y : ℝ) ≤ ε := by
    have hyR : (0 : ℝ) < y := Nat.cast_pos.mpr hypos
    have h : 1 / ε ≤ (y : ℝ) := (le_max_right _ _).trans hy.le
    exact (div_le_iff₀ hyR).mpr (by simpa [mul_comm] using (div_le_iff₀ hε).mp h)
  obtain ⟨α, β, ηmin, M, V, ρ, N₀, w, Cfixed, Cgrow,
      hα, hαβ, hβ, hη, hM, hV, hρ, hN₀, hw, hfixed, hgrow, hnorm⟩ :=
    normalize (m + 1) (max 1 D) (by omega) (le_max_left _ _) y ε hε hε'
  refine ⟨y, α, β, ηmin, M, V, ρ, N₀, w, Cfixed, Cgrow,
    hα, hαβ, hβ, hη, hM, hV, hρ, hN₀, hw, hfixed, hgrow, ?_⟩
  intro N hN A hA
  let A' := replaceLargePowers y A
  let initial := N.primesLE.filter (· ≤ y)
  let a := fun p => pad (A p)
  obtain ⟨hadd, hpow⟩ := replacement_additive (y := y) A
  refine ⟨hadd, hpow, (replacement_bound A hA hypos).trans
      (mul_le_mul_of_nonneg_right hyε (by positivity)), ?_⟩
  obtain ⟨data, hdim, hrelative⟩ :=
    hnorm N hN initial (filter_subset _ _) (initial_mass N y) a
  let P := primePool N α data.exceptions
  let r := primePart data.exceptions
  let Y := fun n => matrixMul data.B (primeContribution P data.coordinates.labels n)
  obtain ⟨J, hJinj, hJrange, hJ⟩ := inverse_coordinates data.coordinates data.B data.det_ne_zero
  have hJY (n : ℕ) : J (Y n) = primeContribution P A n :=
    (hJ _).trans (sum_inclusion data.coordinates n)
  have hzero (hd : data.d = 0) (n : ℕ) : primeContribution P A n = 0 := by
    rw [← hJY, show Y n = 0 by
      ext i
      exact Fin.elim0 (Fin.cast hd i), map_zero]
  have hdecomp (n : ℕ) (hn : n ∈ Icc 1 N) : A' n = J (Y n) + A' (r n) := by
    rw [hJY]
    exact retained_contribution data.exceptions_subset data.initial_subset data.large_subset A hn
  refine ⟨data, J, hJinj, hJrange, hJ, hzero, hdecomp, ?_⟩
  intro t p hp
  let direction := J.adjoint t
  have hdir (v : Row data.d) : ⟪direction, v⟫_ℝ = ⟪t, J v⟫_ℝ :=
    LinearMap.adjoint_inner_left J v t
  choose q hq hqeval using
    fun u : ℕ => affine_polynomial J (A' u) (Real.exp ⟪t, A' u⟫_ℝ : ℂ) p
  have hqD : ∀ u, (q u).totalDegree ≤ D := fun u => (hq u).trans hp
  have hqMax : ∀ u, (q u).totalDegree ≤ max 1 D := fun u => (hqD u).trans (le_max_right _ _)
  refine ⟨direction, q, hdir, hqD, hqeval, ?_, ?_⟩
  · intro n hn
    change (Real.exp ⟪t, A' n⟫_ℝ : ℂ) * evaluate p (A' n) =
      (Real.exp ⟪direction, Y n⟫_ℝ : ℂ) * evaluate (q (r n)) (Y n)
    rw [hqeval, hdir, hdecomp n hn, inner_add_right, Real.exp_add, Complex.ofReal_mul, mul_assoc]
  · have hNpos : 0 < N := by omega
    obtain ⟨bad, hsub, hcard, hstable⟩ :=
      stable_outside hNpos hε hρ q hqMax r Y (fun hd => (hrelative hd q hqMax).1)
    refine ⟨bad, hsub, hcard, hstable, fun hd => ?_⟩
    obtain ⟨hfixed', hgrow'⟩ := (hrelative hd q hqMax).2
    exact ⟨fun l L hl hlL => hfixed' l L hl hlL direction, hgrow' direction⟩

end
end ArithmeticShiftLaws.PolyStability

theorem _root_.«ArithmeticShiftLaws».«PolyStability».«polyStability» : _root_.«ArithmeticShiftLaws».«PolyStabilitySpec».«polyStabilityStatement» :=
  @_root_.«ArithmeticShiftLaws».«PolyStability».«polyStability_conditional» (@_root_.«ArithmeticShiftLaws».«Normalization».«normalization»)
