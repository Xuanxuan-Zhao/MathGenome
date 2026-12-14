import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimePowers
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ModelData
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Sel
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Filter MeasureTheory Set
open scoped BigOperators

namespace LocalUniformity.PrimePowers

noncomputable section

universe u v
set_option linter.checkUnivs false

open PrimePowersSpec (dirichletConvolution primePowerCorrection smoothCorrection
  convolutionTail convolutionTerm correctionWeight eulerFactor)

theorem correction : PrimePowersSpec.correctionStatement := by
  intro f
  refine ⟨by simp [primePowerCorrection], ?_, ?_⟩
  · intro m n hm hn hmn
    unfold PrimePowersSpec.primePowerCorrection
    simp only [hm.ne', hn.ne', (Nat.mul_pos hm hn).ne', ite_false]
    let value (p a : ℕ) := f (p ^ a) - f p * f (p ^ (a - 1))
    change (m * n).factorization.prod value = m.factorization.prod value * n.factorization.prod value
    rw [Nat.factorization_mul_of_coprime hmn]
    exact Finsupp.prod_add_index_of_disjoint hmn.disjoint_primeFactors value
  · intro p a hp ha
    unfold PrimePowersSpec.primePowerCorrection
    rw [ite_eq_right (pow_ne_zero _ hp.ne_zero)]
    let value (p a : ℕ) := f (p ^ a) - f p * f (p ^ (a - 1))
    change (p ^ a).factorization.prod value = value p a
    rw [hp.factorization_pow]
    simp [Finsupp.prod, Finsupp.support_single _ ha.ne']

private def toArithmeticFunction (f : ArithmeticSequence) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else f n, by simp⟩

private theorem toArithmeticFunction_multiplicative {f : ArithmeticSequence}
    (h₁ : f 1 = 1) (h : CoprimeMultiplicative f) :
    (toArithmeticFunction f).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  exact ⟨by simpa [toArithmeticFunction] using h₁, fun {m n} hm hn hmn => by
    simpa [toArithmeticFunction, hm, hn, mul_ne_zero hm hn] using
      h m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hmn⟩

private theorem arithmeticFunction_mul (w a : ArithmeticSequence) (n : ℕ) :
    (toArithmeticFunction w * toArithmeticFunction a) n = dirichletConvolution w a n := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro dm hdm
  simp [toArithmeticFunction, Nat.left_ne_zero_of_mem_divisorsAntidiagonal hdm,
    Nat.right_ne_zero_of_mem_divisorsAntidiagonal hdm]

private theorem extension_pow (f : ArithmeticSequence) (p a : ℕ) (hp : p.Prime) :
    completeExtension f (p ^ a) = f p ^ a := by
  change (p ^ a).factorization.prod (fun r b => f r ^ b) = f p ^ a
  rw [hp.factorization_pow, Finsupp.prod_single_index]
  exact pow_zero _

private theorem convolution_prime_pow (f : ArithmeticSequence) (h₁ : f 1 = 1)
    (p : ℕ) (hp : p.Prime) (a : ℕ) :
    dirichletConvolution (primePowerCorrection f) (completeExtension f) (p ^ a) =
      f (p ^ a) := by
  have ha (b : ℕ) : dirichletConvolution (primePowerCorrection f) (completeExtension f) (p ^ b) =
      ∑ i ∈ Finset.range (b + 1), primePowerCorrection f (p ^ i) * f p ^ (b - i) := by
    change (∑ dm ∈ (p ^ b).divisorsAntidiagonal, _) = _
    rw [Nat.sum_divisorsAntidiagonal (fun x y => primePowerCorrection f x * completeExtension f y),
      Nat.sum_divisors_prime_pow hp]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ b := by simpa using Finset.mem_range.mp hi
    have he : p ^ b / p ^ i = p ^ (b - i) := by
      apply Nat.div_eq_of_eq_mul_left (pow_pos hp.pos _)
      rw [← pow_add, Nat.sub_add_cancel hi']
    rw [he, extension_pow _ _ _ hp]
  simp_rw [ha]
  induction a with
  | zero => simpa [(correction f).1] using h₁.symm
  | succ a ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    erw [(correction f).2.2 p (a + 1) hp (Nat.succ_pos _)]
    have hs : (∑ i ∈ Finset.range (a + 1),
        primePowerCorrection f (p ^ i) * f p ^ (a + 1 - i)) = f (p ^ a) * f p := by
      rw [← ih, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show a + 1 - i = (a - i) + 1 by omega, pow_succ, mul_assoc]
    rw [hs]
    simp only [Nat.add_sub_cancel]
    ring

private theorem convolution_of_normalized (f : ArithmeticSequence) (hf : CoprimeMultiplicative f)
    (h₁ : f 1 = 1) (n : ℕ) (hn : 0 < n) :
    f n = dirichletConvolution (primePowerCorrection f) (completeExtension f) n := by
  have hconv := (toArithmeticFunction_multiplicative (correction f).1 (correction f).2.1).mul
    (toArithmeticFunction_multiplicative (ModelData.completeExtension_one f)
      (fun m n hm hn _ => ModelData.completeExtension_multiplicative f m n hm hn))
  have he := ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (toArithmeticFunction_multiplicative h₁ hf) _ hconv
  have h := congrArg (fun g : ArithmeticFunction ℂ => g n) (he.mpr (fun p a hp => by
    rw [arithmeticFunction_mul, convolution_prime_pow f h₁ p hp]
    simp [toArithmeticFunction, hp.ne_zero]))
  change toArithmeticFunction f n = (toArithmeticFunction (primePowerCorrection f) *
    toArithmeticFunction (completeExtension f)) n at h
  rw [arithmeticFunction_mul] at h
  simpa [toArithmeticFunction, hn.ne'] using h

private theorem at_one {f : ArithmeticSequence} (hf : CoprimeMultiplicative f)
    (hnz : ∃ n : ℕ, 0 < n ∧ f n ≠ 0) : f 1 = 1 := by
  obtain ⟨n, hn, hne⟩ := hnz
  have h := hf n 1 hn Nat.one_pos (Nat.coprime_one_right n)
  exact mul_left_cancel₀ hne (by simpa using h.symm)

theorem convolutionExtension : PrimePowersSpec.convolutionExtensionStatement := by
  intro f hf hnz
  exact convolution_of_normalized f hf (at_one hf hnz)

private theorem correction_of_model (R : ℝ) (f : ArithmeticSequence) {q : ℕ} [NeZero q]
    (ξ : DirichletCharacter ℂ q) (τ : ℝ) (hf : f 1 = 1) :
    primePowerCorrection (modelSequence R f ξ τ) = smoothCorrection R f := by
  let g := modelSequence R f ξ τ
  have hpval (p a : ℕ) (hp : p.Prime) :
      g (p ^ a) = if (p : ℝ) ≤ R then f (p ^ a) else characterTwist ξ τ p ^ a := by
    cases a with
    | zero => simp [g, ModelData.model_one, hf]
    | succ a => exact ModelData.model_prime_pow R f ξ τ p _ hp (Nat.succ_pos _)
  have hg (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
      g (p ^ a) - g p * g (p ^ (a - 1)) =
        if (p : ℝ) ≤ R then f (p ^ a) - f p * f (p ^ (a - 1)) else 0 := by
    have hp' : g p = if (p : ℝ) ≤ R then f p else characterTwist ξ τ p := by
      simpa using hpval p 1 hp
    rw [hp', hpval p a hp, hpval p (a - 1) hp]
    split_ifs
    · rfl
    · rw [← pow_succ', Nat.sub_add_cancel ha, sub_self]
  funext n
  by_cases hn : n = 0
  · subst n
    simp [PrimePowersSpec.primePowerCorrection, PrimePowersSpec.smoothCorrection,
      Set.indicator_of_notMem, smoothNumbers]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    by_cases hs : n ∈ smoothNumbers R
    · simp only [PrimePowersSpec.smoothCorrection, Set.indicator_of_mem hs,
        PrimePowersSpec.primePowerCorrection, ite_eq_right hn]
      apply Finset.prod_congr rfl
      intro p hp
      rw [hg _ _ (Nat.prime_of_mem_primeFactors hp)
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)), ite_eq_left (hs.2 p hp)]
    · have hnonsmooth : ¬ ∀ p ∈ n.primeFactors, (p : ℝ) ≤ R := fun h => hs ⟨hpos, h⟩
      push Not at hnonsmooth
      obtain ⟨p, hp, hR⟩ := hnonsmooth
      simp only [PrimePowersSpec.smoothCorrection, Set.indicator_of_notMem hs,
        PrimePowersSpec.primePowerCorrection, ite_eq_right hn]
      apply Finset.prod_eq_zero hp
      rw [hg _ _ (Nat.prime_of_mem_primeFactors hp)
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)), ite_eq_right (not_le.mpr hR)]

theorem convolutionModel : PrimePowersSpec.convolutionModelStatement := by
  intro R f q _ ξ τ hf n hn
  have h := convolution_of_normalized _ (ModelData.model_multiplicative R f ξ τ)
    (ModelData.model_one R f ξ τ) n hn
  rw [correction_of_model R f ξ τ hf] at h
  exact h

theorem convolutionResidual : PrimePowersSpec.convolutionResidualStatement := by
  intro R f q _ ξ τ c hf hnz
  dsimp only
  constructor
  · intro n hn
    rw [convolutionExtension f hf hnz n hn, convolutionModel R f ξ τ (at_one hf hnz) n hn]
    simp only [PrimePowersSpec.dirichletConvolution, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro dm _
    ring
  · intro d hd hR
    rw [PrimePowersSpec.smoothCorrection, Set.indicator_of_mem]
    · exact sub_self _
    · exact ⟨hd, fun p hp => (Nat.cast_le.mpr (Nat.le_of_mem_primeFactors hp)).trans hR⟩

private theorem correctionWeight_nonneg (f : ArithmeticSequence) (n : ℕ) :
    0 ≤ correctionWeight f n :=
  div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem correctionWeight_one (f : ArithmeticSequence) : correctionWeight f 1 = 1 := by
  simp [correctionWeight, (correction f).1]

private theorem correctionWeight_zero (f : ArithmeticSequence) : correctionWeight f 0 = 0 := by
  simp [correctionWeight, PrimePowersSpec.primePowerCorrection]

private theorem correctionWeight_mul (f : ArithmeticSequence) {m n : ℕ} (h : m.Coprime n) :
    correctionWeight f (m * n) = correctionWeight f m * correctionWeight f n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [correctionWeight_zero]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [correctionWeight_zero]
  simp only [correctionWeight, (correction f).2.1 m n (Nat.pos_of_ne_zero hm)
    (Nat.pos_of_ne_zero hn) h, Nat.cast_mul, norm_mul,
    Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n), mul_div_mul_comm]

private theorem rpow_prime_lt_one (p : ℕ) (hp : p.Prime) :
    (p : ℝ) ^ (-(3 / 4 : ℝ)) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by norm_num)

private theorem eulerFactor_ge_one (p : ℕ) (hp : p.Prime) : 1 ≤ eulerFactor p := by
  have := rpow_prime_lt_one p hp
  exact le_add_of_nonneg_right (div_nonneg (by positivity) (by linarith))

private theorem eulerFactor_multipliable : Multipliable (fun p : Nat.Primes => eulerFactor p) := by
  apply Real.multipliable_one_add_of_summable
  let K : ℝ := 2 / (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))
  have hK : 0 < 1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
    sub_pos.mpr (rpow_prime_lt_one 2 Nat.prime_two)
  have hseries : Summable (fun n : ℕ => K * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    exact (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).mul_left _
  refine Summable.of_nonneg_of_le (fun p : Nat.Primes => ?_) (fun p => ?_)
    (hseries.comp_injective Subtype.val_injective)
  · exact div_nonneg (by positivity) (sub_nonneg.mpr (rpow_prime_lt_one p p.2).le)
  · have hl : (p.val : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast p.2.two_le) (by norm_num)
    change 2 * (p.val : ℝ) ^ (-(3 / 2 : ℝ)) / (1 - (p.val : ℝ) ^ (-(3 / 4 : ℝ))) ≤
      K * (p.val : ℝ) ^ (-(3 / 2 : ℝ))
    rw [show K * (p.val : ℝ) ^ (-(3 / 2 : ℝ)) =
        2 * (p.val : ℝ) ^ (-(3 / 2 : ℝ)) / (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ))) by
      simp [K, div_mul_eq_mul_div]]
    exact div_le_div_of_nonneg_left (by positivity) hK (by linarith)

private theorem prime_series (f : ArithmeticSequence) (hf : f 1 = 1) (hb : OneBounded f)
    (p : ℕ) (hp : p.Prime) :
    Summable (fun a : ℕ => correctionWeight f (p ^ a)) ∧
      (∑' a : ℕ, correctionWeight f (p ^ a)) ≤ eulerFactor p := by
  let r := (p : ℝ) ^ (-(3 / 4 : ℝ))
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r < 1 := rpow_prime_lt_one p hp
  have hpow (a : ℕ) (ha : 0 < a) : correctionWeight f (p ^ a) ≤ 2 * r ^ a := by
    have hn : ‖primePowerCorrection f (p ^ a)‖ ≤ 2 := by
      erw [(correction f).2.2 p a hp ha]
      apply (norm_sub_le ..).trans
      rw [norm_mul]
      linarith [hb _ (pow_pos hp.pos a), (mul_le_of_le_one_left (norm_nonneg (f (p ^ (a - 1))))
        (hb p hp.pos)).trans (hb _ (pow_pos hp.pos (a - 1)))]
    dsimp only [correctionWeight, r]
    rw [Nat.cast_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg p),
      ← Real.rpow_natCast_mul (Nat.cast_nonneg p),
      show -(3 / 4 : ℝ) * (a : ℝ) = -((a : ℝ) * (3 / 4 : ℝ)) by ring,
      Real.rpow_neg (by positivity : 0 ≤ (p : ℝ)), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hn (by positivity)
  have hbase (a : ℕ) : 0 ≤ correctionWeight f (p ^ a) := correctionWeight_nonneg _ _
  have hh (a : ℕ) : correctionWeight f (p ^ (a + 2)) ≤ (2 * r ^ 2) * r ^ a := by
    convert hpow (a + 2) (by omega) using 1
    rw [pow_add]
    ring
  have hmajor := (summable_geometric_of_lt_one hr hr₁).mul_left (2 * r ^ 2)
  have hshift : Summable (fun a : ℕ => correctionWeight f (p ^ (a + 2))) :=
    Summable.of_nonneg_of_le (fun _ => hbase _) hh hmajor
  have hfull : Summable (fun a : ℕ => correctionWeight f (p ^ a)) :=
    (summable_nat_add_iff 2).mp hshift
  refine ⟨hfull, ?_⟩
  rw [← hfull.sum_add_tsum_nat_add 2]
  have hone : correctionWeight f (p ^ 1) = 0 := by
    rw [correctionWeight, (correction f).2.2 p 1 hp (by decide)]
    simp [hf]
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, correctionWeight_one, hone, add_zero]
  have h := hshift.tsum_le_tsum hh hmajor
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr₁] at h
  refine (add_le_add_right h 1).trans_eq ?_
  unfold eulerFactor
  congr 1
  rw [div_eq_mul_inv]
  dsimp [r]
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  norm_num

theorem correctionBound : PrimePowersSpec.correctionBoundStatement := by
  classical
  refine ⟨eulerFactor_multipliable, ?_⟩
  intro f hf hb
  let b := correctionWeight f
  have hfinite (s : Finset ℕ) : ∑ n ∈ s, b n ≤ PrimePowersSpec.correctionBound := by
    let P := s.biUnion Nat.primeFactors
    let T := Nat.factoredNumbers P
    have hmem (n) (hn : n ∈ s) (hn₀ : n ≠ 0) : n ∈ T :=
      Nat.mem_factoredNumbers_of_primeFactors_subset hn₀
        (fun p hp => Finset.mem_biUnion.mpr ⟨n, hn, hp⟩)
    obtain ⟨hsum, hproduct⟩ :=
      EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
        (f := b) (correctionWeight_one f) (correctionWeight_mul f)
        (fun {p} hp => by
          simp only [b, fun a => Real.norm_of_nonneg (correctionWeight_nonneg f (p ^ a))]
          exact (prime_series f hf hb p hp).1) P
    have hsum' := hproduct.summable
    let ss : Finset ℕ := s.filter (· ≠ 0)
    let emb : ss → T := fun n => ⟨n, hmem n (Finset.mem_filter.mp n.2).1 (Finset.mem_filter.mp n.2).2⟩
    let e : ss ↪ T := ⟨emb, fun i j hij => Subtype.ext (congrArg (fun n : T => (n : ℕ)) hij)⟩
    calc
      ∑ n ∈ s, b n = ∑ n ∈ ss, b n := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n hn
        by_cases hn₀ : n = 0 <;> simp [hn₀, b, correctionWeight_zero]
      _ = ∑ n ∈ ss.attach.map e, b n := by
        rw [Finset.sum_map]
        exact (Finset.sum_attach ss b).symm
      _ ≤ ∑' n : T, b n := hsum'.sum_le_tsum _ (fun n _ => correctionWeight_nonneg f n)
      _ = ∏ p ∈ P.filter Nat.Prime, ∑' a : ℕ, b (p ^ a) := hproduct.tsum_eq
      _ ≤ ∏ p ∈ P.filter Nat.Prime, eulerFactor p :=
        Finset.prod_le_prod₀ (fun p _ => tsum_nonneg (fun _ => correctionWeight_nonneg f _))
          (fun p hp => (prime_series f hf hb p (Finset.mem_filter.mp hp).2).2)
      _ ≤ PrimePowersSpec.correctionBound := by
        let S := P.filter Nat.Prime
        let e' : S ↪ Nat.Primes :=
          ⟨fun p => ⟨p, (Finset.mem_filter.mp p.2).2⟩,
            fun _ _ h => Subtype.ext (congrArg (fun n : Nat.Primes => (n : ℕ)) h)⟩
        have h := Multipliable.prod_le_tprod_of_nonneg (s := S.attach.map e')
          (fun p _ => (zero_le_one.trans (eulerFactor_ge_one p p.2))) (fun p _ => eulerFactor_ge_one p p.2) eulerFactor_multipliable
        rw [Finset.prod_map] at h
        change (∏ p ∈ S.attach, eulerFactor p) ≤ _ at h
        rwa [Finset.prod_attach] at h
  have hs := summable_of_sum_le (correctionWeight_nonneg f) hfinite
  exact ⟨hs, hs.tsum_le_of_sum_le hfinite⟩

theorem correctionTail : PrimePowersSpec.correctionTailStatement := by
  intro f w hf hb hw D₀ hD
  dsimp only
  let weight := fun d : ℕ => if D₀ < (d : ℝ) then ‖w d‖ / (d : ℝ) else 0
  let C := D₀ ^ (-(1 / 4 : ℝ))
  have hnon : ∀ d, 0 ≤ weight d := fun d => by
    dsimp [weight]
    split_ifs <;> positivity
  have hC : 0 ≤ C := Real.rpow_nonneg hD.le _
  have hle (d : ℕ) : weight d ≤ correctionWeight f d * C := by
    dsimp only [weight]
    split_ifs with hd
    · have hd' : 0 < (d : ℝ) := hD.trans hd
      have hcoef := hw d (by exact_mod_cast hd')
      calc
        ‖w d‖ / (d : ℝ) ≤ ‖primePowerCorrection f d‖ / (d : ℝ) :=
          div_le_div_of_nonneg_right hcoef hd'.le
        _ = correctionWeight f d * (d : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [correctionWeight, Real.rpow_neg hd'.le, div_eq_mul_inv,
            div_eq_mul_inv, mul_assoc, ← mul_inv, ← Real.rpow_add hd']
          norm_num
        _ ≤ correctionWeight f d * C :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hD hd.le (by norm_num))
            (correctionWeight_nonneg f d)
    · exact mul_nonneg (correctionWeight_nonneg f d) hC
  obtain ⟨hs, hbound⟩ := correctionBound.2 f hf hb
  have hs' := Summable.of_nonneg_of_le hnon hle (hs.mul_right C)
  refine ⟨hs', (hs'.tsum_le_tsum hle (hs.mul_right C)).trans ?_⟩
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right hbound hC

section Windows

variable {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}

private def rescale (B : AdaptedIntegralBasis M dim) (c : ℝ)
    (g : M.AdaptedPolynomial) : M.AdaptedPolynomial where
  coefficient i := c ^ (i : ℕ) • g.coefficient i
  mem_layer i := by
    obtain ⟨j, _, hj⟩ := B.adapted_tail i
    have hg := g.mem_layer i
    change g.coefficient i ∈ M.lieLayer i at hg
    change _ ∈ M.lieLayer i
    rw [hj] at hg ⊢
    exact (basisTail (fun l => B.basis l) j).smul_mem _ hg

private theorem rescale_eval (B : AdaptedIntegralBasis M dim) (c t : ℝ)
    (g : M.AdaptedPolynomial) :
    FilteredLieGroup.AdaptedPolynomial.eval (rescale B c g) t =
      FilteredLieGroup.AdaptedPolynomial.eval g (c * t) := by
  simp only [FilteredLieGroup.AdaptedPolynomial.eval, rescale, mul_pow, smul_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

private theorem rescale_surjective (B : AdaptedIntegralBasis M dim) {c : ℝ} (hc : c ≠ 0) :
    Function.Surjective (rescale B c) := by
  intro g
  refine ⟨rescale B c⁻¹ g, ?_⟩
  cases g
  simp only [rescale, smul_smul, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_smul]

private theorem positive_polynomials (B : AdaptedIntegralBasis M dim) :
    Nonempty M.AdaptedPolynomial := by
  refine ⟨⟨fun _ => 0, fun i => ?_⟩⟩
  obtain ⟨j, _, hj⟩ := B.adapted_tail i
  change (0 : N.Algebra) ∈ M.lieLayer i
  rw [hj]
  exact (basisTail (fun l => B.basis l) j).zero_mem

private theorem window_member (J : ShortInterval) (n : ℤ) :
    n ∈ J.integers ↔ J.v < (n : ℝ) ∧ (n : ℝ) ≤ J.v + J.length := by
  simp [ShortInterval.integers, Finset.mem_Ioc, Int.floor_lt, Int.le_floor]

private theorem mapped_window (J : ShortInterval) (d : ℕ) (hd : 0 < d) :
    let e : ℤ ↪ ℤ := ⟨fun m => (d : ℤ) * m, mul_right_injective₀ (by exact_mod_cast hd.ne')⟩
    (J.divide (d : ℝ)).integers.map e = J.integers.filter (fun n => (d : ℤ) ∣ n) := by
  intro e
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  ext n
  simp only [Finset.mem_map, Finset.mem_filter, window_member, ShortInterval.divide]
  constructor
  · rintro ⟨m, hm, rfl⟩
    change _ ∧ (d : ℤ) ∣ (d : ℤ) * m
    refine ⟨?_, dvd_mul_right _ _⟩
    simp only [e, Function.Embedding.coeFn_mk, Int.cast_mul, Int.cast_natCast]
    rw [← add_div] at hm
    exact ⟨by simpa [mul_comm] using (div_lt_iff₀ hd').mp hm.1,
      by simpa [mul_comm] using (le_div_iff₀ hd').mp hm.2⟩
  · rintro ⟨hn, m, rfl⟩
    refine ⟨m, ?_, rfl⟩
    simp only [Int.cast_mul, Int.cast_natCast] at hn
    rw [← add_div, div_lt_iff₀ hd', le_div_iff₀ hd']
    simpa [mul_comm] using hn

private theorem window_convolutionTerm (J : ShortInterval) (hx : 0 ≤ J.v)
    (w a : ArithmeticSequence) (d : ℕ) (hd : 0 < d) (t : IntegerSequence) :
    (∑ n ∈ J.integers, zeroExtend (convolutionTerm w a d) n * t n) =
      w d * ∑ m ∈ (J.divide (d : ℝ)).integers, zeroExtend a m * t ((d : ℤ) * m) := by
  let e : ℤ ↪ ℤ := ⟨fun m => (d : ℤ) * m, mul_right_injective₀ (by exact_mod_cast hd.ne')⟩
  have he : (J.divide (d : ℝ)).integers.map e = J.integers.filter (fun n => (d : ℤ) ∣ n) :=
    mapped_window J d hd
  rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not _ (fun n : ℤ => (d : ℤ) ∣ n),
    ← he, Finset.sum_map]
  have hz : (∑ n ∈ J.integers.filter (fun n : ℤ => ¬ (d : ℤ) ∣ n),
      zeroExtend (convolutionTerm w a d) n * t n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    obtain ⟨hmem, hnd⟩ := Finset.mem_filter.mp hn
    have hn' : 0 < n := by exact_mod_cast (hx.trans_lt ((window_member J n).mp hmem).1)
    have hn₀ : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn'.le
    have hnd' : ¬ d ∣ n.toNat := fun h => hnd (hn₀ ▸ (show (d : ℤ) ∣ (n.toNat : ℤ) by exact_mod_cast h))
    simp [zeroExtend, hn', convolutionTerm, hnd']
  rw [hz, add_zero]
  apply Finset.sum_congr rfl
  intro m hm
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hm' : 0 < m := by
    exact_mod_cast (div_nonneg hx hd'.le).trans_lt ((window_member _ m).mp hm).1
  have hn' : 0 < (d : ℤ) * m := mul_pos (by exact_mod_cast hd) hm'
  have hnat : ((d : ℤ) * m).toNat = d * m.toNat := by
    rw [Int.toNat_mul (by positivity) hm'.le, Int.toNat_natCast]
  simp [e, zeroExtend, hn', hm', hnat, convolutionTerm, hd.ne', mul_assoc]

private theorem window_bdd (F : M.Quotient → ℂ) (hF : ∀ y, ‖F y‖ ≤ 1)
    (a : ArithmeticSequence) (J : ShortInterval) :
    BddAbove (range (fun g : M.AdaptedPolynomial =>
      ‖∑ n ∈ J.integers, zeroExtend a n * AtomSpec.nilsequence F g n‖)) := by
  refine ⟨∑ n ∈ J.integers, ‖zeroExtend a n‖, ?_⟩
  rintro _ ⟨g, rfl⟩
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hF _)))

private theorem supremum_mul {ι : Type*} [Nonempty ι] (f : ι → ℝ) (hf : BddAbove (range f))
    {c : ℝ} (hc : 0 ≤ c) : (⨆ i, c * f i) = c * ⨆ i, f i := by
  rcases hc.eq_or_lt with rfl | hp
  · simp
  exact ((OrderIso.mulLeft₀ c hp).map_ciSup hf).symm

theorem normalizedDilation : PrimePowersSpec.normalizedDilationStatement.{u,v} := by
  intro N k dim M B F hF w a _ d hd X H hH hHX
  have hX := hH.trans_le hHX
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  let := positive_polynomials B
  have hdiv (x : ℝ) (hx : 0 ≤ x) :
      AtomSpec.localCorrelation F (convolutionTerm w a d) x H =
        ‖w d‖ * AtomSpec.localCorrelation F a (x / d) (H / d) := by
    let test := fun g : M.AdaptedPolynomial =>
      ‖∑ m ∈ (ShortInterval.mk (x / (d : ℝ)) (H / (d : ℝ))).integers,
        zeroExtend a m * AtomSpec.nilsequence F g m‖
    have heq (g : M.AdaptedPolynomial) :
        ‖∑ n ∈ (ShortInterval.mk x H).integers,
          zeroExtend (convolutionTerm w a d) n * AtomSpec.nilsequence F g n‖ =
          ‖w d‖ * test (rescale B d g) := by
      rw [window_convolutionTerm _ hx w a d hd, norm_mul]
      congr 2
      apply Finset.sum_congr rfl
      intro m _
      simp [AtomSpec.nilsequence, rescale_eval]
    unfold AtomSpec.localCorrelation
    simp_rw [heq]
    have hrange := (rescale_surjective B hd'.ne').range_comp (fun g => ‖w d‖ * test g)
    change sSup (range ((fun g => ‖w d‖ * test g) ∘ rescale B d)) =
      ‖w d‖ * ⨆ g, test g
    rw [hrange]
    exact supremum_mul test (window_bdd F hF.2.2 a _) (norm_nonneg _)
  have hint : AtomSpec.localUniformity F (convolutionTerm w a d) X H =
      ‖w d‖ * (d : ℝ) * AtomSpec.localUniformity F a (X / d) (H / d) := by
    unfold AtomSpec.localUniformity
    rw [setIntegral_congr_fun measurableSet_Icc (fun x hx => hdiv x (hX.le.trans hx.1)),
      integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      show (∫ x in X..2 * X, AtomSpec.localCorrelation F a (x / d) (H / d)) = _ from
        intervalIntegral.integral_comp_div (fun y => AtomSpec.localCorrelation F a y (H / d)) hd'.ne',
      intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (by linarith) hd'.le),
      ← integral_Icc_eq_integral_Ioc]
    rw [show 2 * X / (d : ℝ) = 2 * (X / (d : ℝ)) by ring]
    simp [smul_eq_mul, mul_assoc]
  rw [hint]
  apply le_of_eq
  field_simp


private theorem correlation_integrable (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ)
    (hF : AtomSpec.IsFixedObservable B F) (b : ArithmeticSequence)
    {X H : ℝ} (hH : 0 < H) (hHX : H ≤ X) :
    IntegrableOn (fun x => AtomSpec.localCorrelation F b x H) (Icc X (2 * X)) := by
  let := positive_polynomials B
  let L := ⌊3 * X⌋₊
  let C := 1 + ∑ n ∈ Finset.range (L + 1), ‖b n‖
  have hC : 0 < C := by
    dsimp [C]
    positivity
  let a : ArithmeticSequence := fun n => if n ≤ L then b n / (C : ℂ) else 0
  have ha : OneBounded a := by
    intro n _
    dsimp [a]
    split_ifs with hn
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hC.le, div_le_one hC]
      exact (Finset.single_le_sum (f := fun m => ‖b m‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (by dsimp [C]; linarith)
    · simp
  have hi := (Sel.localCorrelation B F hF a ha).2 X H hH hHX
  have hcongr : EqOn (fun x => C * AtomSpec.localCorrelation F a x H)
      (fun x => AtomSpec.localCorrelation F b x H) (Icc X (2 * X)) := by
    intro x hx
    have heq (n : ℤ) (hn : n ∈ (ShortInterval.mk x H).integers) :
        zeroExtend b n = (C : ℂ) * zeroExtend a n := by
      have hh := (window_member _ _).mp hn
      have hn' : 0 < n := by exact_mod_cast (hH.trans_le hHX).trans_le hx.1 |>.trans hh.1
      have hnL : n.toNat ≤ L := by
        apply Nat.le_floor
        have hcast : (n.toNat : ℝ) = (n : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hn'.le
        rw [hcast]
        linarith [hh.2, hx.2]
      simp only [zeroExtend, hn', ite_true, a, hnL]
      have hc : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
      field_simp
    dsimp only [AtomSpec.localCorrelation]
    rw [← supremum_mul _ (window_bdd F hF.2.2 a _) hC.le]
    congr 1
    funext g
    rw [← Real.norm_of_nonneg hC.le, ← Complex.norm_real, ← norm_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun n hn => by rw [heq n hn, mul_assoc])
  exact IntegrableOn.congr_fun (hi.const_mul C) hcongr measurableSet_Icc

private theorem tail_as_terms (w a : ArithmeticSequence) (D₀ : ℝ) (L n : ℕ)
    (hn : n ≠ 0) (hnL : n ≤ L) :
    convolutionTail w a D₀ n =
      ∑ d ∈ (initialSegment L).filter (fun d : ℕ => D₀ < (d : ℝ)), convolutionTerm w a d n := by
  classical
  simp only [convolutionTail, dirichletConvolution]
  rw [Nat.sum_divisorsAntidiagonal (fun d m => Set.indicator {d : ℕ | D₀ < (d : ℝ)} w d * a m)]
  simp only [Set.indicator, Set.mem_ofPred_eq, ite_mul, zero_mul, ← Finset.sum_filter]
  symm
  calc
    _ = ∑ d ∈ ((initialSegment L).filter (fun d : ℕ => D₀ < (d : ℝ))).filter (fun d => d ∣ n),
        w d * a (n / d) := by
      simp only [Finset.sum_filter, convolutionTerm]
    _ = ∑ d ∈ n.divisors.filter (fun d : ℕ => D₀ < (d : ℝ)), w d * a (n / d) := by
      congr 1
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, initialSegment, Finset.mem_Icc]
      exact ⟨fun h => ⟨⟨h.2, hn⟩, h.1.2⟩, fun h =>
        ⟨⟨⟨Nat.one_le_iff_ne_zero.mpr (ne_zero_of_dvd_ne_zero hn h.1.1),
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h.1.1).trans hnL⟩, h.2⟩, h.1.1⟩⟩

theorem integratedTail : PrimePowersSpec.integratedTailStatement.{u,v} := by
  classical
  intro N k dim M B F hF w a ha X H D₀ hH hHX
  let := positive_polynomials B
  have hX := hH.trans_le hHX
  let S := (initialSegment ⌊3 * X⌋₊).filter (fun d : ℕ => D₀ < (d : ℝ))
  let T (d : ℕ) := Finset.Icc (1 : ℤ) (⌊3 * X / (d : ℝ)⌋ : ℤ)
  let E (d : ℕ) (m : ℤ) := Ico ((d : ℝ) * (m : ℝ) - H) ((d : ℝ) * (m : ℝ))
  let Q (x : ℝ) := ∑ d ∈ S, ∑ m ∈ T d, (E d m).indicator (fun _ => ‖w d‖) x
  have hdpos (d : ℕ) (hd : d ∈ S) : 0 < d :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  have hE (d : ℕ) (m : ℤ) : MeasurableSet (E d m) := measurableSet_Ico
  have hInt (d : ℕ) (m : ℤ) :
      IntegrableOn ((E d m).indicator (fun _ => ‖w d‖)) (Icc X (2 * X)) :=
    (integrableOn_const measure_Icc_lt_top.ne).indicator (hE d m)
  have hQI : IntegrableOn Q (Icc X (2 * X)) :=
    integrable_finsetSum _ fun d _ => integrable_finsetSum _ fun m _ => hInt d m
  have hpoint (x : ℝ) (hx : x ∈ Icc X (2 * X)) :
      AtomSpec.localCorrelation F (convolutionTail w a D₀) x H ≤ Q x := by
    let J : ShortInterval := ⟨x, H⟩
    have hx₀ : 0 ≤ x := hX.le.trans hx.1
    have hcast (n : ℤ) (hn : n ∈ J.integers) :
        0 < n ∧ n.toNat ≤ ⌊3 * X⌋₊ := by
      have hh := (window_member J n).mp hn
      have hn' : 0 < n := by exact_mod_cast hx₀.trans_lt hh.1
      refine ⟨hn', Nat.le_floor ?_⟩
      have hcast : (n.toNat : ℝ) = (n : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hn'.le
      rw [hcast]
      change x < (n : ℝ) ∧ (n : ℝ) ≤ x + H at hh
      linarith [hh.2, hx.2]
    apply ciSup_le
    intro g
    let t := AtomSpec.nilsequence F g
    change ‖∑ n ∈ J.integers, zeroExtend (convolutionTail w a D₀) n * t n‖ ≤ Q x
    have hsum : (∑ n ∈ J.integers, zeroExtend (convolutionTail w a D₀) n * t n) =
        ∑ d ∈ S, ∑ n ∈ J.integers, zeroExtend (convolutionTerm w a d) n * t n := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨hn', hnL⟩ := hcast n hn
      simp only [zeroExtend, hn', ite_true, ← Finset.sum_mul]
      rw [tail_as_terms _ _ _ _ _ (Int.pos_iff_toNat_pos.mp hn').ne' hnL]
    rw [hsum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro d hd
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hdpos d hd
    rw [window_convolutionTerm J hx₀ w a d (hdpos d hd) t]
    let I := (J.divide (d : ℝ)).integers
    have hm (m : ℤ) (hm : m ∈ I) :
        0 < m ∧ m ∈ T d ∧ x ∈ E d m := by
      have hh := (window_member _ m).mp hm
      change x / (d : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ x / d + H / d at hh
      have hm' : 0 < m := by exact_mod_cast (div_nonneg hx₀ hd'.le).trans_lt hh.1
      rw [← add_div, le_div_iff₀ hd'] at hh
      have hlow := (div_lt_iff₀ hd').mp hh.1
      refine ⟨hm', Finset.mem_Icc.mpr ⟨by omega, Int.le_floor.mpr ?_⟩, ?_⟩
      · apply (le_div_iff₀ hd').mpr
        linarith [hh.2, hx.2]
      · change (d : ℝ) * (m : ℝ) - H ≤ x ∧ x < (d : ℝ) * (m : ℝ)
        rw [mul_comm (d : ℝ)]
        exact ⟨by linarith [hh.2], hlow⟩
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun m hm' => ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm' => (hm m hm').2.1)
        (fun m _ _ => by
          simp only [Set.indicator]
          split_ifs <;> positivity)))
    rw [Set.indicator_of_mem (hm m hm').2.2, norm_mul, norm_mul, zeroExtend, ite_eq_left (hm m hm').1]
    apply mul_le_of_le_one_right (norm_nonneg _)
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (ha _ (Int.pos_iff_toNat_pos.mp (hm m hm').1))).trans (hF.2.2 _)
  calc
    _ ≤ ∫ x in Icc X (2 * X), Q x :=
      setIntegral_mono_on (correlation_integrable B F hF _ hH hHX) hQI measurableSet_Icc hpoint
    _ = ∑ d ∈ S, ∑ m ∈ T d, ∫ x in Icc X (2 * X), (E d m).indicator (fun _ => ‖w d‖) x := by
      rw [integral_finsetSum _ (fun d _ => integrable_finsetSum _ (fun m _ => hInt d m))]
      exact Finset.sum_congr rfl (fun _ _ => integral_finsetSum _ (fun m _ => hInt _ m))
    _ ≤ ∑ d ∈ S, ∑ _m ∈ T d, H * ‖w d‖ := by
      apply Finset.sum_le_sum
      intro d _
      apply Finset.sum_le_sum
      intro m _
      rw [integral_indicator (hE d m), Measure.restrict_restrict (hE d m)]
      calc
        _ ≤ ∫ _x in E d m, ‖w d‖ := by
          apply setIntegral_mono_set (integrableOn_const measure_Ico_lt_top.ne)
            (Eventually.of_forall (fun _ => norm_nonneg _))
          exact Eventually.of_forall (fun _ h => h.1)
        _ = _ := by
          rw [setIntegral_const, Real.volume_real_Ico_of_le (by linarith)]
          simp only [smul_eq_mul]
          ring
    _ ≤ 3 * X * H * ∑ d ∈ S, ‖w d‖ / (d : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro d hd
      have hd' : 0 < (d : ℝ) := by exact_mod_cast hdpos d hd
      have hL : 0 ≤ 3 * X / (d : ℝ) := by positivity
      have hcard : ((T d).card : ℝ) ≤ 3 * X / (d : ℝ) := by
        dsimp [T]
        rw [Int.card_Icc]
        simp only [add_sub_cancel_right]
        have hcast : ((⌊3 * X / (d : ℝ)⌋ : ℤ).toNat : ℝ) = (⌊3 * X / (d : ℝ)⌋ : ℤ) := by
          exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hL)
        rw [hcast]
        exact Int.floor_le _
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ (3 * X / (d : ℝ)) * (H * ‖w d‖) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by ring

theorem integratedTailSeries : PrimePowersSpec.integratedTailSeriesStatement.{u,v} := by
  classical
  intro N k dim M B F hF w a ha X H D₀ hH hHX
  refine (ENNReal.ofReal_le_ofReal (integratedTail B F hF w a ha X H D₀ hH hHX)).trans ?_
  have hX : 0 < X := hH.trans_le hHX
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 3 * X * H),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  let weight := fun d : ℕ => if D₀ < (d : ℝ) then ENNReal.ofReal (‖w d‖ / (d : ℝ)) else 0
  convert ENNReal.sum_le_tsum (f := weight) ((initialSegment ⌊3 * X⌋₊).filter
    (fun d : ℕ => D₀ < (d : ℝ))) using 2
  rename_i d hd
  exact (ite_eq_left (Finset.mem_filter.mp hd).2).symm

end Windows
abbrev dirichletConvolution := PrimePowersSpec.dirichletConvolution
abbrev primePowerCorrection := PrimePowersSpec.primePowerCorrection
abbrev smoothCorrection := PrimePowersSpec.smoothCorrection
abbrev convolutionTail := PrimePowersSpec.convolutionTail
abbrev convolutionTerm := PrimePowersSpec.convolutionTerm

end

end LocalUniformity.PrimePowers
