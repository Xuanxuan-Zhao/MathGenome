import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.OriginalTwist
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Fixed
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SimultaneousModel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LongProduct
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Model
import Mathlib.Algebra.BigOperators.Intervals

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Fixed
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.MultiplicativeInverse
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SimultaneousModel
open Filter Finset
open scoped BigOperators Topology

namespace LocalUniformity.OriginalTwist

open LongProductSpec (dyadicMean twistedModel admissibleLevel eulerFactor)

private theorem initialSegment_eq_Ioc (n : ℕ) : initialSegment n = Ioc 0 n := by
  ext m
  simp only [initialSegment, mem_Icc, mem_Ioc]
  omega

private theorem dyadic_remainder_bound {A κ K X t : ℝ} {r : ArithmeticSequence}
    (hX : 0 < X) (hlog : 2 ≤ Real.log X) (ht : |t| ≤ X ^ A)
    (h : DilSpec.LongTwistBound A 1 1 κ K X r)
    {Q : ℕ} [NeZero Q] (hQ : (Q : ℝ) ≤ Real.log X)
    (χ : DirichletCharacter ℂ Q) :
    ‖dyadicMean (fun n => r n * conjugate (characterSequence χ n) *
        archimedeanTwist (-t) n) X‖ ≤ 3 * K * Real.log X ^ (-κ) := by
  let w (n : ℕ) := r n * conjugate (characterSequence χ n) * archimedeanTwist (-t) n
  let S (Z : ℝ) := DilSpec.longTwistedSum r (star χ) Z t
  have hS (Z : ℝ) : S Z = ∑ n ∈ Ioc 0 ⌊Z⌋₊, w n := by
    unfold S DilSpec.longTwistedSum
    rw [initialSegment_eq_Ioc]
    apply sum_congr rfl
    intro n _
    simp only [characterTwist, characterSequence, conjugate, MulChar.star_apply, w, mul_assoc]
  have hlog' : 0 < Real.log X := by linarith
  have hZlo : X * Real.log X ^ (-(1 : ℝ)) ≤ X := by
    rw [Real.rpow_neg_one]
    exact mul_le_of_le_one_right hX.le
      ((inv_le_one₀ hlog').mpr (by linarith))
  have hZhi : 2 * X ≤ X * Real.log X ^ (1 : ℝ) := by
    rw [Real.rpow_one, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hlog hX.le
  have hXX : X ≤ 2 * X := by linarith
  have h₁ := h X t hZlo (hXX.trans hZhi) ht Q (by simpa using hQ) (star χ)
  have h₂ := h (2 * X) t (hZlo.trans hXX) hZhi ht Q (by simpa using hQ) (star χ)
  have he : (∑ n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, w n) = S (2 * X) - S X := by
    rw [hS, hS, ← sum_Ioc_consecutive w (Nat.zero_le _) (Nat.floor_le_floor hXX)]
    abel
  change ‖(∑ n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, w n) / (X : ℂ)‖ ≤ _
  rw [he, norm_div, Complex.norm_real, Real.norm_of_nonneg hX.le]
  apply (div_le_iff₀ hX).mpr
  calc
    _ ≤ ‖S (2 * X)‖ + ‖S X‖ := norm_sub_le _ _
    _ ≤ K * (2 * X * Real.log X ^ (-κ)) + K * (X * Real.log X ^ (-κ)) :=
      add_le_add h₂ h₁
    _ = _ := by ring

private theorem dyadic_comparison {X : ℝ} (f g w : ArithmeticSequence) (z : ℂ) :
    dyadicMean (fun n => (f n - z * g n) * w n) X =
      dyadicMean (fun n => f n * w n) X - z * dyadicMean (fun n => g n * w n) X := by
  unfold dyadicMean
  simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, sub_div, mul_div_assoc]

private theorem odd_induced_mean {q : ℕ} [NeZero q] [NeZero (Nat.lcm 2 q)]
    (ξ : DirichletCharacter ℂ q) (f : ArithmeticSequence) (X t : ℝ) :
    dyadicMean (fun n => f n *
        conjugate (characterSequence (DirichletCharacter.changeLevel (Nat.dvd_lcm_right 2 q) ξ) n) *
        archimedeanTwist (-t) n) X =
      (∑ n ∈ (Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => ¬ 2 ∣ n),
         f n * conjugate (characterSequence ξ n) * archimedeanTwist (-t) n) / (X : ℂ) := by
  unfold dyadicMean
  rw [sum_filter]
  congr 1
  apply sum_congr rfl
  intro n _
  let Q := Nat.lcm 2 q
  let h := Nat.dvd_lcm_right 2 q
  let χ := DirichletCharacter.changeLevel h ξ
  have hnonunit {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m) (hn : ¬ n.Coprime m) :
      characterSequence ψ n = 0 :=
    ψ.map_nonunit (fun hu => hn ((ZMod.isUnit_iff_coprime n m).mp hu))
  change f n * conjugate (characterSequence χ n) * archimedeanTwist (-t) n = _
  by_cases hn : 2 ∣ n
  · have hc : ¬ n.Coprime Q := fun hc =>
      (Nat.Prime.not_dvd_one Nat.prime_two) (by
        rw [← hc.gcd_eq_one]
        exact Nat.dvd_gcd hn (Nat.dvd_lcm_left 2 q))
    simp [hn, hnonunit χ hc, conjugate]
  · rw [ite_eq_left hn]
    by_cases hc : n.Coprime q
    · have h2 : n.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hn).symm
      have hl : n.Coprime Q := (h2.mul_right hc).of_dvd_right (Nat.lcm_dvd_mul 2 q)
      have hl' : IsCoprime (n : ℤ) (Q : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa using hl)
      have he : characterSequence χ n = characterSequence ξ n := by
        simpa [characterSequence, χ] using (Chars.induction h ξ (n : ℤ)).2.1 hl'
      rw [he]
    · rw [hnonunit ξ hc, hnonunit χ (fun hc' => hc (hc'.of_dvd_right h))]

theorem originalTwist_conditional.{u,v}
    (pairBounds : MultiplicativeInverseSpec.chosenPairBoundsStatement.{u,v})
    (approximation : SimultaneousModelSpec.simultaneousApproximationStatement)
    (modelBias : FixedSpec.modelBiasStatement.{u,v}) :
    OriginalTwistSpec.originalTwistStatement.{u,v} := by
  intro N k dim M B F hF η hη
  obtain ⟨X₁, H₁, Q, D, C, _, hH₁, hQ, hD, hC, hpair⟩ := pairBounds B F hF η hη
  obtain ⟨K₀, _, hfixed⟩ := modelBias η hη
  obtain ⟨X₂, H₂, hcoeff⟩ := hfixed B F hF
  obtain ⟨p, hp, hproduct⟩ := LongProduct.productLower Q D
  have hmean := LongProduct.modelMean Q (p / 2) (by positivity)
  let A : ℝ := (k + 2 : ℕ)
  obtain ⟨κ, hκ, hlong⟩ := approximation.2.2.1
  have hA : 1 ≤ A := by
    dsimp [A]
    exact_mod_cast (show 1 ≤ k + 2 by omega)
  obtain ⟨K, _, htwist⟩ := hlong A 1 1 hA le_rfl le_rfl
  let c : ℝ := η * p / 12
  have hc : 0 < c := by dsimp [c]; positivity
  have hsmall : ∀ᶠ X : ℝ in atTop, 3 * K * Real.log X ^ (-κ) ≤ c := by
    have ht := (tendsto_rpow_neg_atTop hκ).comp Real.tendsto_log_atTop
    exact (show Tendsto (fun X : ℝ => 3 * K * Real.log X ^ (-κ)) atTop (𝓝 0) by
      simpa using ht.const_mul (3 * K)).eventually (eventually_le_nhds hc)
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (max 2 (2 * (Q : ℝ)))
  obtain ⟨X₃, h₃⟩ := eventually_atTop.mp (hproduct.and (hmean.and (htwist.and (hsmall.and hlog))))
  refine ⟨max (max X₁ X₂) (max X₃ (max (Real.exp 1) C)), max (max H₁ H₂) 1,
    Q, D, C, c, ?_, ?_, hQ, hD, hC, hc, ?_⟩
  · exact hC.trans_le (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _)))
  · exact zero_lt_one.trans_le (le_max_right _ _)
  intro X H f hX hH hHX hf hm hbias
  have hXL : ModelSpec.LargeScale X := by
    unfold ModelSpec.LargeScale
    exact le_trans (le_max_left _ _) ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hXC : C ≤ X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hXpos := hC.trans_le hXC
  have hHone : 1 ≤ H := (le_max_right _ _).trans hH
  have hHpos := zero_lt_one.trans_le hHone
  obtain ⟨a, ha⟩ := Model.choice_exists f X hf hm hXL
  obtain ⟨haQ, haD, haT⟩ := hpair X H f a
    ((le_max_left _ _).trans ((le_max_left _ _).trans hX))
    ((le_max_left _ _).trans ((le_max_left _ _).trans hH)) hHX hf hm ha hbias
  obtain ⟨hcf, _, _⟩ := hcoeff X H f a
    ((le_max_right _ _).trans ((le_max_left _ _).trans hX))
    ((le_max_right _ _).trans ((le_max_left _ _).trans hH))
    ⟨hHpos, hHX⟩ hf hm ha hbias
  obtain ⟨hprod, hmean, htwist, herr, hlog⟩ :=
    h₃ X ((le_max_left _ _).trans ((le_max_right _ _).trans hX))
  have hnz : ¬ ModelSpec.ZeroOnPositive f := by
    intro hz
    have hz' := (Model.zero_model f X a hz ha).2.1
    rw [hz', norm_zero] at hcf
    linarith
  have hModel : ModelSpec.model f X a = modelSequence (modelCutoff X) f a.xi.character a.tau := by
    simp [ModelSpec.model, hnz]
  have ht : |a.tau| ≤ X ^ A := by
    have hdiv : X / H ≤ X := (div_le_iff₀ hHpos).mpr (le_mul_of_one_le_right hXpos.le hHone)
    calc
      _ ≤ C * (X / H) ^ (k + 1) := haT
      _ ≤ X * X ^ (k + 1) :=
        mul_le_mul hXC (pow_le_pow_left₀ (by positivity) hdiv _) (by positivity) hXpos.le
      _ = X ^ A := by
        change X * X ^ (k + 1) = X ^ ((k + 2 : ℕ) : ℝ)
        rw [Real.rpow_natCast]
        exact (pow_succ' X (k + 1)).symm
  let q : ℕ := a.xi.level
  let ξ : DirichletCharacter ℂ q := a.xi.character
  have hprim : ξ.IsPrimitive := a.xi.primitive
  have hq : q ≤ Q := (show ξ.conductor = q from hprim) ▸ haQ
  have hlevel : ∀ {m : ℕ}, admissibleLevel f q m → (m : ℝ) ≤ Real.log X := by
    intro m hm'
    have hmQ : m ≤ 2 * Q := by
      rcases hm' with rfl | ⟨rfl, _⟩
      · exact (Nat.le_of_dvd (by positivity : 0 < 2 * q) (Nat.lcm_dvd_mul 2 q)).trans
          (Nat.mul_le_mul_left _ hq)
      · omega
    have hmQ' : (m : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hmQ
    exact hmQ'.trans ((le_max_right _ _).trans hlog)
  have lower {m : ℕ} [NeZero m] (h : q ∣ m) (hm' : admissibleLevel f q m) :
      c ≤ ‖dyadicMean (fun n => f n *
        conjugate (characterSequence (DirichletCharacter.changeLevel h ξ) n) *
        archimedeanTwist (-a.tau) n) X‖ := by
    let χ := DirichletCharacter.changeLevel h ξ
    let w (n : ℕ) := conjugate (characterSequence χ n) * archimedeanTwist (-a.tau) n
    let G := dyadicMean (twistedModel (modelCutoff X) f ξ a.tau h) X
    let P := ∏ l ∈ primesUpTo (modelCutoff X),
      eulerFactor (twistedModel (modelCutoff X) f ξ a.tau h) l
    let z := ModelSpec.coefficient f X a
    let T := dyadicMean (fun n => f n * w n) X
    have hp₁ : p ≤ ‖P‖ := hprod f hf hm ξ hprim a.tau h hq hm' haD
    have hp₂ : ‖G - P‖ ≤ p / 2 := hmean f hf hm ξ hprim a.tau h hq hm'
    have hG : p / 2 ≤ ‖G‖ := by
      have htri := norm_sub_le G (G - P)
      rw [show G - (G - P) = P by abel] at htri
      linarith
    have hr := dyadic_remainder_bound hXpos ((le_max_left _ _).trans hlog) ht
      (htwist f a hf hm ha) (hlevel hm') χ
    have he : ‖T - z * G‖ ≤ c := by
      have hg : dyadicMean (fun n => ModelSpec.model f X a n * w n) X = G := by
        rw [hModel]
        unfold G twistedModel w
        simp only [mul_assoc, χ, ξ]
      have hr' := dyadic_comparison (X := X) f (ModelSpec.model f X a) w z
      rw [hg] at hr'
      have hr'' : ‖dyadicMean (fun n => ModelSpec.remainder f X a n * w n) X‖ ≤ c := by
        simpa only [w, mul_assoc] using hr.trans herr
      change ‖dyadicMean (fun n => (f n - z * ModelSpec.model f X a n) * w n) X‖ ≤ c at hr''
      rwa [hr'] at hr''
    have hzG : η / 3 * (p / 2) ≤ ‖z * G‖ := by
      rw [norm_mul]
      exact mul_le_mul hcf hG (by positivity) (norm_nonneg _)
    have htri : ‖z * G‖ ≤ ‖T‖ + ‖T - z * G‖ := by
      have hh := norm_sub_le T (T - z * G)
      rwa [show T - (T - z * G) = z * G by abel] at hh
    have hT : c ≤ ‖T‖ := by dsimp [c] at *; linarith
    simpa only [T, w, χ, mul_assoc] using hT
  refine ⟨a.xi, a.tau, haQ, haD, haT, ?_, ?_⟩
  · let : NeZero (Nat.lcm 2 q) := ⟨Nat.ne_of_gt (Nat.lcm_pos (by decide) (NeZero.pos q))⟩
    rw [← odd_induced_mean ξ f X a.tau]
    exact lower (Nat.dvd_lcm_right 2 q) (Or.inl rfl)
  · intro hcomplete
    simpa only [DirichletCharacter.changeLevel_self] using
      lower (dvd_refl q) (Or.inr ⟨rfl, hcomplete⟩)

end LocalUniformity.OriginalTwist

universe v8_closure_e292334bf53d099e_u0 v8_closure_e292334bf53d099e_u1
theorem _root_.«LocalUniformity».«OriginalTwist».«originalTwist» : _root_.«LocalUniformity».«OriginalTwistSpec».«originalTwistStatement».{v8_closure_e292334bf53d099e_u0, v8_closure_e292334bf53d099e_u1} :=
  @_root_.«LocalUniformity».«OriginalTwist».«originalTwist_conditional».{v8_closure_e292334bf53d099e_u0, v8_closure_e292334bf53d099e_u1} (@_root_.«LocalUniformity».«MultiplicativeInverse».«chosenPairBounds».{v8_closure_e292334bf53d099e_u0, v8_closure_e292334bf53d099e_u1}) (@_root_.«LocalUniformity».«SimultaneousModel».«simultaneousApproximation») (@_root_.«LocalUniformity».«Fixed».«modelBias».{v8_closure_e292334bf53d099e_u0, v8_closure_e292334bf53d099e_u1})
