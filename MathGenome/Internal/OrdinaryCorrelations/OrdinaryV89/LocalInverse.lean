import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LocalInverse
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SharpPair
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.Simultaneous
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ModelLongTwist
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.OriginalTwist
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SharpPair
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Simultaneous
open Filter
open scoped Topology

namespace OrdinaryV89.LocalInverse

open LocalUniformity
open LongProductSpec (dyadicMean twistedModel)

open private dyadic_remainder_bound dyadic_comparison odd_induced_mean from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.OriginalTwist

theorem originalTwist_conditional.{u, v}
    (pairBounds : SharpPairSpec.chosenPairBoundsStatement.{u, v})
    (localCorrelations : SimultaneousSpec.localCorrelationsStatement.{u, v})
    (approximation : SimultaneousSpec.simultaneousApproximationStatement) :
    LocalInverseSpec.originalTwistStatement.{u, v} := by
  intro N k dim M B F hF η hη
  obtain ⟨X₁, H₁, Q, D, C, _, hH₁, hQ, hD, hC, hpair⟩ := pairBounds B F hF η hη
  obtain ⟨_, _, hfixed⟩ :=
    Fixed.modelBias_conditional localCorrelations approximation η hη
  obtain ⟨X₂, H₂, hcoeff⟩ := hfixed B F hF
  obtain ⟨p, hp, hmodelMean⟩ := ModelLongTwist.model_lower_bound Q D
  let A : ℝ := (k + 2 : ℕ)
  have hA : 1 ≤ A := by
    dsimp [A]
    exact_mod_cast (show 1 ≤ k + 2 by omega)
  obtain ⟨κ, hκ, hlong⟩ := approximation.2.2.1
  obtain ⟨K, _, htwist⟩ := hlong A 1 1 hA le_rfl le_rfl
  let c : ℝ := η / 3 * p / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hsmall : ∀ᶠ X : ℝ in atTop, 3 * K * Real.log X ^ (-κ) ≤ c := by
    have hdecay := (tendsto_rpow_neg_atTop hκ).comp Real.tendsto_log_atTop
    exact (show Tendsto (fun X : ℝ => 3 * K * Real.log X ^ (-κ)) atTop (𝓝 0) by
      simpa using hdecay.const_mul (3 * K)).eventually (eventually_le_nhds hc)
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (max 2 (2 * (Q : ℝ)))
  obtain ⟨X₃, h₃⟩ := eventually_atTop.mp (hmodelMean.and (htwist.and (hsmall.and hlog)))
  refine ⟨max (max X₁ X₂) (max X₃ (max (Real.exp 1) C)), max (max H₁ H₂) 1,
    Q, D, C, c, ?_, ?_, hQ, hD, hC, hc, ?_⟩
  · linarith [le_max_right (Real.exp 1) C, le_max_right X₃ (max (Real.exp 1) C),
      le_max_right (max X₁ X₂) (max X₃ (max (Real.exp 1) C))]
  · exact zero_lt_one.trans_le (le_max_right _ _)
  intro X H f hX hH hHX hf hm hbias
  simp only [max_le_iff] at hX hH
  obtain ⟨⟨hX₁, hX₂⟩, hX₃, hXL, hXC⟩ := hX
  obtain ⟨⟨hH₁', hH₂'⟩, hHone⟩ := hH
  have hXpos := hC.trans_le hXC
  have hHpos := zero_lt_one.trans_le hHone
  obtain ⟨a, ha⟩ := Model.choice_exists f X hf hm hXL
  obtain ⟨haQ, haD, haT⟩ := hpair X H f a hX₁ hH₁' hHX hf hm ha hbias
  obtain ⟨hcf, _, _⟩ := hcoeff X H f a hX₂ hH₂' ⟨hHpos, hHX⟩ hf hm ha hbias
  obtain ⟨hmean, htwist, herr, hlog⟩ := h₃ X hX₃
  have hnz : ¬ ModelSpec.ZeroOnPositive f := by
    intro hz
    rw [(Model.zero_model f X a hz ha).2.1, norm_zero] at hcf
    linarith
  have hnonzero : ∃ n : ℕ, 0 < n ∧ f n ≠ 0 := by
    simpa only [ModelSpec.ZeroOnPositive, not_forall, not_imp, exists_prop] using hnz
  have hmul : Multiplicative f := ⟨Arith.multiplicative_at_one f hm hnonzero, hm⟩
  have hModel := ModelLongTwist.model_eq_model_sequence f X a hmul
  have ht : |a.tau| ≤ X ^ A := by
    have hdiv : X / H ≤ X :=
      (div_le_iff₀ hHpos).mpr (le_mul_of_one_le_right hXpos.le hHone)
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
  have lower {m : ℕ} [NeZero m] (h : q ∣ m)
      (hm' : m = Nat.lcm 2 q ∨ (m = q ∧ OrdinaryV89.CompletelyMultiplicative f)) :
      c ≤ ‖dyadicMean (fun n => f n *
        conjugate (characterSequence (DirichletCharacter.changeLevel h ξ) n) *
        archimedeanTwist (-a.tau) n) X‖ := by
    have hmQ : m ≤ 2 * Q := by
      rcases hm' with rfl | ⟨rfl, _⟩
      · exact (Nat.le_of_dvd (by positivity : 0 < 2 * q) (Nat.lcm_dvd_mul 2 q)).trans
          (Nat.mul_le_mul_left _ hq)
      · omega
    have hmLog : (m : ℝ) ≤ Real.log X :=
      (show (m : ℝ) ≤ 2 * (Q : ℝ) by exact_mod_cast hmQ).trans
        ((le_max_right _ _).trans hlog)
    let χ := DirichletCharacter.changeLevel h ξ
    let w (n : ℕ) := conjugate (characterSequence χ n) * archimedeanTwist (-a.tau) n
    let z := ModelSpec.coefficient f X a
    let G := dyadicMean (twistedModel (modelCutoff X) f ξ a.tau h) X
    let T := dyadicMean (fun n => f n * w n) X
    have hG : p ≤ ‖G‖ := (hmean f hf hmul ξ hprim a.tau h hq hm' haD).2
    have hr := dyadic_remainder_bound hXpos ((le_max_left _ _).trans hlog) ht
      (htwist f a hf hm ha) hmLog χ
    have hcomp := dyadic_comparison (X := X) f (ModelSpec.model f X a) w z
    have hg : dyadicMean (fun n => ModelSpec.model f X a n * w n) X = G := by
      rw [hModel]
      unfold G twistedModel w
      simp only [mul_assoc, χ, ξ]
    rw [hg] at hcomp
    have he : ‖T - z * G‖ ≤ c := by
      rw [← hcomp]
      simpa only [w, ModelSpec.remainder, mul_assoc] using hr.trans herr
    have hzG : η / 3 * p ≤ ‖z * G‖ := by
      rw [norm_mul]
      exact mul_le_mul hcf hG hp.le (norm_nonneg _)
    have htri := norm_sub_le T (T - z * G)
    rw [show T - (T - z * G) = z * G by abel] at htri
    have hT : c ≤ ‖T‖ := by
      dsimp [c] at he ⊢
      linarith
    simpa only [T, w, χ, mul_assoc] using hT
  refine ⟨a.xi, a.tau, haQ, haD, haT, ?_, ?_⟩
  · let : NeZero (Nat.lcm 2 q) := ⟨Nat.ne_of_gt (Nat.lcm_pos (by decide) (NeZero.pos q))⟩
    rw [← odd_induced_mean ξ f X a.tau]
    exact lower (Nat.dvd_lcm_right 2 q) (Or.inl rfl)
  · intro hcomplete
    simpa only [DirichletCharacter.changeLevel_self] using
      lower (dvd_refl q) (Or.inr ⟨rfl, hmul.1, hcomplete⟩)

end OrdinaryV89.LocalInverse

universe v8_closure_bf97f425d120ac3a_u0 v8_closure_bf97f425d120ac3a_u1
theorem _root_.«OrdinaryV89».«LocalInverse».«originalTwist» : _root_.«OrdinaryV89».«LocalInverseSpec».«originalTwistStatement».{v8_closure_bf97f425d120ac3a_u0, v8_closure_bf97f425d120ac3a_u1} :=
  @_root_.«OrdinaryV89».«LocalInverse».«originalTwist_conditional».{v8_closure_bf97f425d120ac3a_u0, v8_closure_bf97f425d120ac3a_u1} (@_root_.«OrdinaryV89».«SharpPair».«chosenPairBounds».{v8_closure_bf97f425d120ac3a_u0, v8_closure_bf97f425d120ac3a_u1}) (@_root_.«OrdinaryV89».«Simultaneous».«localCorrelations».{v8_closure_bf97f425d120ac3a_u0, v8_closure_bf97f425d120ac3a_u1}) (@_root_.«OrdinaryV89».«Simultaneous».«simultaneousApproximation»)
