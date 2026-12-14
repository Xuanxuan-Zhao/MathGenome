import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GowersInverse
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvBaseCase
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Rank
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CircleModel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LastCS
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Realize
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.GowersInverse

noncomputable section

open InvSizeSpec InvRankDataSpec InvMultidegreeDataSpec
open private optimal_lipConstant lipConstants from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra

private theorem power_mono {A : ℝ} (hA : 2 ≤ A) {a b : ℕ} (hab : a ≤ b) :
    power A a ≤ power A b :=
  pow_le_pow_right₀ (by linarith) hab

private theorem inverseParameter_ge_two {δ : ℝ} (hδ : 0 < δ) (hhalf : δ < 1 / 2) :
    2 ≤ inverseParameter δ := by
  unfold inverseParameter
  have hlog := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith : 1 * δ ≤ 1))
  linarith

private theorem length_mono {A : ℝ} (hA : 2 ≤ A) {a b N : ℕ}
    (hab : a ≤ b) (hN : LongEnough A b N) : LongEnough A a N :=
  ⟨hN.1, (power_mono hA hab).trans hN.2⟩

private theorem height_mono {G : NilpotentLieGroup} {k d : ℕ}
    {M : FilteredNilmanifold G k} {B : AdaptedIntegralBasis M d} {x y : ℝ}
    (h : B.structureConstantsHeightAtMost x) (hxy : x ≤ y) :
    B.structureConstantsHeightAtMost y := by
  intro i j l
  obtain ⟨r, hr, hh⟩ := h i j l
  exact ⟨r, hr, hh.trans hxy⟩

private theorem precision_eq (A : ℝ) (a : ℕ) : precision A a = Real.exp (-power A a) := by
  rw [precision, Q, one_div, Real.exp_neg]

private theorem power_succ_absorb {A : ℝ} (hA : 2 ≤ A) (a : ℕ) :
    2 * power A a ≤ power A (a + 1) := by
  unfold power
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right hA (pow_nonneg (by linarith) _)

private theorem four_mul_Q_le {A : ℝ} (hA : 2 ≤ A) (a : ℕ) :
    4 * Q A a ≤ Q A (a + 2) := by
  have hp : 1 ≤ power A a := one_le_pow₀ (by linarith)
  have hdiff : 3 ≤ power A (a + 2) - power A a := by
    have h₁ := power_succ_absorb hA a
    have h₂ := power_succ_absorb hA (a + 1)
    linarith
  calc
    _ ≤ Real.exp (power A (a + 2) - power A a) * Q A a := by
      exact mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (power A (a + 2) - power A a)])
        (Real.exp_pos _).le
    _ = _ := by simp only [Q, ← Real.exp_add, sub_add_cancel]

/-- Lower the threshold for the second application while keeping its parameter
a fixed power of the initial parameter. -/
private theorem second_threshold {A : ℝ} (hA : 2 ≤ A) (d c : ℕ) :
    let τ := precision A (d + 1)
    0 < τ ∧ τ < 1 / 2 ∧ τ ≤ precision A d ∧
      power (inverseParameter τ) c ≤ power A ((d + 2) * c) := by
  intro τ
  have hp : 2 ≤ power A (d + 1) :=
    (by simpa [power] using hA : (2 : ℝ) ≤ power A 1).trans (power_mono hA (by omega))
  have hτ : τ = Real.exp (-power A (d + 1)) := precision_eq _ _
  have hparam : inverseParameter τ = 2 + power A (d + 1) := by
    rw [inverseParameter, hτ, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  refine ⟨by rw [hτ]; positivity, ?_, ?_, ?_⟩
  · have hh := Real.add_one_le_exp (power A (d + 1))
    rw [hτ, Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2)]
    linarith
  · rw [hτ, precision_eq]
    exact Real.exp_le_exp.mpr (neg_le_neg (power_mono hA (Nat.le_succ _)))
  · have hle : inverseParameter τ ≤ power A (d + 2) := by
      rw [hparam]
      linarith [power_succ_absorb hA (d + 1)]
    unfold power
    rw [pow_mul]
    exact pow_le_pow_left₀ (by rw [hparam]; positivity) hle _

private theorem product_test {s d m : ℕ} {G : NilpotentLieGroup.{0,0}}
    {M : FilteredNilmanifold G s} (B : AdaptedIntegralBasis M d)
    (q : M.AdaptedPolynomial) (F : M.Quotient → EuclideanSpace ℂ (Fin m))
    (a : Fin m) (B₀ : Nilsequence.{0,0} (s - 1))
    {A : ℝ} {e : ℕ} (hA : 2 ≤ A)
    (hd : ControlledCount A e d) (hd₀ : ControlledCount A e B₀.dimension)
    (hb : B.structureConstantsHeightAtMost (Q A e))
    (hb₀ : B₀.basis.structureConstantsHeightAtMost (Q A e))
    (hF : ControlledObservable B A e F) (hunit : IsUnitVectorObservable F)
    (hlip₀ : B₀.basis.LipschitzObservable B₀.observable)
    (hnorm₀ : B₀.basis.lipschitzNorm B₀.observable ≤ Q A e)
    (hsup₀ : ∀ x, ‖B₀.observable x‖ ≤ 1) :
    ∃ P : Nilsequence.{0,0} s,
      ControlledCount A (e + 2) P.dimension ∧
      P.basis.structureConstantsHeightAtMost (Q A (e + 2)) ∧
      P.basis.LipschitzObservable P.observable ∧
      P.basis.lipschitzNorm P.observable ≤ Q A (e + 2) ∧
      (∀ x, ‖P.observable x‖ ≤ 1) ∧
      ∀ n : ℤ, P.eval n =
        conjugate (F (QuotientGroup.mk (q.eval M (n : ℝ))) a) * B₀.eval n := by
  obtain ⟨X, Y, Bp, φ, π, π₀, _, _, _, _, hπ, hπ₀, hheight, hdist, _, hpoly⟩ :=
    CircleModel.product B B₀.basis
  obtain ⟨g, hg⟩ := hpoly q B₀.trajectory
  let U (x : M.Quotient) := conjugate (F x a)
  let V (x : Y.Quotient) := U (π x) * B₀.observable (π₀ x)
  have hdeg : max s (s - 1) = s := max_eq_left (Nat.sub_le ..)
  have result : ∃ P : Nilsequence.{0,0} (max s (s - 1)),
      ControlledCount A (e + 2) P.dimension ∧
      P.basis.structureConstantsHeightAtMost (Q A (e + 2)) ∧
      P.basis.LipschitzObservable P.observable ∧
      P.basis.lipschitzNorm P.observable ≤ Q A (e + 2) ∧
      (∀ x, ‖P.observable x‖ ≤ 1) ∧
      ∀ n : ℤ, P.eval n =
        conjugate (F (QuotientGroup.mk (q.eval M (n : ℝ))) a) * B₀.eval n := by
    obtain ⟨S, L, hS, hL, hSL, _, hFL⟩ := hF
    let L₀ := sInf (lipConstants B₀.basis B₀.observable)
    have hL₀ := optimal_lipConstant B₀.basis B₀.observable hlip₀
    change 0 ≤ L₀ ∧ ∀ x y, ‖B₀.observable x - B₀.observable y‖ ≤
      L₀ * B₀.basis.quotientDistance x y at hL₀
    have hsupNonneg : 0 ≤ ⨆ x, ‖B₀.observable x‖ := by
      have hbdd : BddAbove (Set.range (fun x => ‖B₀.observable x‖)) :=
        ⟨1, by rintro _ ⟨x, rfl⟩; exact hsup₀ x⟩
      exact (norm_nonneg (B₀.observable (QuotientGroup.mk 1))).trans
        (le_ciSup hbdd (QuotientGroup.mk 1))
    change (⨆ x, ‖B₀.observable x‖) + L₀ ≤ Q A e at hnorm₀
    have hU x : ‖U x‖ ≤ 1 := by
      change ‖(starRingEnd ℂ) (F x a)‖ ≤ 1
      rw [Complex.norm_conj]
      exact (PiLp.norm_apply_le (F x) a).trans_eq (hunit x)
    have hUlip x y : ‖U x - U y‖ ≤ L * B.quotientDistance x y := by
      change ‖(starRingEnd ℂ) (F x a) - (starRingEnd ℂ) (F y a)‖ ≤ _
      rw [← map_sub, Complex.norm_conj]
      exact (PiLp.norm_apply_le (F x - F y) a).trans (hFL x y)
    have hV x : ‖V x‖ ≤ 1 := by
      change ‖U (π x) * B₀.observable (π₀ x)‖ ≤ 1
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hU _)).trans (hsup₀ _)
    have hVlip x y : ‖V x - V y‖ ≤ (L + L₀) * Bp.quotientDistance x y := by
      let u := U (π x)
      let u' := U (π y)
      let v := B₀.observable (π₀ x)
      let v' := B₀.observable (π₀ y)
      change ‖u * v - u' * v'‖ ≤ _
      rw [show u * v - u' * v' = (u - u') * v + u' * (v - v') by ring]
      calc
        _ ≤ ‖(u - u') * v‖ + ‖u' * (v - v')‖ := norm_add_le _ _
        _ ≤ ‖u - u'‖ + ‖v - v'‖ := by
          rw [norm_mul, norm_mul]
          exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (hsup₀ _))
            (mul_le_of_le_one_left (norm_nonneg _) (hU _))
        _ ≤ L * Bp.quotientDistance x y + L₀ * Bp.quotientDistance x y :=
          add_le_add ((hUlip _ _).trans (mul_le_mul_of_nonneg_left (hdist x y).1 hL))
            ((hL₀.2 _ _).trans (mul_le_mul_of_nonneg_left (hdist x y).2 hL₀.1))
        _ = _ := (add_mul ..).symm
    have hLp : 0 ≤ L + L₀ := add_nonneg hL hL₀.1
    refine ⟨⟨X, Y, d + B₀.dimension, Bp, g, V⟩, ?_, ?_,
      ⟨L + L₀, hLp, hVlip⟩, ?_, hV, ?_⟩
    · change ((d + B₀.dimension : ℕ) : ℝ) ≤ power A (e + 2)
      rw [Nat.cast_add]
      have hsum : power A e + power A e ≤ power A (e + 1) := by
        simpa only [two_mul] using power_succ_absorb hA e
      exact (add_le_add hd hd₀).trans (hsum.trans (power_mono hA (by omega)))
    · have hQ : 1 ≤ Q A (e + 2) := Real.one_le_exp_iff.mpr (pow_nonneg (by linarith) _)
      have hle : Q A e ≤ Q A (e + 2) := Real.exp_le_exp.mpr (power_mono hA (by omega))
      exact hheight _ hQ (height_mono hb hle) (height_mono hb₀ hle)
    · change Bp.lipschitzNorm V ≤ _
      unfold AdaptedIntegralBasis.lipschitzNorm
      have hSup : (⨆ x, ‖V x‖) ≤ 1 := ciSup_le hV
      have hInf : sInf (lipConstants Bp V) ≤ L + L₀ :=
        csInf_le ⟨0, fun _ h => h.1⟩ ⟨hLp, hVlip⟩
      change (⨆ x, ‖V x‖) + sInf (lipConstants Bp V) ≤ _
      have hQ : 1 ≤ Q A e := Real.one_le_exp_iff.mpr (pow_nonneg (by linarith) _)
      exact (by linarith : (⨆ x, ‖V x‖) + sInf (lipConstants Bp V) ≤ 4 * Q A e).trans
        (four_mul_Q_le hA e)
    · intro n
      change U (π (QuotientGroup.mk (g.eval Y (n : ℝ)))) *
        B₀.observable (π₀ (QuotientGroup.mk (g.eval Y (n : ℝ)))) = _
      rw [hπ, hπ₀, hg]
      rfl
  rw [hdeg] at result
  exact result

private theorem inverse_succ (reduce : RealizeSpec.postReductionFromConstantStatement)
    (last : LastCSSpec.statement) {s : ℕ} (hs : 2 ≤ s) (low : InverseAtOrder.{0,0} s) :
    InverseAtOrder.{0,0} (s + 1) := by
  have ht : 1 ≤ s - 1 := by omega
  have ts : s - 1 + 1 = s := by omega
  obtain ⟨r, hr⟩ := Rank.initializeRank s hs low
  obtain ⟨p, lp, hp⟩ := reduce (s - 1) r ht
  obtain ⟨d, ld, hd⟩ := last (s - 1) s p ht
  obtain ⟨c, hc⟩ := low
  -- This exponent covers the lower-order length bound after changing the threshold.
  let b := (d + 2) * c
  let e := r + lp + ld + d + b
  refine ⟨e + 2, ?_⟩
  intro δ hδ hhalf A N hN f hf hU
  have hA : 2 ≤ A := inverseParameter_ge_two hδ hhalf
  have hrle : r ≤ e + 2 := by dsimp [e]; omega
  have hple : lp ≤ e + 2 := by dsimp [e]; omega
  have hdle : ld ≤ e + 2 := by dsimp [e]; omega
  have hde : d ≤ e := by dsimp [e]; omega
  have hbe : b ≤ e := by dsimp [e]; omega
  obtain ⟨H, φ, hH, hDense, hφ, hFour, hOne, hRes⟩ :=
    hr δ hδ hhalf N (length_mono hA hrle hN) f hf hU
  have hRank : InvCommonModelSpec.RankCorrelationOn A r N (s - 1) f H φ :=
    ⟨ht, hf, hH, hDense, hφ, hFour, hRes⟩
  obtain ⟨K, ψ, _, hψ, _hclass, hPost⟩ :=
    hp A N f H φ hA (length_mono hA hple hN) hRank hOne
  have hψ' : ψ.ambientDegree ≤ s := by simpa only [ts] using hψ
  have hDiag := hd A N f K ψ hA (length_mono hA hdle hN) hψ' hPost
  rw [ts] at hDiag
  obtain ⟨G, M, dim, m, B, q, F, a, hdim, hBasis, hF, hunit, hU'⟩ := hDiag
  let f' : IntegerSequence := fun n => f n * F (QuotientGroup.mk (q.eval M (n : ℝ))) a
  have hf' : OneBoundedOnSegment N f' := by
    intro n hn
    change ‖f n * F (QuotientGroup.mk (q.eval M ((n : ℤ) : ℝ))) a‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf n hn)).trans
      ((PiLp.norm_apply_le (F _) a).trans_eq (hunit _))
  let τ := precision A (d + 1)
  obtain ⟨hτ, hτhalf, hτle, hsize⟩ := second_threshold hA d c
  have hpow : power (inverseParameter τ) c ≤ power A e :=
    hsize.trans (power_mono hA hbe)
  have hlen : LongEnough (inverseParameter τ) c N :=
    ⟨hN.1, hpow.trans ((power_mono hA (Nat.le_add_right e 2)).trans hN.2)⟩
  obtain ⟨B₀, hdim₀, hBasis₀, hLip₀, hNorm₀, hSup₀, hCorr₀⟩ :=
    hc τ hτ hτhalf N hlen f' hf' (hτle.trans hU')
  have hQd : Q A d ≤ Q A e := Real.exp_le_exp.mpr (power_mono hA hde)
  have hQ₀ : Q (inverseParameter τ) c ≤ Q A e := Real.exp_le_exp.mpr hpow
  have hFe : ControlledObservable B A e F := by
    obtain ⟨S, L, hS, hL, hSL, hSup, hLip⟩ := hF.2
    exact ⟨S, L, hS, hL, hSL.trans hQd, hSup, hLip⟩
  obtain ⟨P, hdimP, hBasisP, hLipP, hNormP, hSupP, hEval⟩ :=
    product_test B q F a B₀ hA (hdim.trans (power_mono hA hde)) (hdim₀.trans hpow)
      (height_mono hBasis hQd) (height_mono hBasis₀ hQ₀) hFe hunit hLip₀ (hNorm₀.trans hQ₀) hSup₀
  rw [Nat.add_sub_cancel]
  refine ⟨P, hdimP, hBasisP, hLipP, hNormP, hSupP, ?_⟩
  have hcorr : ∀ n : ℕ, f n * conjugate (P.eval n) = f' n * conjugate (B₀.eval n) := by
    intro n
    rw [hEval]
    simp only [f', conjugate, star_mul, star_star]
    rw [mul_comm (star (B₀.eval (n : ℤ))), mul_assoc]
  rw [show (fun n : ℕ => f n * conjugate (P.eval n)) =
    (fun n : ℕ => f' n * conjugate (B₀.eval n)) from funext hcorr]
  exact (Real.exp_le_exp.mpr (neg_le_neg
    (hpow.trans (power_mono hA (Nat.le_add_right e 2))))).trans hCorr₀

theorem inverse_conditional (reduce : RealizeSpec.postReductionFromConstantStatement)
    (last : LastCSSpec.statement) : GowersInverseSpec.inverseStatement := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact InvBaseCase.inverseU2
  | succ s hs ih => exact inverse_succ reduce last hs ih

/-- The interval inverse theorem at every order at least two. -/
theorem inverse : GowersInverseSpec.inverseStatement :=
  inverse_conditional Realize.postReductionFromConstant LastCS.lastCS

/-- Result I's single logarithmic bound follows by increasing the exponent
by two at the same fixed order. -/
theorem logarithmicComplexity {j : ℕ} (hj : 2 ≤ j) :
    ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      let A := inverseParameter δ
      ∀ N : ℕ, LongEnough A C N → ∀ f : IntegerSequence, OneBoundedOnSegment N f →
        δ ≤ CubeSpec.intervalGowers j ⟨0, (N : ℝ)⟩ f →
        ∃ (B : Nilsequence.{0,0} (j - 1)) (M : ℝ), ControlledCount A C B.dimension ∧
          B.basis.structureConstantsHeightAtMost M ∧
          B.basis.LipschitzObservable B.observable ∧
          Real.log (2 + M + B.basis.lipschitzNorm B.observable) ≤ power A C ∧
          (∀ x, ‖B.observable x‖ ≤ 1) ∧
          Real.exp (-power A C) ≤ ‖finiteAverage (initialSegment N) (fun n =>
            f n * conjugate (B.eval n))‖ := by
  obtain ⟨c, hc⟩ := inverse j hj
  refine ⟨c + 2, ?_⟩
  intro δ hδ hhalf A N hN f hf hU
  have hA : 2 ≤ A := inverseParameter_ge_two hδ hhalf
  have hpow := power_mono hA (Nat.le_add_right c 2)
  obtain ⟨B, hD, hB, hLip, hNorm, hSup, hCorr⟩ :=
    hc δ hδ hhalf N (length_mono hA (Nat.le_add_right c 2) hN) f hf hU
  refine ⟨B, Q A c, hD.trans hpow, hB, hLip, ?_, hSup,
    (Real.exp_le_exp.mpr (neg_le_neg hpow)).trans hCorr⟩
  have hQ : 1 ≤ Q A c := Real.one_le_exp_iff.mpr (pow_nonneg (by linarith) _)
  have hNorm₀ : 0 ≤ B.basis.lipschitzNorm B.observable := by
    have hbdd : BddAbove (Set.range (fun x => ‖B.observable x‖)) :=
      ⟨1, by rintro _ ⟨x, rfl⟩; exact hSup x⟩
    have hSup₀ : 0 ≤ ⨆ x, ‖B.observable x‖ :=
      (norm_nonneg (B.observable (QuotientGroup.mk 1))).trans (le_ciSup hbdd (QuotientGroup.mk 1))
    exact add_nonneg hSup₀ (optimal_lipConstant B.basis B.observable hLip).1
  calc
    _ ≤ Real.log (Q A (c + 2)) := by
      apply Real.log_le_log (by linarith)
      exact (by linarith : 2 + Q A c + B.basis.lipschitzNorm B.observable ≤ 4 * Q A c).trans
        (four_mul_Q_le hA c)
    _ = _ := Real.log_exp _

end

end LocalUniformity.GowersInverse
