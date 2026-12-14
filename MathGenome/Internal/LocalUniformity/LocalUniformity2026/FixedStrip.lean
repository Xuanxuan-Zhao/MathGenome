import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.FixedStrip
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZReciprocal
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZPeriodic
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSplit
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZReciprocal
namespace LocalUniformity.Eisenstein.FixedStrip

open ZZetaSpec
open ZReciprocalSpec (ExcludesConductor)
open private rationalPrime above_iff from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSplit

private theorem existsExclusions (q : ℕ) [NeZero q] :
    ∃ (D : Finset ℕ) (T : Finset PrimeIdeal) (S : Set (Ideal Integer)),
      ZSplit.Admissible q D ∧ ZSplit.Deletes D T ∧
      S = (fun P : PrimeIdeal => P.val.val) '' (↑T : Set PrimeIdeal) ∧
      ValidExclusions ∅ S ∧ ExcludesConductor q S := by
  classical
  let D : Finset ℕ := insert 2 (insert 3 q.primeFactors)
  have hD : ZSplit.Admissible q D := by
    refine ⟨?_, by simp [D], by simp [D], ?_⟩
    · intro p hp
      simp only [D, Finset.mem_insert] at hp
      rcases hp with rfl | rfl | hp
      · exact Nat.prime_two
      · exact Nat.prime_three
      · exact Nat.prime_of_mem_primeFactors hp
    · intro p hp
      simp [D, hp]
  obtain ⟨T, hT⟩ := ZSplit.deletion_sets D hD.1
  let S := (fun P : PrimeIdeal => P.val.val) '' (↑T : Set PrimeIdeal)
  refine ⟨D, T, S, hD, hT, rfl, ?_, ?_⟩
  · refine ⟨by simp, T.finite_toSet.image _, ?_, ?_⟩
    · rintro P ⟨Q, _, rfl⟩
      exact ⟨Q.val.property, Q.property⟩
    · intro P hP hprime h
      let Q : PrimeIdeal := ⟨⟨P, hP⟩, hprime⟩
      refine ⟨Q, (hT Q).mpr ?_, rfl⟩
      rcases h with h | h | h
      · exact ⟨2, hD.2.1, h⟩
      · exact ⟨3, hD.2.2.1, h⟩
      · simp at h
  · intro P hP hprime h
    let Q : PrimeIdeal := ⟨⟨P, hP⟩, hprime⟩
    let p := rationalPrime Q
    have hm : (q : Integer) ∈ P := h (Ideal.subset_span (by simp))
    have hmod : (q : Integer ⧸ P) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
      exact hm
    have hd : p.val ∣ q := (ringChar.spec (Integer ⧸ P) q).mp hmod
    have hp : p.val ∈ q.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨p.property, hd, NeZero.ne q⟩
    exact ⟨Q, (hT Q).mpr ⟨p.val, hD.2.2.2 hp, (above_iff p Q).mpr rfl⟩, rfl⟩

private theorem weight_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : Finset PrimeIdeal) :
    ZReciprocalSpec.goodNormWeight
      ((fun P : PrimeIdeal => P.val.val) '' (↑T : Set PrimeIdeal)) χ =
      ZSplit.normWeight χ T := by
  classical
  funext I
  have hgood :
      IsGood ((fun P : PrimeIdeal => P.val.val) '' (↑T : Set PrimeIdeal)) I.val ↔
        ∀ P ∈ T, ¬ I.val ≤ P.val.val := by
    constructor
    · intro h P hP
      exact h P.val.val ⟨P, hP, rfl⟩
    · rintro h _ ⟨P, hP, rfl⟩
      exact h P hP
  unfold ZReciprocalSpec.goodNormWeight ZSplit.normWeight excludedWeight
  rw [if_congr hgood rfl rfl]
  split_ifs <;> simp [ZReciprocalSpec.normWeight, characterSequence]

private def strip : Set ℂ := halfPlane (47 / 48)

private theorem strip_pos {s : ℂ} (hs : s ∈ strip) : 0 < s.re :=
  (show (0 : ℝ) < 47 / 48 by norm_num).trans hs

private theorem regularize {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ F B : ℂ → ℂ, AnalyticOnNhd ℂ F strip ∧ AnalyticOnNhd ℂ B strip ∧
      ∀ s ∈ strip, (s ≠ 1 ∨ χ ≠ 1) →
        F s = B s * χ.LFunction s ∧ B s ≠ 0 := by
  have hopen : IsOpen strip := Complex.isOpen_re_gt _
  by_cases hχ : χ = 1
  · subst χ
    obtain ⟨F, hF, heq, _⟩ := LocalUniformity.ZPeriodic.principalSimplePole q
    refine ⟨F, fun s => s - 1, ?_, ?_, ?_⟩
    · exact (show DifferentiableOn ℂ F strip from
        fun s hs => (hF s (strip_pos hs)).differentiableWithinAt).analyticOnNhd hopen
    · have hd : Differentiable ℂ (fun s : ℂ => s - 1) := by fun_prop
      exact hd.differentiableOn.analyticOnNhd hopen
    · intro s hs h
      have hs1 := h.resolve_right (not_not_intro rfl)
      exact ⟨heq s (strip_pos hs) hs1, sub_ne_zero.mpr hs1⟩
  · refine ⟨χ.LFunction, fun _ => 1, ?_, analyticOnNhd_const, ?_⟩
    · have hd : DifferentiableOn ℂ χ.LFunction strip := fun s _ =>
        (χ.differentiableAt_LFunction s (.inr hχ)).differentiableWithinAt
      exact hd.analyticOnNhd hopen
    · intro s _ _
      simp

theorem nonvanishing_conditional
    (hcontinuation : ZReciprocalSpec.continuationStatement)
    (hcutoff : ZReciprocalSpec.cutoffStatement)
    (hreciprocal : ZReciprocalSpec.eulerReciprocalStatement) :
    FixedStripSpec.nonvanishingStatement := by
  intro q _ χ hχ s hs hregular
  obtain ⟨D, T, S, hD, hT, hS, hvalid, hcond⟩ := existsExclusions q
  obtain ⟨w, hw⟩ := hcutoff
  obtain ⟨M, hm, ξ, _, _, _, _, hR, hRseries⟩ :=
    hcontinuation q χ ∅ S hvalid hcond w hw
  let R (z : ℂ) := ∑' l : ℕ, ZReciprocalSpec.dyadicTerm S ξ w l z
  let ψ := χ.mul ZSplit.psi
  obtain ⟨F, B, hF, hB, heF⟩ := regularize χ
  obtain ⟨G, C, hG, hC, heG⟩ := regularize ψ
  obtain ⟨hA, _⟩ := ZSplit.multiplier_regular χ D hD.1
  have hweight : ZReciprocalSpec.goodNormWeight S χ = ZSplit.normWeight χ T := by
    rw [hS]
    exact weight_eq χ T
  have hprime : ∀ P ∈ S, (P : Ideal Integer).IsPrime :=
    fun P hp => (hvalid.2.2.1 P hp).2
  -- Clear the possible poles so the identity extends across the entire half-plane.
  have hright : ∀ z : ℂ, 1 < z.re →
      F z * G z * ZSplit.multiplier χ D z * R z = B z * C z := by
    intro z hz
    have hzstrip : z ∈ strip := (show (47 / 48 : ℝ) < 1 by norm_num).trans hz
    have hz1 : z ≠ 1 := by rintro rfl; norm_num at hz
    obtain ⟨_, hn, hrec⟩ := hreciprocal q χ S z hprime hz
    rw [hweight, (ZSplit.factorization χ hχ D T hD hT z hz).2] at hn hrec
    dsimp only [R]
    rw [hRseries z hz, hrec, (heF z hzstrip (.inl hz1)).1, (heG z hzstrip (.inl hz1)).1]
    change (B z * χ.LFunction z) * (C z * ψ.LFunction z) *
        ZSplit.multiplier χ D z * _ = _
    calc
      _ = (B z * C z) *
          ((χ.LFunction z * ψ.LFunction z * ZSplit.multiplier χ D z) *
            (χ.LFunction z * ψ.LFunction z * ZSplit.multiplier χ D z)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hn, mul_one]
  have heq : Set.EqOn (fun z => F z * G z * ZSplit.multiplier χ D z * R z)
      (fun z => B z * C z) strip := by
    have hA' : AnalyticOnNhd ℂ (ZSplit.multiplier χ D) strip :=
      hA.mono fun _ hs => strip_pos hs
    refine (((hF.mul hG).mul hA').mul hR).eqOn_of_preconnected_of_eventuallyEq
      (hB.mul hC) (convex_halfSpace_gt Complex.reCLM.isLinear _).isPreconnected
      (z₀ := (2 : ℂ)) (by change (47 / 48 : ℝ) < (2 : ℂ).re; norm_num) ?_
    have hn : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
      (Complex.isOpen_re_gt 1).mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)
    filter_upwards [hn] with z hz using hright z hz
  by_cases hpole : s ≠ 1 ∨ ψ ≠ 1
  · obtain ⟨hf, hb⟩ := heF s hs hregular.symm
    have hc := (heG s hs hpole).2
    intro hz
    have h := heq hs
    change F s * G s * ZSplit.multiplier χ D s * R s = B s * C s at h
    rw [hf, hz, mul_zero, zero_mul, zero_mul, zero_mul] at h
    exact (mul_ne_zero hb hc) h.symm
  · push Not at hpole
    rw [hpole.1]
    exact ((ZSplit.companion_at_one χ hχ).2 hpole.2).2.2

end LocalUniformity.Eisenstein.FixedStrip

theorem _root_.«LocalUniformity».«Eisenstein».«FixedStrip».«nonvanishing» : _root_.«LocalUniformity».«Eisenstein».«FixedStripSpec».«nonvanishingStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«FixedStrip».«nonvanishing_conditional» (@_root_.«LocalUniformity».«Eisenstein».«ZReciprocal».«continuation») (@_root_.«LocalUniformity».«Eisenstein».«ZReciprocal».«cutoff») (@_root_.«LocalUniformity».«Eisenstein».«ZReciprocal».«eulerReciprocal»)
