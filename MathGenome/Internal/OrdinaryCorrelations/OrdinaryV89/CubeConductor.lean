import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubeConductor
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubeFactors
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LargePrime
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.FixedPrime
import Mathlib.Data.Nat.Prime.Factorial

open scoped BigOperators Topology
open Filter
open LocalUniformity

namespace OrdinaryV89.CubeConductor

noncomputable section

abbrev localProductMean {j q : ℕ} (ξ : DirichletCharacter ℂ q) (f : ArithmeticSequence)
    (τ R : ℝ) (z : ℕ → ℂ) (N : ℕ) : ℝ :=
  CubeConductorSpec.localProductMean (j := j) ξ f τ R z N

private theorem mean_le_prime {j N q p : ℕ} [NeZero q] [hp : Fact p.Prime]
    (ξ : DirichletCharacter ℂ q) (f : ArithmeticSequence) (hf : OneBounded f)
    (τ R : ℝ) (z : ℕ → ℂ) (hz : ∀ r ∈ primesUpTo R, ‖z r‖ ≤ 1)
    (hpR : (p : ℝ) ≤ R) :
    localProductMean (j := j) ξ f τ R z N ≤
      FixedPrimeSpec.meanLocalNorm (j := j) p N (PadicSpec.localFactor ξ f τ p (z p)) := by
  classical
  let S := PadicSpec.cutoffPrimes R
  have hpMem : p ∈ primesUpTo R := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp.out.one_lt.le, (Nat.le_floor_iff' hp.out.ne_zero).mpr hpR⟩, hp.out⟩
  have hpCutoff : (⟨p, hp.out⟩ : {r : ℕ // r.Prime}) ∈ S :=
    Finset.mem_map.mpr ⟨⟨p, hpMem⟩, Finset.mem_attach _ _, rfl⟩
  let p₀ : S := ⟨⟨p, hp.out⟩, hpCutoff⟩
  apply Finset.expect_le_expect
  intro c _
  let g (r : S) : ℝ :=
    let : Fact r.val.val.Prime := ⟨r.val.property⟩
    ‖PadicSpec.localCubeIntegral r.val.val
      (PadicSpec.localFactor ξ f τ r.val.val (z r.val.val)) c‖
  have hg (r : S) : g r ≤ 1 := by
    let : Fact r.val.val.Prime := ⟨r.val.property⟩
    obtain ⟨s, _, hs⟩ := Finset.mem_map.mp r.property
    have hr : r.val.val ∈ primesUpTo R := (congrArg Subtype.val hs) ▸ s.property
    exact (CubeFactors.local_cube_bound ξ f hf τ r.val.val (z r.val.val) (hz _ hr) c).2
  change (∏ r : S, g r) ≤ g p₀
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ p₀)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun r _ => hg r))

private theorem large_prime_small_mean (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℕ, ∀ (N : ℕ), T ≤ N →
      ∀ {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q), ξ.IsPrimitive →
      ∀ (f : ArithmeticSequence), OneBounded f → Multiplicative f →
      ∀ (τ : ℝ) (p : ℕ) [Fact p.Prime], T ≤ p → p ∣ q →
      ∀ z : ℂ, ‖z‖ ≤ 1 →
      FixedPrimeSpec.meanLocalNorm (j := j) p N (PadicSpec.localFactor ξ f τ p z) < δ := by
  obtain ⟨D, hD, hlarge⟩ := LargePrime.large_prime j
  have hδD : 0 < δ / (4 * D) := by positivity
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hsmall := (hinv.eventually_lt_const hδD).and (hsqrt.eventually_lt_const hδD)
  obtain ⟨U, hU⟩ := eventually_atTop.mp hsmall
  refine ⟨max 1 U, ?_⟩
  intro N hN q hq ξ hξ f hf hfm τ p hp hpT hpq z hz
  have hNpos : 0 < N := Nat.zero_lt_one.trans_le ((le_max_left _ _).trans hN)
  have hfn : ∃ n : ℕ, 0 < n ∧ f n ≠ 0 := ⟨1, Nat.one_pos, hfm.1.symm ▸ one_ne_zero⟩
  unfold FixedPrimeSpec.meanLocalNorm finiteAverage
  rw [Finset.expect_eq_sum_div_card]
  refine (hlarge N hNpos ξ hξ f hf hfm.2 hfn τ p hpq z hz).trans_lt ?_
  have hN' := (hU N ((le_max_right _ _).trans hN)).1
  have hp' := hU p ((le_max_right _ _).trans hpT)
  have hterm : (if q.factorization p = 1 then D / Real.sqrt (p : ℝ) else 0) ≤
      D * (Real.sqrt (p : ℝ))⁻¹ := by
    split_ifs
    · rw [div_eq_mul_inv]
    · positivity
  calc
    _ ≤ D * ((N : ℝ)⁻¹ + (p : ℝ)⁻¹ + (Real.sqrt (p : ℝ))⁻¹) := by
      simp only [mul_add]
      exact add_le_add_right hterm _
    _ < δ := by
      have h₁ := (lt_div_iff₀ (show 0 < 4 * D by positivity)).mp hN'
      have h₂ := (lt_div_iff₀ (show 0 < 4 * D by positivity)).mp hp'.1
      have h₃ := (lt_div_iff₀ (show 0 < 4 * D by positivity)).mp hp'.2
      rw [mul_add, mul_add]
      linarith only [h₁, h₂, h₃, hδ]

theorem boundedConductor : CubeConductorSpec.boundedConductorStatement := by
  classical
  intro j hj δ hδ
  obtain ⟨T, hlarge⟩ := large_prime_small_mean j hδ
  let S := (Finset.range T).filter Nat.Prime
  have hfixed (p : S) :
      letI : Fact (p : ℕ).Prime := ⟨(Finset.mem_filter.mp p.property).2⟩
      ∃ E M : ℕ,
        ∀ {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q), ξ.IsPrimitive →
          E ≤ q.factorization p →
        ∀ N : ℕ, M ≤ N →
        ∀ (f : ArithmeticSequence), OneBounded f →
        ∀ (τ : ℝ) (z : ℂ), ‖z‖ ≤ 1 →
          FixedPrimeSpec.meanLocalNorm (j := j) p N (PadicSpec.localFactor ξ f τ p z) < δ :=
    letI : Fact (p : ℕ).Prime := ⟨(Finset.mem_filter.mp p.property).2⟩
    FixedPrime.fixed_prime j hj p δ hδ
  choose exponent length hsmall using hfixed
  let E := (Finset.univ : Finset S).sup exponent
  let N₀ := max T ((Finset.univ : Finset S).sup length)
  let Q := T.factorial ^ E
  have hQ : 0 < Q := pow_pos (Nat.factorial_pos T) E
  refine ⟨Q, N₀, hQ, ?_⟩
  intro N hN q hq ξ hξ f hf hfm τ R hqR z hz hmean
  rw [show ξ.conductor = q from hξ]
  apply Nat.le_of_dvd hQ
  apply (Nat.factorization_le_iff_dvd (NeZero.ne q) hQ.ne').mp
  intro p
  by_cases hpzero : q.factorization p = 0
  · simp [hpzero]
  have hpMem : p ∈ q.primeFactors := by
    simpa only [← Nat.support_factorization, Finsupp.mem_support_iff] using hpzero
  obtain ⟨hp, hpq, _⟩ := Nat.mem_primeFactors.mp hpMem
  let : Fact p.Prime := ⟨hp⟩
  have hpR : (p : ℝ) ≤ R :=
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hpq)).trans hqR
  have hzp : ‖z p‖ ≤ 1 := hz p (Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, (Nat.le_floor_iff' hp.ne_zero).mpr hpR⟩, hp⟩)
  have hlower := hmean.trans (mean_le_prime ξ f hf τ R z hz hpR)
  have hpT : p < T := by
    by_contra! hTp
    exact (hlarge N ((le_max_left _ _).trans hN) ξ hξ f hf hfm τ p hTp hpq (z p) hzp).not_ge hlower
  let r : S := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpT, hp⟩⟩
  have hrN : length r ≤ N := (Finset.le_sup (f := length) (Finset.mem_univ r)).trans
    ((le_max_right _ _).trans hN)
  have hre : q.factorization p < exponent r := by
    by_contra! he
    exact (hsmall r ξ hξ he N hrN f hf τ (z p) hzp).not_ge hlower
  have hpE : q.factorization p ≤ E :=
    hre.le.trans (Finset.le_sup (f := exponent) (Finset.mem_univ r))
  have hfac : 1 ≤ T.factorial.factorization p := Nat.Prime.factorization_pos_of_dvd hp
    (Nat.factorial_ne_zero T) (Nat.dvd_factorial hp.pos hpT.le)
  change q.factorization p ≤ (T.factorial ^ E).factorization p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact hpE.trans (by simpa using Nat.mul_le_mul_left E hfac)

theorem boundedConductorOfFactorProduct :
    CubeConductorSpec.boundedConductorOfFactorProductStatement := by
  classical
  intro j hj δ hδ
  obtain ⟨Q, N₀, hQ, hbound⟩ := boundedConductor j hj δ hδ
  refine ⟨Q, N₀, hQ, ?_⟩
  intro N hN f hf hfm X hX a ha z hz hmean
  have hlevel : ((a.xi.level : ℕ) : ℝ) ≤ modelCutoff X := by
    rwa [← a.xi.primitive]
  apply hbound N hN a.xi.character a.xi.primitive f hf hfm a.tau (modelCutoff X) hlevel z hz
  refine hmean.trans ?_
  apply Finset.expect_le_expect
  intro c hc
  apply mul_le_of_le_one_left
  · exact Finset.prod_nonneg fun _ _ => norm_nonneg _
  · exact CubeFactors.real_factor_bound hX hc a.tau

end
end OrdinaryV89.CubeConductor
