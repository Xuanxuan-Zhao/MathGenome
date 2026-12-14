import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Conductor
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LargePrime
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.FixedPrime
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CubePhase
import Mathlib.Data.Nat.Prime.Factorial

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.MainProd
open Filter
open scoped BigOperators Topology

namespace LocalUniformity.Conductor

private theorem mem_cutoffPrimes {R : ℝ} {p : ℕ} (hp : p.Prime)
    (hle : (p : ℝ) ≤ R) : (⟨p, hp⟩ : {p : ℕ // p.Prime}) ∈ PadicSpec.cutoffPrimes R := by
  have hpR : p ∈ primesUpTo R := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, (Nat.le_floor_iff' hp.ne_zero).mpr hle⟩, hp⟩
  exact Finset.mem_map.mpr ⟨⟨p, hpR⟩, Finset.mem_attach _ _, rfl⟩

/-- In the positive product mean, retaining just one prime can only increase the mean. -/
private theorem factorProductMean_le_local {j : ℕ} (f : ArithmeticSequence)
    (hf : OneBounded f) (X : ℝ) (hX : 0 < X) (a : ModelPair) (L p : ℕ)
    [hp : Fact p.Prime] (hpR : (p : ℝ) ≤ modelCutoff X) :
    MainProdSpec.factorProductMean (j := j) f X a (fun _ => 0) L ≤
      FixedPrimeSpec.meanLocalNorm (j := j) p L
        (PadicSpec.localFactor a.xi.character f a.tau p 0) := by
  classical
  let S := PadicSpec.cutoffPrimes (modelCutoff X)
  let p₀ : S := ⟨⟨p, hp.out⟩, mem_cutoffPrimes hp.out hpR⟩
  unfold MainProdSpec.factorProductMean FixedPrimeSpec.meanLocalNorm finiteAverage
  apply Finset.expect_le_expect
  intro c hc
  let g (r : S) : ℝ := ‖@PadicSpec.localCubeIntegral j r.val.val ⟨r.val.property⟩
    (@PadicSpec.localFactor _ a.xi.character f a.tau r.val.val ⟨r.val.property⟩ 0) c‖
  have hg (r : S) : g r ≤ 1 := by
    let : Fact r.val.val.Prime := ⟨r.val.property⟩
    exact (Padic.local_cube _ _
      (Padic.local_factor_measurable a.xi.character f a.tau r.val.val 0)
      (Padic.local_factor_bound a.xi.character f hf a.tau r.val.val 0 (by simp)) c).2
  have hprod : 0 ≤ ∏ r : S, g r := Finset.prod_nonneg fun _ _ => norm_nonneg _
  change ‖CubePhaseSpec.realFactor X a.tau c‖ * (∏ r : S, g r) ≤ g p₀
  calc
    _ ≤ ∏ r : S, g r :=
      mul_le_of_le_one_left hprod (CubePhase.norm_realFactor_le_one hX hc a.tau)
    _ = (∏ r ∈ Finset.univ.erase p₀, g r) * g p₀ :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ p₀)).symm
    _ ≤ g p₀ := mul_le_of_le_one_left (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun r _ => hg r))

private theorem large_prime_cutoff (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℕ, 0 < T ∧
      ∀ L : ℕ, T ≤ L →
      ∀ {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q), ξ.IsPrimitive →
      ∀ (f : ArithmeticSequence), OneBounded f → CoprimeMultiplicative f →
      (∃ n : ℕ, 0 < n ∧ f n ≠ 0) →
      ∀ (τ : ℝ) (p : ℕ) [Fact p.Prime], T ≤ p → p ∣ q →
        FixedPrimeSpec.meanLocalNorm (j := j) p L (PadicSpec.localFactor ξ f τ p 0) < δ := by
  obtain ⟨D, hD, hlarge⟩ := LargePrime.large_prime j
  have htol : 0 < δ / (4 * D) := by positivity
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hinv.eventually_lt_const htol)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hsqrt.eventually_lt_const htol)
  let T := max 1 (max T₁ T₂)
  have hT : 0 < T := Nat.zero_lt_one.trans_le (le_max_left _ _)
  have hT₁T : T₁ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT₂T : T₂ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨T, hT, ?_⟩
  intro L hL q hq ξ hξ f hf hfm hfn τ p hp hpT hpq
  have hest := hlarge L (hT.trans_le hL) ξ hξ f hf hfm hfn τ p hpq 0 (by simp)
  have hterm : (if q.factorization p = 1 then D / Real.sqrt (p : ℝ) else 0) ≤
      D * (Real.sqrt (p : ℝ))⁻¹ := by
    split_ifs
    · rw [div_eq_mul_inv]
    · positivity
  unfold FixedPrimeSpec.meanLocalNorm finiteAverage
  rw [Finset.expect_eq_sum_div_card]
  refine hest.trans_lt ?_
  have h₁ := (lt_div_iff₀ (show 0 < 4 * D by positivity)).mp (hT₁ L (hT₁T.trans hL))
  have h₂ := (lt_div_iff₀ (show 0 < 4 * D by positivity)).mp (hT₁ p (hT₁T.trans hpT))
  have h₃ := (lt_div_iff₀ (show 0 < 4 * D by positivity)).mp (hT₂ p (hT₂T.trans hpT))
  rw [mul_add]
  linarith only [h₁, h₂, h₃, hterm, hδ]

/-- Uniform exclusion of large primes and of large exponents at the remaining primes. -/
private theorem conductor_le_of_local_means (j : ℕ) (hj : 2 ≤ j) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q L₀ : ℕ, 1 ≤ Q ∧
      ∀ (L : ℕ), L₀ ≤ L →
      ∀ {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q), ξ.IsPrimitive →
      ∀ (f : ArithmeticSequence), OneBounded f → CoprimeMultiplicative f →
      (∃ n : ℕ, 0 < n ∧ f n ≠ 0) →
      ∀ τ : ℝ,
        (∀ p : ℕ, ∀ [Fact p.Prime], p ∣ q →
          δ ≤ FixedPrimeSpec.meanLocalNorm (j := j) p L (PadicSpec.localFactor ξ f τ p 0)) →
        q ≤ Q := by
  classical
  obtain ⟨T, _, hlarge⟩ := large_prime_cutoff j hδ
  let S := (Finset.range T).filter Nat.Prime
  have hfixed (p : S) :
      letI : Fact (p : ℕ).Prime := ⟨(Finset.mem_filter.mp p.property).2⟩
      ∃ E N₀ : ℕ,
        ∀ {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q), ξ.IsPrimitive →
          E ≤ q.factorization p →
        ∀ L : ℕ, N₀ ≤ L →
        ∀ (f : ArithmeticSequence), OneBounded f →
        ∀ τ : ℝ,
          FixedPrimeSpec.meanLocalNorm (j := j) p L (PadicSpec.localFactor ξ f τ p 0) < δ := by
    let : Fact (p : ℕ).Prime := ⟨(Finset.mem_filter.mp p.property).2⟩
    obtain ⟨E, N₀, h⟩ := FixedPrime.fixed_prime j hj p δ hδ
    exact ⟨E, N₀, fun ξ hξ he L hL f hf τ => h ξ hξ he L hL f hf τ 0 (by simp)⟩
  choose e n hsmall using hfixed
  let E := (Finset.univ : Finset S).sup e
  let L₀ := max T ((Finset.univ : Finset S).sup n)
  let Q := T.factorial ^ E
  have hQ : 0 < Q := pow_pos (Nat.factorial_pos _) _
  refine ⟨Q, L₀, hQ, ?_⟩
  intro L hL q hq ξ hξ f hf hfm hfn τ hmean
  have hprime (p : ℕ) (hp : p.Prime) (hd : p ∣ q) : p < T ∧ q.factorization p ≤ E := by
    let : Fact p.Prime := ⟨hp⟩
    have hlower := hmean p hd
    have hpT : p < T := by
      by_contra! hh
      exact (hlarge L ((le_max_left _ _).trans hL) ξ hξ f hf hfm hfn τ p hh hd).not_ge hlower
    let r : S := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpT, hp⟩⟩
    have hnL : n r ≤ L := (Finset.le_sup (f := n) (Finset.mem_univ r)).trans
      ((le_max_right _ _).trans hL)
    have heE : e r ≤ E := Finset.le_sup (f := e) (Finset.mem_univ r)
    have heq : q.factorization p < e r := by
      by_contra! he
      exact (hsmall r ξ hξ he L hnL f hf τ).not_ge hlower
    exact ⟨hpT, heq.le.trans heE⟩
  apply Nat.le_of_dvd hQ
  apply (Nat.factorization_le_iff_dvd (NeZero.ne q) hQ.ne').mp
  intro p
  by_cases hpzero : q.factorization p = 0
  · simp [hpzero]
  · have hmem : p ∈ q.primeFactors := by
      simpa only [← Nat.support_factorization, Finsupp.mem_support_iff] using hpzero
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hmem
    obtain ⟨hpT, he⟩ := hprime p hp hd
    have hone : 1 ≤ T.factorial.factorization p := Nat.Prime.factorization_pos_of_dvd hp
      (Nat.factorial_ne_zero _) (Nat.dvd_factorial hp.pos hpT.le)
    change q.factorization p ≤ (T.factorial ^ E).factorization p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact he.trans (by simpa using Nat.mul_le_mul_left E hone)

theorem boundedConductor_conditional.{u,v} :
    MainProdSpec.positiveProductStatement.{u,v} → ConductorSpec.boundedConductorStatement.{u,v} := by
  intro hproduct N k dim M hk B F hF η hη
  obtain ⟨δ, H₁, hδ, hproduct⟩ := hproduct B F hF η hη
  obtain ⟨Q, L₀, hQ, hcond⟩ := conductor_le_of_local_means (k + 1) (by omega) hδ
  refine ⟨Q, max H₁ ((L₀ : ℝ) + 1), ?_⟩
  intro A C
  obtain ⟨X₁, hprod⟩ := hproduct A C
  obtain ⟨X₂, hcut⟩ := eventually_atTop.mp (ModelData.cutoff_eventually_gt C)
  refine ⟨max X₁ X₂, ?_⟩
  intro X H f a hX hH hshort hf hfm ha hbias hq htau
  by_cases hz : ModelSpec.ZeroOnPositive f
  · have ha₀ := ha.1 hz
    subst a
    have heq : ModelSpec.zeroPair.xi.character.conductor = 1 := ModelSpec.zeroPair.xi.primitive
    simpa only [heq] using hQ
  · have hfn : ∃ n : ℕ, 0 < n ∧ f n ≠ 0 := by
      obtain ⟨n, hn⟩ := not_forall.mp hz
      exact ⟨n, Classical.not_imp.mp hn⟩
    obtain ⟨L, _, hlength, _, hmean⟩ := hprod X H f a ((le_max_left _ _).trans hX)
      ((le_max_left _ _).trans hH) hshort hf hfm ha hbias hq htau
    have hL : L₀ ≤ L := by
      have hH' := (le_max_right H₁ ((L₀ : ℝ) + 1)).trans hH
      have hL' := (abs_le.mp hlength).1
      exact_mod_cast (show (L₀ : ℝ) ≤ L by linarith only [hH', hL'])
    have hlevel : a.xi.character.conductor = (a.xi.level : ℕ) := a.xi.primitive
    rw [hlevel] at hq ⊢
    apply hcond L hL a.xi.character a.xi.primitive f hf hfm hfn a.tau
    intro p hp hd
    have hpq : (p : ℝ) ≤ (a.xi.level : ℕ) := by
      exact_mod_cast Nat.le_of_dvd a.xi.level.property hd
    have hpR : (p : ℝ) ≤ modelCutoff X :=
      (hpq.trans_lt (hq.trans_lt (hcut X ((le_max_right _ _).trans hX)))).le
    exact (hmean (fun _ => 0) (by simp)).trans
      (factorProductMean_le_local f hf X (hshort.1.trans_le hshort.2) a L p hpR)

end LocalUniformity.Conductor

universe v8_closure_b54363799f1f8484_u0 v8_closure_b54363799f1f8484_u1
theorem _root_.«LocalUniformity».«Conductor».«boundedConductor» : _root_.«LocalUniformity».«ConductorSpec».«boundedConductorStatement».{v8_closure_b54363799f1f8484_u0, v8_closure_b54363799f1f8484_u1} :=
  @_root_.«LocalUniformity».«Conductor».«boundedConductor_conditional».{v8_closure_b54363799f1f8484_u0, v8_closure_b54363799f1f8484_u1} (@_root_.«LocalUniformity».«MainProd».«positiveProduct».{v8_closure_b54363799f1f8484_u0, v8_closure_b54363799f1f8484_u1})
