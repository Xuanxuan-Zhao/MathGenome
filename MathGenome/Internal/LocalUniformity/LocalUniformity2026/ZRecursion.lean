import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZRecursion
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeries
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZBessel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cusp
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuotient
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZHeightTest
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyFoundation
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Weak
import Mathlib.LinearAlgebra.Basis.SMul
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Meromorphic.IsolatedZeros

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFourier
open Filter Set
open scoped Topology

namespace LocalUniformity.Eisenstein.ZRecursion

set_option maxHeartbeats 600000

open ZSeriesSpec ZFourierSpec ZContinuationSpec ZRecursionSpec

noncomputable section

private theorem continuation_convex : Convex ℝ continuationDomain := by
  change Convex ℝ (Complex.reCLM ⁻¹' Ioi (7 / 6 : ℝ))
  exact (convex_Ioi _).linear_preimage Complex.reCLM.toLinearMap

private theorem critical_mem : criticalParameter ∈ continuationDomain := by
  norm_num [CuspSpec.continuationDomain, ZZetaSpec.halfPlane, criticalParameter]

private theorem convergence_open : IsOpen convergenceDomain :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem convergence_subset : convergenceDomain ⊆ continuationDomain := by
  intro z hz
  change (2 : ℝ) < z.re at hz
  change (7 / 6 : ℝ) < z.re
  linarith

private theorem continuation_germs_from_neighborhood {F G : ℂ → ℂ}
    (hf : MeromorphicOn F continuationDomain) (hg : MeromorphicOn G continuationDomain)
    {s : ℂ} (hs : s ∈ continuationDomain) (he : F =ᶠ[𝓝[≠] s] G) :
    F =ᶠ[𝓝[≠] criticalParameter] G := by
  let difference := fun z => F z - G z
  have hd : MeromorphicOn difference continuationDomain := hf.sub hg
  have hz : difference =ᶠ[𝓝[≠] s] 0 := by
    filter_upwards [he] with z hz
    exact sub_eq_zero.mpr hz
  have hc := hd.meromorphicOrderAt_eq_top_of_isPreconnected
    continuation_convex.isPreconnected hs critical_mem (meromorphicOrderAt_eq_top_iff.mpr hz)
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hc] with z hz
  exact sub_eq_zero.mp hz

private theorem three_mem_convergence : (3 : ℂ) ∈ convergenceDomain := by
  change (2 : ℝ) < (3 : ℂ).re
  norm_num

private theorem eventually_in_convergence : ∀ᶠ s in 𝓝[≠] (3 : ℂ), s ∈ convergenceDomain :=
  nhdsWithin_le_nhds (convergence_open.mem_nhds three_mem_convergence)

private theorem continuation_germs {F G : ℂ → ℂ} (hf : MeromorphicOn F continuationDomain)
    (hg : MeromorphicOn G continuationDomain) (he : EqOn F G convergenceDomain) :
    F =ᶠ[𝓝[≠] criticalParameter] G :=
  continuation_germs_from_neighborhood hf hg (convergence_subset three_mem_convergence)
    (eventually_in_convergence.mono fun _ hs => he hs)

private theorem residue_eq_of_eqOn {f g : ℂ → ℂ} {a b : ℂ}
    (hf : IsDirichletResidue f a) (hg : IsDirichletResidue g b)
    (he : EqOn f g convergenceDomain) : a = b := by
  obtain ⟨F, hF, eF, _, rF⟩ := hf
  obtain ⟨G, hG, eG, _, rG⟩ := hg
  have h := continuation_germs hF hG (eF.trans (he.trans eG.symm))
  have hr : (fun z => (z - criticalParameter) • F z) =ᶠ[𝓝[≠] criticalParameter]
      (fun z => (z - criticalParameter) • G z) := by
    filter_upwards [h] with z hz
    rw [hz]
  exact tendsto_nhds_unique rF (rG.congr' hr.symm)

private theorem chosen_residue {f : ℂ → ℂ} (hex : ∃ r, IsDirichletResidue f r) (r : ℂ) :
    IsDirichletResidue f r ↔ r = Classical.epsilon (IsDirichletResidue f) := by
  have hc := Classical.epsilon_spec hex
  exact ⟨fun hr => residue_eq_of_eqOn hr hc (fun _ _ => rfl), fun h => h ▸ hc⟩

private theorem primaryPrime_nonempty : Nonempty PrimaryPrime := by
  obtain ⟨_, P, hP, hMax, _⟩ := Residue.inert 2 (by decide) (by decide)
  have hspan : principal (-2 : Integer) = P.val := by
    rw [hP]
    change Ideal.span {-(2 : Integer)} = Ideal.span {(2 : Integer)}
    exact Ideal.span_singleton_neg (2 : Integer)
  have hne : (-2 : Integer) ≠ 0 := fun h => P.property (hspan.symm.trans
    (Ideal.span_singleton_eq_bot.mpr h))
  have hp : (principal (-2 : Integer)).IsPrime := by
    rw [hspan]
    exact hMax.isPrime
  refine ⟨⟨-2, ?_, (Ideal.span_singleton_prime hne).mp hp⟩⟩
  change (-2 : Integer) - 1 ∈ Ideal.span {(3 : Integer)}
  rw [Ideal.mem_span_singleton]
  exact ⟨-1, by ring⟩

theorem residue_spec_conditional (hcont : continuationStatement) : residueStatement := by
  constructor
  · intro ν h hh r
    -- A single explicit primary prime supplies the continuation of the full series.
    obtain ⟨π⟩ := primaryPrime_nonempty
    obtain ⟨D, _, A, _, hD, _, _⟩ := hcont ν π h hh
    exact chosen_residue ⟨A, D, hD⟩ r
  · intro ν π h hh r
    obtain ⟨_, D, _, A, _, hD, _⟩ := hcont ν π h hh
    exact chosen_residue ⟨A, D, hD⟩ r

open private phase_add phase_integral from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
open private primaryDenominator primary_cubic_mul primary_cubic_coprime_pow
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeries
open CuspSpec (representative elementNorm)

private theorem representative_mk (c : Integer) (x : Integer ⧸ principal c) :
    Ideal.Quotient.mk (principal c) (representative c x) = x :=
  Function.rightInverse_surjInv Ideal.Quotient.mk_surjective x

private theorem gauss_addend_congr (h : Integer) (c : PrimaryModulus) {a b : Integer}
    (hab : Ideal.Quotient.mk (principal c.val) a = Ideal.Quotient.mk (principal c.val) b) :
    cubicSymbol (modulusIdeal c) a * phase (embedding (h * a) / embedding c.val) =
      cubicSymbol (modulusIdeal c) b * phase (embedding (h * b) / embedding c.val) := by
  have he := Symbols.symbol_mk_eq 3 (modulusIdeal c) 1 a b hab
  change cubicSymbol (modulusIdeal c) a = cubicSymbol (modulusIdeal c) b at he
  rw [he]
  congr 1
  have hm := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hab
  change a - b ∈ Ideal.span {c.val} at hm
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hm
  have ha : a = b + c.val * k := by rw [← hk]; ring
  have hc : embedding c.val ≠ 0 :=
    fun hzero => c.property.2 (embedding_injective (hzero.trans (map_zero _).symm))
  rw [ha, mul_add, map_add, add_div, phase_add,
    show h * (c.val * k) = (h * k) * c.val by ring,
    map_mul embedding (h * k) c.val, mul_div_cancel_right₀ _ hc, phase_integral, mul_one]

private theorem gauss_index_mul (h u : Integer) (c : PrimaryModulus)
    (hu : IsCoprime c.val u) :
    cubicSymbol (modulusIdeal c) u * gaussSum (u * h) c = gaussSum h c := by
  let R := Integer ⧸ principal c.val
  let q : Integer →+* R := Ideal.Quotient.mk (principal c.val)
  have hc0 : q c.val = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hunit : IsUnit (q u) := by
    obtain ⟨a, b, hab⟩ := hu
    refine IsUnit.of_mul_eq_one (q b) ?_
    have h := congrArg q hab
    simpa only [map_add, map_mul, map_one, hc0, mul_zero, zero_mul, zero_add, mul_comm] using h
  obtain ⟨v, hv⟩ := hunit
  let e : R ≃ R := v.mulRight
  let term (k x : Integer) : ℂ :=
    cubicSymbol (modulusIdeal c) x * phase (embedding (k * x) / embedding c.val)
  change cubicSymbol (modulusIdeal c) u * (∑' x : R, term (u * h) (representative c.val x)) =
    ∑' x : R, term h (representative c.val x)
  rw [← tsum_mul_left, ← e.tsum_eq (fun x => term h (representative c.val x))]
  apply tsum_congr
  intro x
  have he : q (representative c.val (e x)) = q (u * representative c.val x) := by
    rw [representative_mk, map_mul, representative_mk, ← hv]
    exact mul_comm x (v : R)
  dsimp [term]
  rw [gauss_addend_congr h c he]
  have hsame : modulusIdeal c = primaryDenominator c.val c.property.1 := rfl
  rw [hsame, primary_cubic_mul c.property.1,
    show u * h * representative c.val x = h * (u * representative c.val x) by ring,
    mul_assoc]

private theorem gauss_cube_index (h u : Integer) (c : PrimaryModulus)
    (hu : IsCoprime c.val u) : gaussSum (u ^ 3 * h) c = gaussSum h c := by
  have hshift := gauss_index_mul h (u ^ 3) c (hu.pow_right)
  have hsame : modulusIdeal c = primaryDenominator c.val c.property.1 := rfl
  have hχ := primary_cubic_coprime_pow c.property.1 hu
  have hmul := primary_cubic_mul c.property.1
  have hcube : cubicSymbol (modulusIdeal c) (u ^ 3) = 1 := by
    rw [hsame, pow_succ, hmul, pow_succ, hmul, pow_one]
    simpa only [pow_succ, pow_zero, one_mul] using hχ
  simpa only [hcube, one_mul] using hshift

private theorem deleted_series_cube (ν : Character) (π : PrimaryPrime) (h : Integer) (s : ℂ) :
    deletedSeries ν π (π.val ^ 3 * h) s = deletedSeries ν π h s := by
  unfold deletedSeries
  apply tsum_congr
  intro c
  simp only [dirichletTerm, gauss_cube_index h π.val c.val
    ((π.property.2.coprime_iff_not_dvd.mpr c.property).symm)]

private theorem deleted_residue_cube (hcont : continuationStatement)
    (ν : Character) (π : PrimaryPrime) (h : Integer) (hh : h ≠ 0) :
    ADeleted ν π (π.val ^ 3 * h) = ADeleted ν π h := by
  have hres := (residue_spec_conditional hcont).2 ν π
  have hp := mul_ne_zero (pow_ne_zero 3 π.property.2.ne_zero) hh
  exact residue_eq_of_eqOn ((hres _ hp _).2 rfl) ((hres _ hh _).2 rfl)
    (fun s _ => deleted_series_cube ν π h s)

private theorem cube_recursion_of_comparison (hcont : continuationStatement)
    (hcomp : comparisonStatement)
    (ν : Character) (π : PrimaryPrime) (h : Integer) (hh : h ≠ 0) :
    d ν (π.val ^ 3 * h) = (‖embedding π.val‖ : ℂ) * d ν h := by
  have hp := mul_ne_zero (pow_ne_zero 3 π.property.2.ne_zero) hh
  have hA : A ν (π.val ^ 3 * h) = A ν h := by
    rw [(hcomp ν π _ hp).1, (hcomp ν π _ hh).1, deleted_residue_cube hcont ν π h hh]
  have hnorm : elementNorm (π.val ^ 3 * h) ^ (1 / 6 : ℝ) =
      ‖embedding π.val‖ * elementNorm h ^ (1 / 6 : ℝ) := by
    simp only [elementNorm, normSquared, map_mul, map_pow, norm_mul, norm_pow]
    rw [mul_pow, Real.mul_rpow (by positivity) (by positivity), ← pow_mul,
      ← Real.rpow_natCast_mul (norm_nonneg _) 6]
    norm_num
  simp only [d, hA, hnorm, Complex.ofReal_mul, mul_assoc]

open private lambda_prime primary_not_lambda norm_one_iff_unit from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

private theorem ramified_series_cube (ν : Character) (h : Integer) (s : ℂ) :
    dirichletSeries ν (ramifiedInteger ^ 3 * h) s = dirichletSeries ν h s := by
  unfold dirichletSeries
  apply tsum_congr
  intro c
  rw [dirichletTerm, dirichletTerm, gauss_cube_index h ramifiedInteger c
    ((lambda_prime.coprime_iff_not_dvd.mpr (primary_not_lambda c.property.1)).symm)]

private theorem ramified_residue_period (hcont : continuationStatement)
    (ν : Character) (u : Integerˣ) (m : ℕ) :
    A ν ((u : Integer) * ramifiedInteger ^ m) =
      A ν ((u : Integer) * ramifiedInteger ^ (m % 3)) := by
  let h (k : ℕ) : Integer := (u : Integer) * ramifiedInteger ^ k
  have hne (k : ℕ) : h k ≠ 0 :=
    mul_ne_zero u.ne_zero (pow_ne_zero k lambda_prime.ne_zero)
  have hstep (k : ℕ) : A ν (h (k + 3)) = A ν (h k) := by
    have he : h (k + 3) = ramifiedInteger ^ 3 * h k := by
      unfold h
      rw [pow_add]
      ring
    have hres := (residue_spec_conditional hcont).1 ν
    refine residue_eq_of_eqOn ((hres _ (hne _) _).2 rfl) ((hres _ (hne _) _).2 rfl) ?_
    intro s _
    rw [he, ramified_series_cube]
  have hiter (q : ℕ) : A ν (h (m % 3 + 3 * q)) = A ν (h (m % 3)) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show m % 3 + 3 * (q + 1) = (m % 3 + 3 * q) + 3 by omega, hstep, ih]
  exact (congrArg (A ν ∘ h) (Nat.mod_add_div m 3).symm).trans (hiter (m / 3))

private theorem finite_characters : Finite Character := by
  have h9 : (9 : Integer) ≠ 0 := by decide
  let I : NonzeroIdeal :=
    ⟨principal 9, fun h => h9 (Ideal.span_singleton_eq_bot.mp h)⟩
  let : Finite KubSpec.Residue := by
    rw [show KubSpec.Residue = (Integer ⧸ principal (9 : Integer)) from by
      unfold KubSpec.Residue
      rw [level_eq_nine]]
    exact Symbols.finite_residue I
  let : Finite primaryResidues :=
    Finite.of_injective _ (Subtype.coe_injective : Function.Injective (Subtype.val :
      primaryResidues → KubSpec.Residue))
  refine Finite.of_injective (fun ν : Character => fun r : primaryResidues =>
    (⟨ν r, (mem_rootsOfUnity 3 _).mpr ?_⟩ : rootsOfUnity 3 ℂ)) ?_
  · rw [← map_pow, ZSeries.primary_residue_exponent.1 r, map_one]
  · intro ν₁ ν₂ he
    ext r
    exact congrArg (fun f : primaryResidues → rootsOfUnity 3 ℂ =>
      ((f r).val : ℂ)) he

private theorem finite_units : Finite Integerˣ := by
  have h : ({1, -1, integralOmega, -integralOmega, integralOmega ^ 2,
      -(integralOmega ^ 2)} : Set Integer).Finite := by
    repeat apply Set.Finite.insert
    exact Set.finite_singleton _
  let := h.fintype
  exact Finite.of_injective (fun u : Integerˣ =>
    (⟨u.val, (Eis.units_classification u.val).mp u.isUnit⟩ :
      ({1, -1, integralOmega, -integralOmega, integralOmega ^ 2,
        -(integralOmega ^ 2)} : Set Integer))) (fun _ _ he =>
          Units.ext (congrArg Subtype.val he))

private theorem base_coefficient_bound (hcont : continuationStatement) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : Character) (u : Integerˣ) (m : ℕ),
      ‖d ν ((u : Integer) * ramifiedInteger ^ m)‖ ≤ C * (3 : ℝ) ^ (m / 6 : ℝ) := by
  classical
  let : Finite Character := finite_characters
  let : Finite Integerˣ := finite_units
  let := Fintype.ofFinite Character
  let := Fintype.ofFinite Integerˣ
  let magnitude (i : Character × Integerˣ × Fin 3) : ℝ :=
    ‖A i.1 ((i.2.1 : Integer) * ramifiedInteger ^ i.2.2.val)‖
  let C := ∑ i, magnitude i
  refine ⟨C, Finset.sum_nonneg (fun i _ => norm_nonneg _), ?_⟩
  intro ν u m
  let i : Character × Integerˣ × Fin 3 := (ν, u, ⟨m % 3, Nat.mod_lt _ (by decide)⟩)
  have hA : ‖A ν ((u : Integer) * ramifiedInteger ^ m)‖ ≤ C := by
    rw [ramified_residue_period hcont ν u m]
    change magnitude i ≤ C
    exact Finset.single_le_sum (f := magnitude) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  have hu : elementNorm (u : Integer) = 1 := by
    rw [elementNorm, (embedding_norm (u : Integer)).1, (norm_one_iff_unit _).2 u.isUnit]
    norm_num
  have hnorm : elementNorm ((u : Integer) * ramifiedInteger ^ m) = 3 ^ m := by
    have hRam := Eis.ramified_prime.2.2.2.1
    simp only [elementNorm, normSquared, map_mul, map_pow, norm_mul, norm_pow, mul_pow] at hu hRam ⊢
    rw [hu, one_mul, ← pow_mul, mul_comm m 2, pow_mul, hRam]
  rw [d, norm_mul, hnorm, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3) m, ← mul_div_assoc, mul_one]
  exact (mul_le_mul_of_nonneg_left hA (Real.rpow_nonneg (by norm_num) _)).trans_eq
    (mul_comm _ _)

open private primary_three_not_mem from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeries

private theorem prime_gauss_norm (π : PrimaryPrime) (h : Integer) (hh : ¬ π.val ∣ h) :
    ‖gaussSum h ⟨π.val, π.property.1, π.property.2.ne_zero⟩‖ =
      Real.sqrt (primeNorm π) := by
  classical
  let c : PrimaryModulus := ⟨π.val, π.property.1, π.property.2.ne_zero⟩
  let P : NonzeroIdeal := modulusIdeal c
  have hP : P.val.IsPrime := (Ideal.span_singleton_prime π.property.2.ne_zero).mpr π.property.2
  have h3 : (3 : Integer) ∉ P.val :=
    primary_three_not_mem π.property.1 hP (Ideal.mem_span_singleton_self _)
  obtain ⟨χ, hχ, ho⟩ := Symbols.residue_symbol_order 3 P (Or.inr (Or.inl rfl)) hP h3
  have hχne : χ ≠ 1 := by
    intro he
    simp [he] at ho
  have hgen : normalizedGenerator P = π.val := by
    symm
    exact (Eis.normalized_generator_spec P).2 _ ⟨rfl, 0, π.val, π.property.1, by simp⟩
  have hchar (a : Integer) : cubicSymbol P a = χ (Ideal.Quotient.mk P.val a) := by
    change residueSymbolPower 3 P 1 a = _
    rw [Symbols.symbol_prime_power 3 1 P P 1 a hP (pow_one _).symm, pow_one]
    by_cases ha : a ∈ P.val
    · rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, χ.map_zero]
      simp [localSymbolPower, ha]
    · rw [hχ]
      simp [localSymbolPower, ha]
  let : Finite (Integer ⧸ principal c.val) := Symbols.finite_residue P
  let f := Fintype.ofFinite (Integer ⧸ principal c.val)
  let : Fintype (Integer ⧸ principal c.val) := f
  let : Fintype (Integer ⧸ P.val) := f
  have hGauss : ZFourierSpec.gaussSum 1 c = primeGaussSum P χ := by
    unfold ZFourierSpec.gaussSum primeGaussSum
    rw [tsum_fintype, finsum_eq_sum_of_fintype]
    apply Finset.sum_congr rfl
    intro x _
    have hx := representative_mk c.val x
    have hp := Symbols.residue_phase_mk P (representative c.val x)
    change Ideal.Quotient.mk P.val (representative c.val x) = x at hx
    change cubicSymbol P _ * _ = _
    rw [one_mul, hchar, hx]
    rw [hx, hgen] at hp
    rw [hp]
  have hshift := congrArg norm (gauss_index_mul 1 h c (π.property.2.coprime_iff_not_dvd.mpr hh))
  have hm := primary_cubic_coprime_pow π.property.1 (π.property.2.coprime_iff_not_dvd.mpr hh)
  have hu : ‖cubicSymbol P h‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hm (by decide)
  change ‖gaussSum h c‖ = Real.sqrt (primeNorm π)
  change ‖cubicSymbol P h * ZFourierSpec.gaussSum (h * 1) c‖ =
    ‖ZFourierSpec.gaussSum 1 c‖ at hshift
  simp only [mul_one, norm_mul, hu, one_mul, hGauss] at hshift
  have hn := Symbols.prime_gauss_norm P hP χ hχne
  rw [hshift, ← Real.sqrt_sq (norm_nonneg _), hn]
  rfl

open private associate_primary primary_associated_eq from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private primary_mul primary_mul_iff primary_nonzero characterValue_norm
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeries

private theorem primary_unit_eq_one {c : Integer} (hc : IsPrimary c) (hu : IsUnit c) :
    c = 1 := by
  apply primary_associated_eq hc
  · change (1 : Integer) - 1 ∈ principal 3
    simp
  · exact associated_one_iff_isUnit.mpr hu

private theorem primary_prime_factor {c : Integer} (hc : IsPrimary c) (hu : ¬ IsUnit c) :
    ∃ (π : PrimaryPrime) (a : Integer), IsPrimary a ∧ c = π.val * a := by
  obtain ⟨p, hp, hpc⟩ := WfDvdMonoid.exists_irreducible_factor hu (primary_nonzero hc)
  have hpl : ¬ ramifiedInteger ∣ p := fun h => primary_not_lambda hc (h.trans hpc)
  obtain ⟨q, hq, hEq⟩ := associate_primary p hpl
  have hap : Associated q p := Ideal.span_singleton_eq_span_singleton.mp hEq
  have hp' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  have hq' : Prime q := hap.prime_iff.mpr hp'
  obtain ⟨a, ha⟩ := hap.dvd.trans hpc
  refine ⟨⟨q, hq, hq'⟩, a, (primary_mul_iff hq).mp (ha ▸ hc), ha⟩

private theorem squarefree_norm_recursion (hrec : recursionStatement)
    (ν : Character) (h n : Integer) (hh : h ≠ 0) (hn : IsPrimary n)
    (hnfree : Squarefree n) (hcop : IsCoprime n h) :
    ‖d ν (h * n)‖ = ‖d ν h‖ := by
  revert hn hnfree hcop
  refine wellFounded_dvdNotUnit.induction (C := fun n => IsPrimary n →
    Squarefree n → IsCoprime n h → ‖d ν (h * n)‖ = ‖d ν h‖) n ?_
  intro n ih hn hnfree hcop
  by_cases hu : IsUnit n
  · simp [primary_unit_eq_one hn hu]
  obtain ⟨π, a, ha, rfl⟩ := primary_prime_factor hn hu
  have hap : ¬ π.val ∣ a := fun hd =>
    π.property.2.not_isUnit (hnfree π.val (mul_dvd_mul_left _ hd))
  have hhp : ¬ π.val ∣ h := fun hd =>
    π.property.2.not_isUnit (hcop.isUnit_of_dvd' (dvd_mul_right _ _) hd)
  have hpa : ¬ π.val ∣ h * a := fun hd =>
    (π.property.2.dvd_mul.mp hd).elim hhp hap
  have han := mul_ne_zero hh (primary_nonzero ha)
  have hstep := (hrec ν π (h * a) han).2 hpa |>.1
  have hnorm := prime_gauss_norm π (h * a) hpa
  have hs : Real.sqrt (primeNorm π) ≠ 0 := by
    apply Real.sqrt_ne_zero'.mpr
    have hi := Eis.norm_index π.val π.property.2.ne_zero
    change 0 < (Nat.card (Integer ⧸ principal π.val) : ℝ)
    rw [hi, normSquared]
    have he : embedding π.val ≠ 0 := fun he =>
      π.property.2.ne_zero (embedding_injective (he.trans (map_zero _).symm))
    exact pow_pos (norm_pos_iff.mpr he) _
  rw [mul_left_comm h π.val, hstep, norm_mul, norm_div, norm_mul, norm_inv,
    characterValue_norm π.property.1, inv_one, one_mul, Complex.norm_real, hnorm,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_self hs, one_mul]
  exact ih a ⟨primary_nonzero ha, π.val, π.property.2.not_isUnit, mul_comm π.val a⟩
    ha hnfree.of_mul_right (hcop.of_mul_left_right)

private theorem cube_product_recursion (hrec : recursionStatement) (ν : Character)
  (h b : Integer) (hh : h ≠ 0) (hb : IsPrimary b) :
  ‖d ν (h * b ^ 3)‖ = ‖d ν h‖ * ‖embedding b‖ := by
  revert hb
  refine wellFounded_dvdNotUnit.induction (C := fun b => IsPrimary b →
    ‖d ν (h * b ^ 3)‖ = ‖d ν h‖ * ‖embedding b‖) b ?_
  intro b ih hb
  by_cases hu : IsUnit b
  · simp [primary_unit_eq_one hb hu]
  obtain ⟨π, a, ha, rfl⟩ := primary_prime_factor hb hu
  have hpa : h * a ^ 3 ≠ 0 := mul_ne_zero hh (pow_ne_zero _ (primary_nonzero ha))
  rw [mul_pow, show h * (π.val ^ 3 * a ^ 3) = π.val ^ 3 * (h * a ^ 3) by ring,
    (hrec ν π _ hpa).1, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),
    ih a ⟨primary_nonzero ha, π.val, π.property.2.not_isUnit, mul_comm π.val a⟩ ha,
    map_mul, norm_mul]
  ring

private theorem norm_bound_of_recursion (hcont : continuationStatement) (hrec : recursionStatement) :
    ∃ C : ℝ, 0 ≤ C ∧
    (∀ (ν : Character) (u : Integerˣ) (m : ℕ),
      ‖d ν ((u : Integer) * ramifiedInteger ^ m)‖ ≤ C * (3 : ℝ) ^ (m / 6 : ℝ)) ∧
    ∀ (ν : Character) (u : Integerˣ) (m : ℕ) (n b : Integer),
      IsPrimary n → Squarefree n → IsPrimary b →
      ‖d ν ((u : Integer) * ramifiedInteger ^ m * n * b ^ 3)‖ ≤
        C * (3 : ℝ) ^ (m / 6 : ℝ) * ‖embedding b‖ := by
  obtain ⟨C, hC, hbase⟩ := base_coefficient_bound hcont
  refine ⟨C, hC, hbase, ?_⟩
  intro ν u m n b hn hsq hb
  let h := (u : Integer) * ramifiedInteger ^ m
  have hh : h ≠ 0 := mul_ne_zero u.ne_zero (pow_ne_zero _ lambda_prime.ne_zero)
  have hcop : IsCoprime n h := by
    change IsCoprime n ((u : Integer) * ramifiedInteger ^ m)
    rw [isCoprime_mul_unit_left_right u.isUnit]
    exact (lambda_prime.coprime_iff_not_dvd.mpr (primary_not_lambda hn)).symm.pow_right
  change ‖d ν (h * n * b ^ 3)‖ ≤ _
  rw [cube_product_recursion hrec ν _ b (mul_ne_zero hh (primary_nonzero hn)) hb,
    squarefree_norm_recursion hrec ν h n hh hn hsq hcop]
  exact mul_le_mul_of_nonneg_right (hbase ν u m) (norm_nonneg _)

private theorem primary_one : IsPrimary (1 : Integer) := by
  change (1 : Integer) - 1 ∈ principal 3
  simp

private theorem support_of_primary_part (hrec : recursionStatement) (ν : Character)
    (g c : Integer) (hg : g ≠ 0) (hgPrime : ∀ π : PrimaryPrime, ¬ π.val ∣ g)
    (hc : IsPrimary c) (hd : d ν (g * c) ≠ 0) :
    ∃ n b : Integer, IsPrimary n ∧ Squarefree n ∧ IsPrimary b ∧ c = n * b ^ 3 := by
  classical
  revert hc hd
  refine wellFounded_dvdNotUnit.induction (C := fun c => IsPrimary c → d ν (g * c) ≠ 0 →
    ∃ n b : Integer, IsPrimary n ∧ Squarefree n ∧ IsPrimary b ∧ c = n * b ^ 3) c ?_
  intro c ih hc hd
  by_cases hu : IsUnit c
  · exact ⟨1, 1, primary_one, squarefree_one, primary_one, by simp [primary_unit_eq_one hc hu]⟩
  obtain ⟨π, a, ha, hca⟩ := primary_prime_factor hc hu
  by_cases hcub : π.val ^ 3 ∣ c
  · obtain ⟨a₃, hab⟩ := hcub
    have hp₃ : IsPrimary (π.val ^ 3) := by
      simpa only [pow_succ, pow_zero, one_mul] using
        primary_mul (primary_mul π.property.1 π.property.1) π.property.1
    have ha₃ := (primary_mul_iff hp₃).mp (hab ▸ hc)
    have hne := mul_ne_zero hg (primary_nonzero ha₃)
    have hda : d ν (g * a₃) ≠ 0 := by
      intro hz
      apply hd
      rw [hab, mul_left_comm g (π.val ^ 3), (hrec ν π _ hne).1, hz, mul_zero]
    have hnu : ¬ IsUnit (π.val ^ 3) := fun hunit =>
      π.property.2.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self _ (by decide : 3 ≠ 0)) hunit)
    obtain ⟨n, b, hn, hsq, hb, he⟩ := ih a₃
      ⟨primary_nonzero ha₃, π.val ^ 3, hnu, hab.trans (mul_comm _ _)⟩ ha₃ hda
    exact ⟨n, π.val * b, hn, hsq, primary_mul π.property.1 hb, by rw [hab, he, mul_pow]; ring⟩
  by_cases hsq : π.val ^ 2 ∣ c
  · obtain ⟨a₂, hab⟩ := hsq
    have hap : ¬ π.val ∣ a₂ := by
      rintro ⟨x, hx⟩
      exact hcub ⟨x, by rw [hab, hx, pow_succ]; ring⟩
    have hgap : ¬ π.val ∣ g * a₂ := fun hh =>
      (π.property.2.dvd_mul.mp hh).elim (hgPrime π) hap
    have hne : g * a₂ ≠ 0 := mul_ne_zero hg
      (fun hz => primary_nonzero hc (by rw [hab, hz, mul_zero]))
    exact False.elim (hd (by
      rw [hab, mul_left_comm g (π.val ^ 2)]
      exact ((hrec ν π _ hne).2 hgap).2))
  have hap : ¬ π.val ∣ a := by
    rintro ⟨x, hx⟩
    exact hsq ⟨x, by rw [hca, hx, pow_two]; ring⟩
  have hgap : ¬ π.val ∣ g * a := fun hh =>
    (π.property.2.dvd_mul.mp hh).elim (hgPrime π) hap
  have hda : d ν (g * a) ≠ 0 := by
    intro hz
    apply hd
    rw [hca, mul_left_comm g π.val,
      ((hrec ν π _ (mul_ne_zero hg (primary_nonzero ha))).2 hgap).1, hz, mul_zero]
  obtain ⟨n, b, hn, hnfree, hb, he⟩ := ih a
    ⟨primary_nonzero ha, π.val, π.property.2.not_isUnit, hca.trans (mul_comm _ _)⟩ ha hda
  have hnp : ¬ π.val ∣ n := fun hpn => hap (hpn.trans ⟨b ^ 3, he⟩)
  exact ⟨π.val * n, b, primary_mul π.property.1 hn,
    squarefree_mul_iff.mpr ⟨π.property.2.irreducible.isRelPrime_iff_not_dvd.mpr hnp,
      π.property.2.irreducible.squarefree, hnfree⟩, hb, by rw [hca, he, mul_assoc]⟩

open private primaryIdeal_witness from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeries

private theorem nonzero_coefficient_support (hrec : recursionStatement)
    (ν : Character) (h : Integer) (hh : h ≠ 0) (hd : d ν h ≠ 0) :
    IsSupportedIndex h := by
  obtain ⟨u, m, c, hc, _, hEq⟩ := primaryIdeal_witness hh
  let g := (u : Integer) * ramifiedInteger ^ m
  have hg : g ≠ 0 := mul_ne_zero u.ne_zero (pow_ne_zero _ lambda_prime.ne_zero)
  have hgp (π : PrimaryPrime) : ¬ π.val ∣ g := by
    intro hp
    rcases π.property.2.dvd_mul.mp hp with hu | hr
    · exact π.property.2.not_isUnit (isUnit_of_dvd_unit hu u.isUnit)
    · have ha := (π.property.2.dvd_prime_iff_associated lambda_prime).mp
        (π.property.2.dvd_of_dvd_pow hr)
      exact primary_not_lambda π.property.1 ha.dvd'
  obtain ⟨n, b, hn, hsq, hb, he⟩ := support_of_primary_part hrec ν g c hg hgp hc (hEq ▸ hd)
  exact ⟨u, m, n, b, hn, hsq, hb, by rw [hEq, he, mul_assoc (↑u * ramifiedInteger ^ m)]⟩

private theorem support_of_recursion (hcont : continuationStatement) (hrec : recursionStatement) :
    supportStatement := by
  refine ⟨?_, norm_bound_of_recursion hcont hrec⟩
  intro ν h hh hs
  by_contra hz
  exact hs (nonzero_coefficient_support hrec ν h hh hz)

open private primeNorm_eq_norm_sq prime_norm_pos from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeries

private theorem recursion_of_comparison_and_split (hcont : continuationStatement)
    (hcomp : comparisonStatement)
    (hsplit : ∀ (ν : Character) (π : PrimaryPrime) (h : Integer), h ≠ 0 → ¬ π.val ∣ h →
      A ν h = ADeleted ν π h +
        ((primeNorm π ^ (-(4 / 3) : ℝ) : ℝ) : ℂ) * characterValue ν π.val *
          ZFourierSpec.gaussSum h ⟨π.val, π.property.1, π.property.2.ne_zero⟩ *
          ADeleted ν π (π.val * h)) :
    recursionStatement := by
  intro ν π h hh
  refine ⟨cube_recursion_of_comparison hcont hcomp ν π h hh, ?_⟩
  intro hnd
  constructor
  · let P := primeNorm π
    let G := ZFourierSpec.gaussSum h ⟨π.val, π.property.1, π.property.2.ne_zero⟩
    let v := characterValue ν π.val
    have hp : 0 < P := by
      change 0 < primeNorm π
      rw [primeNorm_eq_norm_sq]
      exact pow_pos (prime_norm_pos π) _
    have hG : G ≠ 0 := by
      intro hg
      have hn := prime_gauss_norm π h hnd
      change ‖G‖ = _ at hn
      rw [hg, norm_zero] at hn
      exact (Real.sqrt_pos.2 hp).ne' hn.symm
    have hv : v ≠ 0 := by
      intro hzero
      have hn := characterValue_norm (ν := ν) π.property.1
      change ‖v‖ = 1 at hn
      simp [hzero] at hn
    have hfactor : (↑(P ^ (-(4 / 3) : ℝ)) : ℂ) * v * G * A ν (π.val * h) =
        (P : ℂ)⁻¹ * A ν h := by
      have ha := (hcomp ν π h hh).1
      have hb := (hcomp ν π _ (mul_ne_zero π.property.2.ne_zero hh)).1
      have hs := hsplit ν π h hh hnd
      change A ν h = (1 + (P : ℂ)⁻¹) * ADeleted ν π h at ha
      change A ν (π.val * h) = (1 + (P : ℂ)⁻¹) * ADeleted ν π (π.val * h) at hb
      change A ν h = ADeleted ν π h +
        (↑(P ^ (-(4 / 3) : ℝ)) : ℂ) * v * G * ADeleted ν π (π.val * h) at hs
      rw [hb, ha]
      linear_combination (1 + (P : ℂ)⁻¹) * (ha - hs)
    have hpower : (↑(P ^ (1 / 3 : ℝ)) : ℂ) * (↑(P ^ (-(4 / 3) : ℝ)) : ℂ) =
        (P : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hp,
        show (1 / 3 : ℝ) + -(4 / 3) = -1 by norm_num, Real.rpow_neg_one, Complex.ofReal_inv]
    have hA : A ν (π.val * h) = v⁻¹ * (↑(P ^ (1 / 3 : ℝ)) : ℂ) / G * A ν h := by
      rw [← hpower] at hfactor
      have he : (↑(P ^ (-(4 / 3) : ℝ)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hp _).ne'
      apply (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero he hv) hG))
      rw [hfactor]
      field_simp
    have hnorm : elementNorm (π.val * h) ^ (1 / 6 : ℝ) =
        P ^ (1 / 6 : ℝ) * elementNorm h ^ (1 / 6 : ℝ) := by
      change _ = primeNorm π ^ (1 / 6 : ℝ) * _
      rw [primeNorm_eq_norm_sq]
      simp only [elementNorm, normSquared, map_mul, norm_mul, mul_pow]
      exact Real.mul_rpow (by positivity) (by positivity)
    have hpow : P ^ (1 / 6 : ℝ) * P ^ (1 / 3 : ℝ) = Real.sqrt P := by
      rw [← Real.rpow_add hp, show (1 / 6 : ℝ) + 1 / 3 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    change d ν (π.val * h) = v⁻¹ * (Real.sqrt P : ℂ) / G * d ν h
    rw [d, d, hnorm, hA, Complex.ofReal_mul, ← hpow, Complex.ofReal_mul]
    ring
  · have hn := mul_ne_zero (pow_ne_zero 2 π.property.2.ne_zero) hh
    rw [d, (hcomp ν π _ hn).1, (hcomp ν π h hh).2 hnd, mul_zero, mul_zero]

open private val_pos_prime val_pos_iff from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

private theorem gauss_vanish_of_sq_dvd (π : PrimaryPrime) (h : Integer)
    (hh : ¬ π.val ∣ h) (c : PrimaryModulus) (hc : π.val ^ 2 ∣ c.val) :
    gaussSum h c = 0 := by
  classical
  obtain ⟨b, hb⟩ := hc
  let t := π.val * b
  have ht : c.val = π.val * t := by rw [hb, pow_two, mul_assoc]
  have htmem (P : NonzeroIdeal) (hp : P.val.IsPrime) (hle : (modulusIdeal c).val ≤ P.val) :
      t ∈ P.val := by
    have hc' : c.val ∈ P.val := hle (Ideal.mem_span_singleton_self _)
    rcases hp.mem_or_mem (ht ▸ hc') with hπ | hP
    · exact Ideal.mul_mem_right _ _ hπ
    · exact hP
  have hχ (x k : Integer) :
      cubicSymbol (modulusIdeal c) (x + t * k) = cubicSymbol (modulusIdeal c) x := by
    unfold cubicSymbol residueSymbolPower
    apply finprod_congr
    intro P
    by_cases he : idealValuation P.val (modulusIdeal c) = 0
    · simp [he]
    have hpos := Nat.pos_of_ne_zero he
    have hp := val_pos_prime P (modulusIdeal c) hpos
    have hmk : Ideal.Quotient.mk P.val (x + t * k) = Ideal.Quotient.mk P.val x := by
      rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr
        (htmem P hp ((val_pos_iff P (modulusIdeal c) hp).mp hpos)), zero_mul, add_zero]
    have hm : x + t * k ∈ P.val ↔ x ∈ P.val := by
      simp only [← Ideal.Quotient.eq_zero_iff_mem, hmk]
    simp [localSymbolPower, hm, hmk]
  have hπne : embedding π.val ≠ 0 := fun hz =>
    π.property.2.ne_zero (embedding_injective (hz.trans (map_zero _).symm))
  have htc : embedding t ≠ 0 := by
    intro hz
    apply c.property.2
    apply embedding_injective
    rw [ht, map_mul, hz, mul_zero, map_zero]
  have hnolat : embedding h / embedding π.val ∉ lattice := by
    rintro ⟨a, ha⟩
    have he := (eq_div_iff hπne).mp ha
    apply hh
    refine ⟨a, embedding_injective ?_⟩
    rw [map_mul, mul_comm (embedding π.val), he]
  obtain ⟨z, hz, hθ⟩ := not_forall.mp (mt (phase_dual _).mp hnolat)
    |>.imp (fun _ h => not_imp.mp h)
  obtain ⟨k, rfl⟩ := hz
  let R := Integer ⧸ principal c.val
  let q : Integer →+* R := Ideal.Quotient.mk (principal c.val)
  let shift : R ≃ R := Equiv.addRight (q (t * k))
  let term (x : Integer) := cubicSymbol (modulusIdeal c) x * phase (embedding (h * x) / embedding c.val)
  let θ := phase (embedding h / embedding π.val * embedding k)
  have hphase (x : Integer) :
      phase (embedding (h * (x + t * k)) / embedding c.val) =
      phase (embedding (h * x) / embedding c.val) * θ := by
    rw [mul_add, map_add, add_div, phase_add]
    congr 1
    rw [ht, map_mul embedding π.val t, map_mul embedding h (t * k),
      map_mul embedding t k]
    dsimp [θ]
    field_simp
  have hterm (x : R) : term (representative c.val (shift x)) =
      term (representative c.val x) * θ := by
    have he : q (representative c.val (shift x)) = q (representative c.val x + t * k) := by
      rw [representative_mk, map_add, representative_mk]
      rfl
    dsimp [term]
    rw [gauss_addend_congr h c he, hχ, hphase, mul_assoc]
  have hsum : gaussSum h c = gaussSum h c * θ := by
    change (∑' x : R, term (representative c.val x)) =
      (∑' x : R, term (representative c.val x)) * θ
    rw [← tsum_mul_right]
    exact (shift.tsum_eq _).symm.trans (tsum_congr hterm)
  exact (mul_eq_zero.mp (show gaussSum h c * (1 - θ) = 0 by
    rw [mul_sub, mul_one, ← hsum, sub_self])).resolve_right (sub_ne_zero.mpr (Ne.symm hθ))

private theorem quotient_unit_of_coprime {a b : Integer} (hab : IsCoprime a b) :
    IsUnit (Ideal.Quotient.mk (principal a) b) := by
  let q := Ideal.Quotient.mk (principal a)
  have ha : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  obtain ⟨u, v, huv⟩ := hab
  suffices q b * q v = 1 by exact IsUnit.of_mul_eq_one (q v) this
  simpa only [map_add, map_mul, map_one, ha, mul_zero, zero_mul, zero_add, mul_comm]
    using congrArg q huv

private def primaryProduct (a b : PrimaryModulus) : PrimaryModulus :=
  ⟨a.val * b.val, primary_mul a.property.1 b.property.1,
    mul_ne_zero a.property.2 b.property.2⟩

private theorem gauss_product (h : Integer) (a b : PrimaryModulus)
    (hab : IsCoprime a.val b.val) :
    gaussSum h (primaryProduct a b) =
      cubicSymbol (modulusIdeal a) b.val * cubicSymbol (modulusIdeal b) a.val *
        (gaussSum h a * gaussSum h b) := by
  classical
  let c := primaryProduct a b
  let R (m : PrimaryModulus) := Integer ⧸ principal m.val
  let q (m : PrimaryModulus) : Integer →+* R m := Ideal.Quotient.mk (principal m.val)
  have hI : IsCoprime (principal a.val) (principal b.val) :=
    (Ideal.isCoprime_span_singleton_iff _ _).mpr hab
  have hProd : principal c.val = principal a.val * principal b.val :=
    (Ideal.span_singleton_mul_span_singleton a.val b.val).symm
  let e₀ : R c ≃+* R a × R b :=
    (Ideal.quotEquivOfEq hProd).trans (Ideal.quotientMulEquivQuotientProd _ _ hI)
  obtain ⟨ua, hua⟩ := quotient_unit_of_coprime hab
  obtain ⟨ub, hub⟩ := quotient_unit_of_coprime hab.symm
  let e : R a × R b ≃ R c :=
    (Equiv.prodCongr ua.mulLeft ub.mulLeft).trans e₀.toEquiv.symm
  have ha0 : q a a.val = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hb0 : q b b.val = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have he (x : R a × R b) :
      e x = q c (b.val * representative a.val x.1 + a.val * representative b.val x.2) := by
    apply e₀.injective
    rw [Equiv.trans_apply]
    change e₀ (e₀.symm ((Equiv.prodCongr ua.mulLeft ub.mulLeft) x)) = e₀ _
    rw [RingEquiv.apply_symm_apply]
    change (ua.val * x.1, ub.val * x.2) =
      e₀ (Ideal.Quotient.mk (principal c.val) _)
    rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
    apply Prod.ext
    · rw [Ideal.quotientMulEquivQuotientProd_fst]
      change ua.val * x.1 = q a _
      rw [map_add, map_mul, map_mul, representative_mk, ha0, zero_mul, add_zero, hua]
    · rw [Ideal.quotientMulEquivQuotientProd_snd]
      change ub.val * x.2 = q b _
      rw [map_add, map_mul, map_mul, representative_mk, hb0, zero_mul, zero_add, hub]
  let term (m : PrimaryModulus) (x : Integer) : ℂ :=
    cubicSymbol (modulusIdeal m) x * phase (embedding (h * x) / embedding m.val)
  let f (x : R a) := term a (representative a.val x)
  let g (x : R b) := term b (representative b.val x)
  let C := cubicSymbol (modulusIdeal a) b.val * cubicSymbol (modulusIdeal b) a.val
  have hterm (x : R a × R b) :
      term c (representative c.val (e x)) = C * (f x.1 * g x.2) := by
    let x₁ := representative a.val x.1
    let x₂ := representative b.val x.2
    let w := b.val * x₁ + a.val * x₂
    have he' : q c (representative c.val (e x)) = q c w := by
      rw [representative_mk]
      exact he x
    have hsym : cubicSymbol (modulusIdeal c) w =
        (cubicSymbol (modulusIdeal a) b.val * cubicSymbol (modulusIdeal a) x₁) *
          (cubicSymbol (modulusIdeal b) a.val * cubicSymbol (modulusIdeal b) x₂) := by
      have hmul := Symbols.symbol_mul_denominator 3 1 (modulusIdeal a) (modulusIdeal b)
        (modulusIdeal c) w hProd
      have h₁ : q a w = q a (b.val * x₁) := by
        simp only [w, map_add, map_mul, ha0, zero_mul, add_zero]
      have h₂ : q b w = q b (a.val * x₂) := by
        simp only [w, map_add, map_mul, hb0, zero_mul, zero_add]
      have h₁' := Symbols.symbol_mk_eq 3 (modulusIdeal a) 1 _ _ h₁
      have h₂' := Symbols.symbol_mk_eq 3 (modulusIdeal b) 1 _ _ h₂
      change cubicSymbol (modulusIdeal a) w = _ at h₁'
      change cubicSymbol (modulusIdeal b) w = _ at h₂'
      change cubicSymbol (modulusIdeal c) w =
        cubicSymbol (modulusIdeal a) w * cubicSymbol (modulusIdeal b) w at hmul
      rw [hmul, h₁', h₂']
      exact congrArg₂ (· * ·) (primary_cubic_mul a.property.1 _ _) (primary_cubic_mul b.property.1 _ _)
    have hphase : phase (embedding (h * w) / embedding c.val) =
        phase (embedding (h * x₁) / embedding a.val) *
          phase (embedding (h * x₂) / embedding b.val) := by
      have ha : embedding a.val ≠ 0 := fun hz =>
        a.property.2 (embedding_injective (hz.trans (map_zero _).symm))
      have hb : embedding b.val ≠ 0 := fun hz =>
        b.property.2 (embedding_injective (hz.trans (map_zero _).symm))
      rw [← phase_add]
      congr 1
      change embedding (h * (b.val * x₁ + a.val * x₂)) / embedding (a.val * b.val) = _
      simp only [map_mul, map_add]
      field_simp
    change term c (representative c.val (e x)) = C * (term a x₁ * term b x₂)
    dsimp only [term]
    rw [gauss_addend_congr h c he', hsym, hphase]
    unfold C
    ring
  let : Finite (R a) := Symbols.finite_residue (modulusIdeal a)
  let : Finite (R b) := Symbols.finite_residue (modulusIdeal b)
  let := Fintype.ofFinite (R a)
  let := Fintype.ofFinite (R b)
  change (∑' x : R c, term c (representative c.val x)) = C * ((∑' x, f x) * (∑' y, g y))
  rw [← e.tsum_eq]
  calc
    (∑' x : R a × R b, term c (representative c.val (e x))) =
      ∑' x : R a × R b, C * (f x.1 * g x.2) := tsum_congr hterm
    _ = _ := by rw [tsum_mul_left, tsum_fintype, tsum_fintype, tsum_fintype, Fintype.sum_mul_sum, Fintype.sum_prod_type]

private theorem gauss_prime_times (π : PrimaryPrime) (h : Integer)
    (b : DeletedModulus π) :
    gaussSum h (primaryProduct ⟨π.val, π.property.1, π.property.2.ne_zero⟩ b.val) =
      gaussSum h ⟨π.val, π.property.1, π.property.2.ne_zero⟩ * gaussSum (π.val * h) b.val := by
  let a : PrimaryModulus := ⟨π.val, π.property.1, π.property.2.ne_zero⟩
  let c := b.val
  have hcop := π.property.2.coprime_iff_not_dvd.mpr b.property
  have hχ := Recip.cubic_reciprocity (modulusIdeal a) (modulusIdeal c) a.val c.val
    rfl rfl a.property.1 c.property.1
    ((Ideal.isCoprime_span_singleton_iff _ _).mpr hcop).sup_eq
  have hc := gauss_index_mul h π.val c hcop.symm
  have hp := primary_cubic_coprime_pow c.property.1 hcop.symm
  change cubicSymbol (modulusIdeal c) π.val ^ 3 = 1 at hp
  change gaussSum h (primaryProduct a c) = gaussSum h a * gaussSum (π.val * h) c
  rw [gauss_product h a c hcop, ← hχ, ← hc]
  linear_combination hp * gaussSum h a * gaussSum (π.val * h) c

private theorem mul_primary_prime_dvd_sq_iff (π : PrimaryPrime) (a : Integer) :
    π.val ^ 2 ∣ π.val * a ↔ π.val ∣ a := by
  rw [pow_two]
  exact mul_dvd_mul_iff_left π.property.2.ne_zero

private def singlePrimeModulus (π : PrimaryPrime) :=
  {c : PrimaryModulus // π.val ∣ c.val ∧ ¬ π.val ^ 2 ∣ c.val}

private noncomputable def singlePrimeEquiv (π : PrimaryPrime) :
    DeletedModulus π ≃ singlePrimeModulus π := by
  let a : PrimaryModulus := ⟨π.val, π.property.1, π.property.2.ne_zero⟩
  let F (b : DeletedModulus π) : singlePrimeModulus π :=
    ⟨primaryProduct a b.val, dvd_mul_right _ _, fun h =>
      b.property ((mul_primary_prime_dvd_sq_iff π _).mp h)⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro b c he
    apply Subtype.ext
    apply Subtype.ext
    apply mul_left_cancel₀ π.property.2.ne_zero
    exact congrArg (fun x : singlePrimeModulus π => x.val.val) he
  · intro c
    obtain ⟨b, hb⟩ := c.property.1
    have hb0 : b ≠ 0 := fun hz => c.val.property.2 (by rw [hb, hz, mul_zero])
    have hp := (primary_mul_iff π.property.1).mp (hb ▸ c.val.property.1)
    refine ⟨⟨⟨b, hp, hb0⟩, fun h => c.property.2 ?_⟩, ?_⟩
    · rw [hb, mul_primary_prime_dvd_sq_iff]
      exact h
    · exact Subtype.ext (Subtype.ext hb.symm)

open private characterValue_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeries

private theorem dirichlet_split (hbase : baseFourierStatement) (ν : Character)
    (π : PrimaryPrime) (h : Integer) (hh : h ≠ 0) (hnd : ¬ π.val ∣ h)
    (s : ℂ) (hs : s ∈ convergenceDomain) :
    dirichletSeries ν h s = deletedSeries ν π h s +
      (primeNorm π : ℂ) ^ (-s) * characterValue ν π.val *
        gaussSum h ⟨π.val, π.property.1, π.property.2.ne_zero⟩ *
        deletedSeries ν π (π.val * h) s := by
  classical
  let a : PrimaryModulus := ⟨π.val, π.property.1, π.property.2.ne_zero⟩
  let C := (primeNorm π : ℂ) ^ (-s) * characterValue ν π.val * gaussSum h a
  let f := dirichletTerm ν h s
  let X : Set PrimaryModulus := {c | ¬ π.val ∣ c.val}
  let Xc : Set PrimaryModulus := Xᶜ
  let Y : Set Xc := {c | ¬ π.val ^ 2 ∣ c.val.val}
  let eY : Y ≃ singlePrimeModulus π :=
    ⟨fun c => ⟨c.val.val, Classical.not_not.mp c.val.property, c.property⟩,
      fun c => ⟨⟨c.val, fun hd => hd c.property.1⟩, c.property.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hf : Summable f := (hbase ν h hh s hs).1
  have hp : (∑' c : (Yᶜ : Set Xc), f c.val.val) = 0 := by
    calc
      (∑' c : (Yᶜ : Set Xc), f c.val.val) = ∑' _ : (Yᶜ : Set Xc), (0 : ℂ) := by
        apply tsum_congr
        intro c
        have hc : π.val ^ 2 ∣ c.val.val.val := Classical.not_not.mp c.property
        change dirichletTerm ν h s c.val.val = 0
        rw [dirichletTerm, gauss_vanish_of_sq_dvd π h hnd _ hc, mul_zero, zero_mul]
      _ = 0 := tsum_zero
  have he (b : DeletedModulus π) :
      f ((singlePrimeEquiv π) b).val = C * dirichletTerm ν (π.val * h) s b.val := by
    change dirichletTerm ν h s (primaryProduct a b.val) = _
    unfold dirichletTerm
    rw [gauss_prime_times]
    have hnorm : elementNorm (primaryProduct a b.val).val = primeNorm π * elementNorm b.val.val := by
      rw [primeNorm_eq_norm_sq]
      simp [primaryProduct, a, elementNorm, normSquared, mul_pow]
    rw [hnorm, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
      (by rw [primeNorm_eq_norm_sq]; positivity) (by unfold elementNorm normSquared; positivity)]
    change characterValue ν (π.val * b.val.val) * _ * _ = _
    rw [characterValue_mul π.property.1]
    dsimp only [C]
    ring
  change (∑' c : PrimaryModulus, f c) = (∑' c : X, f c.val) +
    C * (∑' b : DeletedModulus π, dirichletTerm ν (π.val * h) s b.val)
  rw [← hf.tsum_subtype_add_tsum_subtype_compl X]
  congr 1
  have hcomp : Summable (fun c : Xc => f c.val) := hf.subtype _
  rw [← hcomp.tsum_subtype_add_tsum_subtype_compl Y, hp, add_zero, ← tsum_mul_left]
  exact (eY.tsum_eq (fun c => f c.val)).trans
    (((singlePrimeEquiv π).tsum_eq (fun c => f c.val)).symm.trans (tsum_congr he))

private theorem residue_split (hbase : baseFourierStatement) (hcont : continuationStatement)
    (ν : Character) (π : PrimaryPrime) (h : Integer) (hh : h ≠ 0) (hnd : ¬ π.val ∣ h) :
    A ν h = ADeleted ν π h +
      ((primeNorm π ^ (-(4 / 3) : ℝ) : ℝ) : ℂ) * characterValue ν π.val *
        gaussSum h ⟨π.val, π.property.1, π.property.2.ne_zero⟩ * ADeleted ν π (π.val * h) := by
  have hres := residue_spec_conditional hcont
  obtain ⟨D, hD, eD, _, rD⟩ := (hres.1 ν h hh _).mpr rfl
  obtain ⟨F, hF, eF, _, rF⟩ := (hres.2 ν π h hh _).mpr rfl
  have hph := mul_ne_zero π.property.2.ne_zero hh
  obtain ⟨G, hG, eG, _, rG⟩ := (hres.2 ν π _ hph _).mpr rfl
  let P := primeNorm π
  let γ := gaussSum h ⟨π.val, π.property.1, π.property.2.ne_zero⟩
  let k (s : ℂ) := (P : ℂ) ^ (-s) * characterValue ν π.val * γ
  have hp : 0 < P := by
    change 0 < primeNorm π
    rw [primeNorm_eq_norm_sq]
    exact pow_pos (prime_norm_pos π) _
  have hkanalytic (s : ℂ) : AnalyticAt ℂ k s := by
    unfold k
    simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')]
    have he : AnalyticAt ℂ (fun z : ℂ => Complex.log (P : ℂ) * (-z)) s :=
      analyticAt_const.mul analyticAt_id.neg
    exact (he.cexp.mul analyticAt_const).mul analyticAt_const
  let J (s : ℂ) := F s + k s * G s
  have hJ : MeromorphicOn J continuationDomain := fun s hs =>
    (hF s hs).add ((hkanalytic s).meromorphicAt.mul (hG s hs))
  have he := continuation_germs hD hJ (show EqOn D J convergenceDomain from by
    intro s hs
    rw [eD hs]
    change _ = F s + k s * G s
    rw [eF hs, eG hs]
    exact dirichlet_split hbase ν π h hh hnd s hs)
  have rk : Tendsto k (𝓝[≠] criticalParameter) (𝓝 (k criticalParameter)) :=
    (hkanalytic _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have rJ : WeakSpec.HasResidue J
      (ADeleted ν π h + k criticalParameter * ADeleted ν π (π.val * h)) := by
    unfold WeakSpec.HasResidue at rF rG ⊢
    convert rF.add (rk.mul rG) using 1
    ext z
    simp only [J, smul_eq_mul]
    ring
  have hlimit : A ν h = ADeleted ν π h + k criticalParameter * ADeleted ν π (π.val * h) := by
    apply tendsto_nhds_unique rD
    apply rJ.congr'
    filter_upwards [he] with z hz
    rw [hz]
  rw [hlimit]
  have hpow := Complex.ofReal_cpow hp.le (-(4 / 3) : ℝ)
  rw [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_ofNat] at hpow
  dsimp only [k]
  rw [criticalParameter, ← hpow]

private theorem recursion_of_comparison
    (hbase : baseFourierStatement) (hcont : continuationStatement) (hcomp : comparisonStatement) :
    recursionStatement :=
  recursion_of_comparison_and_split hcont hcomp (residue_split hbase hcont)

/-- The Gauss multiplier in the (U)-coefficient at the unscaled frequency (h). -/
private theorem deleted_gauss_twist (π : PrimaryPrime) (h : Integer) (c : DeletedModulus π) :
    cubicSymbol (primeIdeal π) c.val.val * gaussSum h c.val =
      gaussSum (π.val ^ 2 * h) c.val := by
  let b := c.val
  let χ := cubicSymbol (modulusIdeal b) π.val
  have hcop := π.property.2.coprime_iff_not_dvd.mpr c.property
  have hrecip : χ = cubicSymbol (primeIdeal π) b.val :=
    Recip.cubic_reciprocity (primeIdeal π) (modulusIdeal b) π.val b.val
      rfl rfl π.property.1 b.property.1 ((Ideal.isCoprime_span_singleton_iff _ _).mpr hcop).sup_eq
  have hp := primary_cubic_coprime_pow b.property.1 hcop.symm
  change χ ^ 3 = 1 at hp
  have h₁ := gauss_index_mul h π.val b hcop.symm
  have h₂ := gauss_index_mul (π.val * h) π.val b hcop.symm
  change χ * gaussSum (π.val * h) b = gaussSum h b at h₁
  change χ * gaussSum (π.val * (π.val * h)) b = gaussSum (π.val * h) b at h₂
  rw [show π.val * (π.val * h) = π.val ^ 2 * h by ring] at h₂
  rw [← hrecip, ← h₁, ← h₂]
  linear_combination hp * gaussSum (π.val ^ 2 * h) b

/-- The scalar equations after testing the continued dilation identity and
cancelling the common nonzero height factor. -/
private theorem comparison_of_tested_dilation
    (hscaled : ∀ (ν : Character) (π : PrimaryPrime) (h : Integer), h ≠ 0 →
      ((primeNorm π ^ (1 / 3 : ℝ) : ℝ) : ℂ) * A ν h =
        (((primeNorm π ^ (1 / 3 : ℝ) : ℝ) : ℂ) +
          ((primeNorm π ^ (-(2 / 3) : ℝ) : ℝ) : ℂ)) * ADeleted ν π h)
    (hunscaled : ∀ (ν : Character) (π : PrimaryPrime) (h : Integer), h ≠ 0 → ¬ π.val ∣ h →
      (((primeNorm π ^ (1 / 3 : ℝ) : ℝ) : ℂ) +
        ((primeNorm π ^ (-(2 / 3) : ℝ) : ℝ) : ℂ)) *
          ADeleted ν π (π.val ^ 2 * h) = 0) :
    comparisonStatement := by
  intro ν π h hh
  let P := primeNorm π
  have hp : 0 < P := by
    change 0 < primeNorm π
    rw [primeNorm_eq_norm_sq]
    exact pow_pos (prime_norm_pos π) _
  have hfactor :
      (↑(P ^ (1 / 3 : ℝ)) : ℂ) + (↑(P ^ (-(2 / 3) : ℝ)) : ℂ) =
        (↑(P ^ (1 / 3 : ℝ)) : ℂ) * (1 + (P : ℂ)⁻¹) := by
    rw [mul_add, mul_one, ← Complex.ofReal_inv, ← Real.rpow_neg_one, ← Complex.ofReal_mul,
      ← Real.rpow_add hp]
    norm_num
  have hP : (↑(P ^ (1 / 3 : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hp _).ne'
  constructor
  · apply mul_left_cancel₀ hP
    rw [← mul_assoc, ← hfactor]
    exact hscaled ν π h hh
  · intro hnd
    have hZero := hunscaled ν π h hh hnd
    change ((↑(P ^ (1 / 3 : ℝ)) : ℂ) + (↑(P ^ (-(2 / 3) : ℝ)) : ℂ)) * _ = 0 at hZero
    exact (mul_eq_zero.mp hZero).resolve_left (by
      rw [← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr
        (add_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hp _)).ne')

private theorem support_of_comparison
    (hbase : baseFourierStatement) (hcont : continuationStatement) (hcomp : comparisonStatement) :
    supportStatement :=
  support_of_recursion hcont (recursion_of_comparison hbase hcont hcomp)

private theorem transform_critical_dilate (π : PrimaryPrime) (h : Integer) (y : ℝ) :
    transform h (‖embedding π.val‖ * y) criticalParameter =
      ((primeNorm π ^ (1 / 3 : ℝ) : ℝ) : ℂ) * transform (π.val * h) y criticalParameter := by
  have hP0 : 0 ≤ primeNorm π := by rw [primeNorm_eq_norm_sq]; positivity
  have hP : 0 < primeNorm π := by rw [primeNorm_eq_norm_sq]; exact pow_pos (prime_norm_pos π) _
  have hh0 : 0 ≤ elementNorm h := by unfold elementNorm normSquared; positivity
  have hn : elementNorm (π.val * h) = primeNorm π * elementNorm h := by
    rw [primeNorm_eq_norm_sq]
    simp [elementNorm, normSquared, mul_pow]
  have hb : 4 * Real.pi * ‖embedding h / lambda‖ * (‖embedding π.val‖ * y) =
      4 * Real.pi * ‖embedding (π.val * h) / lambda‖ * y := by
    rw [map_mul, mul_div_assoc, norm_mul]
    ring
  have he : (criticalParameter - 1) / 2 = ((1 / 6 : ℝ) : ℂ) := by
    norm_num [criticalParameter]
  have hs : primeNorm π ^ (1 / 3 : ℝ) * primeNorm π ^ (1 / 6 : ℝ) = ‖embedding π.val‖ := by
    rw [← Real.rpow_add hP, show (1 / 3 : ℝ) + 1 / 6 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, primeNorm_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hscalar : (↑(primeNorm π ^ (1 / 3 : ℝ)) : ℂ) *
      (primeNorm π : ℂ) ^ ((1 / 6 : ℝ) : ℂ) = (‖embedding π.val‖ : ℂ) := by
    rw [← Complex.ofReal_cpow hP0, ← Complex.ofReal_mul, hs]
  rw [transform, transform, he, hn, hb, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hP0 hh0, ← hscalar]
  ring

open MeasureTheory Module
open scoped Pointwise
open private cellBasis cellBasis_apply lattice_eq_span from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

private def horizontalBasis : Basis (Fin 2) ℝ ℂ :=
  cellBasis.unitsSMul ![1, -1]

private theorem horizontalBasis_apply : ⇑horizontalBasis = ![(1 : ℂ), omega] := by
  funext i
  rw [horizontalBasis, Basis.unitsSMul_apply]
  rw [cellBasis_apply]
  fin_cases i <;> simp

private theorem horizontal_span :
    (Submodule.span ℤ (Set.range horizontalBasis) : Set ℂ) = lattice := by
  rw [lattice_eq_span, horizontalBasis_apply, cellBasis_apply]
  congr 1
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · have hn : (-omega) ∈ Submodule.span ℤ (Set.range ![(1 : ℂ), -omega]) :=
        Submodule.subset_span ⟨1, rfl⟩
      simpa using (Submodule.span ℤ (Set.range ![(1 : ℂ), -omega])).neg_mem hn
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact (Submodule.span ℤ (Set.range ![(1 : ℂ), omega])).neg_mem
        (Submodule.subset_span ⟨1, rfl⟩)

private theorem infinityCell_eq_parallelepiped :
    infinityCell.region = parallelepiped horizontalBasis := by
  rw [ZHeightTestSpec.PeriodCell.region, parallelepiped, horizontalBasis_apply]
  ext z
  constructor
  · rintro ⟨⟨s, t⟩, hst, rfl⟩
    refine ⟨![s, t], ?_, ?_⟩
    · refine ⟨?_, ?_⟩ <;> intro i <;> fin_cases i
      · exact hst.1.1
      · exact hst.2.1
      · exact hst.1.2
      · exact hst.2.2
    · simp [Fin.sum_univ_two, infinityCell, Complex.real_smul]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(x 0, x 1), ⟨⟨hx.1 0, hx.2 0⟩, ⟨hx.1 1, hx.2 1⟩⟩, ?_⟩
    simp [Fin.sum_univ_two, infinityCell, Complex.real_smul]

private theorem integral_infinityCell_translate {F : ℂ → ℂ}
    (hperiodic : ∀ (t : Integer) (z : ℂ), F (embedding t + z) = F z) (w : ℂ) :
    (∫ z in infinityCell.region, F (w + z) ∂haar) =
      ∫ z in infinityCell.region, F z ∂haar := by
  let B := horizontalBasis
  let L := Submodule.span ℤ (Set.range B)
  let Q := ZSpan.fundamentalDomain B
  have hfd : IsAddFundamentalDomain L Q volume := ZSpan.isAddFundamentalDomain B volume
  let e := Homeomorph.addLeft w
  have hmp : MeasurePreserving e volume volume := measurePreserving_add_left volume w
  have ht : IsAddFundamentalDomain L (e '' Q) volume :=
    hfd.image_of_equiv e.toEquiv (measurePreserving_add_left volume (-w)).quasiMeasurePreserving
      (Equiv.refl _) (fun l z => by
        change w + (l.val + z) = l.val + (w + z)
        abel)
  let : VAddInvariantMeasure L ℂ (volume : Measure ℂ) :=
    ⟨fun t _ hs => (measurePreserving_add_left volume t.val).measure_preimage hs.nullMeasurableSet⟩
  have heq : (∫ z in Q, F (w + z)) = ∫ z in Q, F z := by
    calc
      _ = ∫ z in e '' Q, F z := (hmp.setIntegral_image_emb e.measurableEmbedding F Q).symm
      _ = _ := ht.setIntegral_eq hfd (fun t z => by
        have hm := t.property
        change t.val ∈ (L : Set ℂ) at hm
        rw [horizontal_span] at hm
        obtain ⟨v, hv⟩ := hm
        change F (t.val + z) = F z
        rw [← hv, hperiodic])
  unfold haar
  simp only [Measure.restrict_smul, integral_smul_measure]
  rw [infinityCell_eq_parallelepiped]
  congr 1
  have hae := ZSpan.fundamentalDomain_ae_parallelepiped B volume
  rw [setIntegral_congr_set hae.symm, setIntegral_congr_set hae.symm]
  exact heq

open CuspSpec (coordinatesAt)
open Hyperbolic (horizontal upper)

private theorem characterAt_add (h : Integer) (z w : ℂ) :
    characterAt h (z + w) = characterAt h z * characterAt h w := by
  simp only [characterAt, mul_add, phase_add]

private theorem characterAt_period (h t : Integer) :
    characterAt h (embedding t) = 1 := by
  rw [characterAt, ← map_mul, phase_integral]

private theorem translate_coordinatesAt (t : Integer) (z : ℂ) (y : ℝ) :
    translate t (coordinatesAt z y) = coordinatesAt (embedding t + z) y := by
  ext i
  fin_cases i <;> simp [translate, coordinatesAt, add_comm]

private theorem dilate_coordinatesAt (π : PrimaryPrime) (z : ℂ) (y : ℝ) :
    dilate π (coordinatesAt z y) =
      coordinatesAt (embedding π.val * z) (‖embedding π.val‖ * y) := by
  have hz : horizontal (coordinatesAt z y) = z := by
    apply Complex.ext <;> simp [horizontal, coordinatesAt]
  unfold dilate
  rw [hz]
  rfl

private theorem periodic_horizontal {f : Series} (hf : PeriodicAtInfinity f)
    (z : ℂ) (y : ℝ) (hy : 0 < y) (s : ℂ) (hs : 2 < s.re) (t : Integer) :
    f (coordinatesAt (embedding t + z) y) s = f (coordinatesAt z y) s := by
  rw [← translate_coordinatesAt]
  exact hf s hs _ (by simpa [upper, coordinatesAt] using hy) t

private theorem exists_shift_character_ne_one (π : PrimaryPrime) (h : Integer) (hh : ¬ π.val ∣ h) :
    ∃ t : Integer, characterAt h (embedding t / embedding π.val) ≠ 1 := by
  have hp : embedding π.val ≠ 0 := fun hp =>
    π.property.2.ne_zero (embedding_injective (hp.trans (map_zero _).symm))
  have hn : embedding h / embedding π.val ∉ lattice := by
    rintro ⟨a, ha⟩
    have he := (eq_div_iff hp).mp ha
    apply hh
    refine ⟨a, embedding_injective ?_⟩
    rw [map_mul, mul_comm (embedding π.val), he]
  classical
  obtain ⟨z, hz, hne⟩ := not_forall.mp (mt (phase_dual _).mp hn)
    |>.imp (fun _ hz => not_imp.mp hz)
  obtain ⟨t, rfl⟩ := hz
  refine ⟨t, ?_⟩
  unfold characterAt
  simpa only [div_eq_mul_inv, mul_right_comm (embedding h), mul_assoc] using hne

/-- Frequencies outside the image of multiplication by the prime vanish
after dilation of a function with the original Eisenstein lattice periods. -/
private theorem coefficient_dilate_zero {f : Series} (hf : PeriodicAtInfinity f)
    (π : PrimaryPrime) (h : Integer) (hh : ¬ π.val ∣ h)
    (y : ℝ) (hy : 0 < y) (s : ℂ) (hs : 2 < s.re) :
    coefficient (fun p => f (dilate π p)) h y s = 0 := by
  let u := embedding π.val
  let Y := ‖u‖ * y
  have hu : u ≠ 0 := fun h =>
    π.property.2.ne_zero (embedding_injective (h.trans (map_zero _).symm))
  have hY : 0 < Y := mul_pos (norm_pos_iff.mpr hu) hy
  let F (z : ℂ) := f (coordinatesAt (u * z) Y) s * star (characterAt h z)
  have hperiodic (t : Integer) (z : ℂ) : F (embedding t + z) = F z := by
    dsimp only [F]
    have he : u * (embedding t + z) = embedding (π.val * t) + u * z := by
      rw [mul_add, map_mul]
    rw [he, periodic_horizontal hf _ _ hY s hs, characterAt_add, characterAt_period, one_mul]
  obtain ⟨t, ht⟩ := exists_shift_character_ne_one π h hh
  let w := embedding t / u
  have hτ (z : ℂ) : F (w + z) = star (characterAt h w) * F z := by
    dsimp only [F]
    have he : u * (w + z) = embedding t + u * z := by
      rw [mul_add]
      dsimp only [w]
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hu]
    rw [he, periodic_horizontal hf _ _ hY s hs, characterAt_add, star_mul]
    ring
  let I := ∫ z in infinityCell.region, F z ∂haar
  have hI : star (characterAt h w) * I = I := by
    calc
      _ = ∫ z in infinityCell.region, star (characterAt h w) * F z ∂haar :=
        (integral_const_mul _ _).symm
      _ = ∫ z in infinityCell.region, F (w + z) ∂haar := by
        simp_rw [hτ]
      _ = I := integral_infinityCell_translate hperiodic w
  have hk : star (characterAt h w) - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro hz
    apply ht
    simpa [w, u] using congrArg star hz
  have hzI : I = 0 := by
    apply (mul_eq_zero.mp (show (star (characterAt h w) - 1) * I = 0 by
      rw [sub_mul, one_mul, hI, sub_self])).resolve_left hk
  simpa only [coefficient, dilate_coordinatesAt] using hzI

private theorem infinityCell_compact : IsCompact infinityCell.region := by
  exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

private theorem infinityCell_volume_ne_zero : volume infinityCell.region ≠ 0 := by
  rw [infinityCell_eq_parallelepiped, ← measure_congr
    (ZSpan.fundamentalDomain_ae_parallelepiped horizontalBasis volume)]
  exact ZSpan.measure_fundamentalDomain_ne_zero horizontalBasis

private theorem integral_infinityCell_mul {F : ℂ → ℂ} (hF : Continuous F)
    (hperiodic : ∀ (t : Integer) (z : ℂ), F (embedding t + z) = F z)
    {a : Integer} (ha : a ≠ 0) :
    (∫ z in infinityCell.region, F (embedding a * z) ∂haar) =
      ∫ z in infinityCell.region, F z ∂haar := by
  let Q := infinityCell.region
  let μ : Measure ℂ := volume.restrict Q
  let u := embedding a
  have hu : u ≠ 0 := fun h => ha (embedding_injective (h.trans (map_zero _).symm))
  let : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact infinityCell_compact.measure_lt_top⟩
  have hTranslate {G : ℂ → ℂ}
      (hG : ∀ (t : Integer) (z : ℂ), G (embedding t + z) = G z) (w : ℂ) :
      (∫ z, G (w + z) ∂μ) = ∫ z, G z ∂μ := by
    have he := integral_infinityCell_translate hG w
    unfold haar at he
    simp only [Measure.restrict_smul, integral_smul_measure] at he
    have hpos : 0 < 2 / Real.sqrt 3 := by positivity
    rw [ENNReal.toReal_ofReal (le_of_lt hpos)] at he
    exact smul_right_injective ℂ hpos.ne' he
  have hperiodMul (t : Integer) (z : ℂ) :
      F (u * (embedding t + z)) = F (u * z) := by
    rw [mul_add, show u * embedding t = embedding (a * t) from (map_mul _ _ _).symm, hperiodic]
  let K (w z : ℂ) := F (u * z + w)
  have h₁ (w : ℂ) : (∫ z, K w z ∂μ) = ∫ z, F (u * z) ∂μ := by
    have ht := hTranslate (G := fun z => F (u * z)) hperiodMul (w / u)
    change (∫ z, F (u * (w / u + z)) ∂μ) = _ at ht
    simpa only [K, mul_add, ← mul_div_assoc, mul_div_cancel_left₀ _ hu, add_comm] using ht
  have h₂ (z : ℂ) : (∫ w, K w z ∂μ) = ∫ w, F w ∂μ := hTranslate hperiodic (u * z)
  have hInt : Integrable (Function.uncurry K) (μ.prod μ) := by
    unfold μ
    rw [Measure.prod_restrict]
    have hc : Continuous (Function.uncurry K) := by
      exact hF.comp ((continuous_const.mul continuous_snd).add continuous_fst)
    exact hc.continuousOn.integrableOn_compact (infinityCell_compact.prod infinityCell_compact)
  have he := integral_integral_swap hInt
  simp_rw [h₁, h₂, integral_const] at he
  have hmass : μ.real Set.univ ≠ 0 := by
    change (volume.restrict Q Set.univ).toReal ≠ 0
    rw [Measure.restrict_apply_univ]
    exact ENNReal.toReal_ne_zero.mpr ⟨infinityCell_volume_ne_zero,
      infinityCell_compact.measure_lt_top.ne⟩
  have hh := smul_right_injective ℂ hmass he
  unfold haar
  simp only [Measure.restrict_smul, integral_smul_measure]
  exact congrArg _ hh

private theorem coefficient_dilate_mul {f : Series} (hf : PeriodicAtInfinity f)
    (π : PrimaryPrime) (h : Integer)
    (y : ℝ) (hy : 0 < y) (s : ℂ) (hs : 2 < s.re)
    (hc : Continuous (fun z => f (coordinatesAt z (‖embedding π.val‖ * y)) s)) :
    coefficient (fun p => f (dilate π p)) (π.val * h) y s =
      coefficient f h (‖embedding π.val‖ * y) s := by
  let Y := ‖embedding π.val‖ * y
  let F (z : ℂ) := f (coordinatesAt z Y) s * star (characterAt h z)
  have hπ : embedding π.val ≠ 0 := fun he =>
    π.property.2.ne_zero (embedding_injective (he.trans (map_zero _).symm))
  have hY : 0 < Y := mul_pos (norm_pos_iff.mpr hπ) hy
  have hF : Continuous F := by
    apply hc.mul
    unfold characterAt phase additivePhase trace
    fun_prop
  have hper (t : Integer) (z : ℂ) : F (embedding t + z) = F z := by
    dsimp only [F]
    rw [periodic_horizontal hf _ _ hY s hs, characterAt_add, characterAt_period, one_mul]
  have hscale := integral_infinityCell_mul hF hper π.property.2.ne_zero
  unfold coefficient
  simp_rw [dilate_coordinatesAt]
  convert hscale using 2
  funext z
  simp only [F, characterAt, map_mul]
  rw [mul_comm (embedding π.val) (embedding h), mul_assoc]

private theorem continuous_series_horizontal (w : Weight) (s : ℂ)
    (h : NormalSpatial w s) (y : ℝ) (hy : 0 < y) :
    Continuous (fun z => series w (coordinatesAt z y) s) :=
  h.2.2.1.continuousOn.comp_continuous (by
    unfold coordinatesAt
    fun_prop) (fun z => by simpa [upper, coordinatesAt] using hy)

private theorem continuous_characterAt (h : Integer) : Continuous (characterAt h) := by
  unfold characterAt phase additivePhase trace
  fun_prop

private theorem coefficient_dilation_identity (ν : Character) (π : PrimaryPrime) (h : Integer)
    (s : ℂ) (hs : 2 < s.re) (y : ℝ) (hy : 0 < y) :
    coefficient (fun p => E ν (dilate π p)) h y s =
      (primeNorm π : ℂ) ^ (s / 2) * coefficient (V ν π) h y s +
      (primeNorm π : ℂ) ^ (-s / 2) * coefficient (U ν π) h y s := by
  let Q := infinityCell.region
  let : IsFiniteMeasureOnCompacts haar :=
    IsFiniteMeasureOnCompacts.smul (volume : Measure ℂ) ENNReal.ofReal_ne_top
  obtain ⟨hU, hV⟩ := (ZSeries.normal_convergence.1 ν s hs).2 π
  have hcontU := continuous_series_horizontal _ s hU y hy
  have hcontV := continuous_series_horizontal _ s hV y hy
  have hchar := (continuous_characterAt h).star
  let A := (primeNorm π : ℂ) ^ (s / 2)
  let B := (primeNorm π : ℂ) ^ (-s / 2)
  let fV (z : ℂ) := V ν π (coordinatesAt z y) s * star (characterAt h z)
  let fU (z : ℂ) := U ν π (coordinatesAt z y) s * star (characterAt h z)
  have hVint : IntegrableOn fV Q haar :=
    (hcontV.mul hchar).continuousOn.integrableOn_compact infinityCell_compact
  have hUint : IntegrableOn fU Q haar :=
    (hcontU.mul hchar).continuousOn.integrableOn_compact infinityCell_compact
  change (∫ z in Q, E ν (dilate π (coordinatesAt z y)) s * star (characterAt h z) ∂haar) =
    A * (∫ z in Q, fV z ∂haar) + B * (∫ z in Q, fU z ∂haar)
  calc
    _ = ∫ z in Q, (A * fV z + B * fU z) ∂haar := by
      apply setIntegral_congr_fun infinityCell_compact.measurableSet
      intro z _
      dsimp only []
      rw [ZSeries.dilation_identity ν π s hs _ (by simpa [upper, coordinatesAt] using hy)]
      unfold fV fU A B
      ring
    _ = _ := by
      rw [integral_add (hVint.const_mul A) (hUint.const_mul B), integral_const_mul,
        integral_const_mul]

private theorem coefficient_dilation_at_multiple (ν : Character) (π : PrimaryPrime) (h : Integer)
    (s : ℂ) (hs : 2 < s.re) (y : ℝ) (hy : 0 < y) :
    coefficient (E ν) h (‖embedding π.val‖ * y) s =
      (primeNorm π : ℂ) ^ (s / 2) * coefficient (V ν π) (π.val * h) y s +
      (primeNorm π : ℂ) ^ (-s / 2) * coefficient (U ν π) (π.val * h) y s := by
  have hp : embedding π.val ≠ 0 := fun he =>
    π.property.2.ne_zero (embedding_injective (he.trans (map_zero _).symm))
  have hY := mul_pos (norm_pos_iff.mpr hp) hy
  have hc := continuous_series_horizontal _ s (ZSeries.normal_convergence.1 ν s hs).1 _ hY
  rw [← coefficient_dilate_mul (ZSeries.periodicity_at_infinity ν).1 π h y hy s hs hc]
  exact coefficient_dilation_identity ν π _ s hs y hy

private theorem coefficient_dilation_at_coprime (ν : Character) (π : PrimaryPrime) (h : Integer)
    (hh : ¬ π.val ∣ h) (s : ℂ) (hs : 2 < s.re) (y : ℝ) (hy : 0 < y) :
    0 = (primeNorm π : ℂ) ^ (s / 2) * coefficient (V ν π) h y s +
      (primeNorm π : ℂ) ^ (-s / 2) * coefficient (U ν π) h y s := by
  rw [← coefficient_dilation_identity ν π h s hs y hy]
  exact (coefficient_dilate_zero (ZSeries.periodicity_at_infinity ν).1 π h hh y hy s hs).symm

private theorem integral_periodization (F : ℂ → ℂ) (hF : Integrable F haar) :
    (∑' t : Integer, ∫ z in infinityCell.region, F (embedding t + z) ∂haar) =
      ∫ z, F z ∂haar := by
  let L := Submodule.span ℤ (Set.range horizontalBasis)
  let Q := ZSpan.fundamentalDomain horizontalBasis
  let e : Integer ≃ L := Equiv.ofBijective
    (fun t => ⟨embedding t, by
      change embedding t ∈ (L : Set ℂ)
      rw [horizontal_span]
      exact ⟨t, rfl⟩⟩)
    ⟨fun _ _ h => embedding_injective (congrArg Subtype.val h), fun z => by
      have hz := z.property
      change z.val ∈ (L : Set ℂ) at hz
      rw [horizontal_span] at hz
      obtain ⟨t, ht⟩ := hz
      exact ⟨t, Subtype.ext ht⟩⟩
  let : VAddInvariantMeasure L ℂ haar := ⟨fun t _ hs => by
    unfold haar
    simp only [Measure.smul_apply]
    exact congrArg (_ • ·) ((measurePreserving_add_left volume t.val).measure_preimage hs.nullMeasurableSet)⟩
  have hfd : IsAddFundamentalDomain L Q haar := ZSpan.isAddFundamentalDomain horizontalBasis haar
  have heq : Q =ᵐ[haar] infinityCell.region := by
    rw [infinityCell_eq_parallelepiped]
    exact Measure.ae_smul_measure (ZSpan.fundamentalDomain_ae_parallelepiped horizontalBasis volume) _
  calc
    _ = ∑' l : L, ∫ z in Q, F (l.val + z) ∂haar := by
      rw [← e.tsum_eq]
      apply tsum_congr
      intro t
      exact setIntegral_congr_set heq.symm
    _ = _ := (hfd.integral_eq_tsum'' _ hF).symm

open private norm_phase from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

private theorem star_characterAt_eq_fourierKernel (h : Integer) (z : ℂ) :
    star (characterAt h z) = fourierKernel z (embedding h) := by
  change star (phase (embedding h * z)) = phase (-(z * embedding h))
  rw [mul_comm z (embedding h)]
  let w := embedding h * z
  have hnorm : ‖phase w‖ = 1 := norm_phase w
  apply mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero))
  calc
    phase w * star (phase w) = 1 := by
      change phase w * (starRingEnd ℂ) (phase w) = 1
      rw [Complex.mul_conj]
      norm_num [Complex.normSq_eq_norm_sq, hnorm]
    _ = phase w * phase (-w) := by
      rw [← phase_add, add_neg_cancel]
      simpa only [map_zero] using (phase_integral 0).symm

private theorem characterAt_star_shift (h : Integer) (a z : ℂ) :
    star (characterAt h z) = characterAt h a * star (characterAt h (a + z)) := by
  rw [characterAt_add, star_mul]
  have hnorm := norm_phase (embedding h * a)
  have h₁ : characterAt h a * star (characterAt h a) = 1 := by
    change phase (embedding h * a) * (starRingEnd ℂ) (phase (embedding h * a)) = 1
    rw [Complex.mul_conj]
    norm_num [Complex.normSq_eq_norm_sq, hnorm]
  rw [mul_comm (star (characterAt h z)), ← mul_assoc, h₁, one_mul]

private theorem twisted_periodization_integral (h : Integer) (s : ℂ) (y : ℝ)
    (hh : h ≠ 0) (hs : 2 < s.re) (hy : 0 < y) (a : ℂ) :
    let radial (z : ℂ) := (y : ℂ) ^ s / ((normSquared z + y ^ 2 : ℝ) : ℂ) ^ s
    (∑' t : Integer, ∫ z in infinityCell.region,
        radial (a + (embedding t + z)) * star (characterAt h z) ∂haar) =
      characterAt h a * transform h y s := by
  let radial (z : ℂ) := (y : ℂ) ^ s / ((normSquared z + y ^ 2 : ℝ) : ℂ) ^ s
  have he : embedding h ≠ 0 := fun he => hh (embedding_injective (he.trans (map_zero _).symm))
  obtain ⟨hRad, hFourier⟩ := Bessel.fourier s y (embedding h) hs hy he
  let G (z : ℂ) := radial z * star (characterAt h z)
  have hG : Integrable G haar := by
    change Integrable radial haar at hRad
    apply hRad.mono (f := G) (hRad.aestronglyMeasurable.mul (continuous_characterAt h).star.aestronglyMeasurable)
    filter_upwards with z
    simp [G, characterAt, norm_phase]
  have hM (v : ℂ) : MeasurePreserving (fun z : ℂ => v + z) haar haar := by
    refine ⟨continuous_const.add continuous_id |>.measurable, ?_⟩
    unfold haar
    rw [Measure.map_smul _
      (show Continuous (fun z : ℂ => v + z) from continuous_const.add continuous_id).measurable.aemeasurable,
      (measurePreserving_add_left volume v).map_eq]
  have hShift : Integrable (fun z => G (a + z)) haar :=
    (hM a).integrable_comp_of_integrable hG
  have hTerm (t : Integer) (z : ℂ) :
      radial (a + (embedding t + z)) * star (characterAt h z) =
        characterAt h a * G (a + (embedding t + z)) := by
    unfold G
    have hp := characterAt_star_shift h a (embedding t + z)
    rw [characterAt_add h (embedding t), characterAt_period, one_mul] at hp
    rw [hp, mul_left_comm]
  change (∑' t : Integer, ∫ z in infinityCell.region,
    radial (a + (embedding t + z)) * star (characterAt h z) ∂haar) = _
  simp_rw [hTerm, integral_const_mul]
  rw [tsum_mul_left, integral_periodization _ hShift]
  rw [(hM a).integral_comp (Homeomorph.addLeft a).measurableEmbedding]
  have hGFourier : (∫ z, G z ∂haar) = transform h y s := by
    simp only [G, star_characterAt_eq_fourierKernel]
    exact hFourier
  rw [hGFourier]

private theorem coefficient_eq_tsum_row {w : Weight} (s : ℂ) (hs : NormalSpatial w s)
    (h : Integer) (y : ℝ) (hy : 0 < y) :
    let T (v : PrimitiveRow) := ∫ z in infinityCell.region,
      summand w s v (coordinatesAt z y) * star (characterAt h z) ∂haar
    Summable T ∧ coefficient (series w) h y s = ∑' v, T v := by
  let Q := infinityCell.region
  let p (z : ℂ) := coordinatesAt z y
  have hp : Continuous p := by unfold p coordinatesAt; fun_prop
  have hu (z : ℂ) : p z ∈ upper := by simpa [upper, p, coordinatesAt] using hy
  let K := p '' Q
  obtain ⟨B, hB, hb⟩ := hs.2.1 K (infinityCell_compact.image hp)
    (by rintro _ ⟨z, _, rfl⟩; exact hu z) 0
  let F (v : PrimitiveRow) (z : ℂ) := summand w s v (p z) * star (characterAt h z)
  let μ := haar.restrict Q
  let : IsFiniteMeasureOnCompacts haar :=
    IsFiniteMeasureOnCompacts.smul (volume : Measure ℂ) ENNReal.ofReal_ne_top
  let : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact infinityCell_compact.measure_lt_top⟩
  have hf (v : PrimitiveRow) : Integrable (F v) μ := by
    have hc := (hs.1 v).continuousOn.comp_continuous hp (fun z => hu z)
    exact (hc.mul (continuous_characterAt h).star).continuousOn.integrableOn_compact infinityCell_compact
  have hn : Summable (fun v => ∫ z, ‖F v z‖ ∂μ) := by
    apply (hB.mul_left (μ.real univ)).of_nonneg_of_le (fun v => integral_nonneg (fun z => norm_nonneg _))
    intro v
    rw [← smul_eq_mul (α := ℝ), ← integral_const]
    apply integral_mono_ae (hf v).norm (integrable_const _)
    filter_upwards [ae_restrict_mem infinityCell_compact.measurableSet (μ := haar)] with z hz
    have hbound := hb v (p z) ⟨z, hz, rfl⟩
    simpa [F, norm_mul, characterAt, norm_phase, norm_iteratedFDeriv_zero] using hbound
  let : Countable Integer := Function.Injective.countable
    (f := fun z : Integer => (z.re, z.im)) fun x z h =>
      QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hT := hasSum_integral_of_summable_integral_norm hf hn
  refine ⟨hT.summable, ?_⟩
  change (∫ z, (∑' v : PrimitiveRow, summand w s v (p z)) * star (characterAt h z) ∂μ) =
    ∑' v, ∫ z, F v z ∂μ
  simp_rw [← tsum_mul_right]
  exact hT.tsum_eq.symm

private theorem kernel_at_horizontal_shift (c : PrimaryModulus) (r t : Integer) (z : ℂ)
    (s : ℂ) (y : ℝ) (hy : 0 < y) :
    (Hyperbolic.rowHeight (embedding c.val) (embedding (r + c.val * t)) (coordinatesAt z y) : ℂ) ^ s =
      (elementNorm c.val : ℂ) ^ (-s) *
        ((y : ℂ) ^ s / ((normSquared (embedding r / embedding c.val + (embedding t + z)) +
          y ^ 2 : ℝ) : ℂ) ^ s) := by
  let a := embedding c.val
  let W := embedding r / a + (embedding t + z)
  have ha : a ≠ 0 := fun he => c.property.2 (embedding_injective (he.trans (map_zero _).symm))
  have hx : horizontal (coordinatesAt z y) = z := by apply Complex.ext <;> simp [horizontal, coordinatesAt]
  have h₂ : coordinatesAt z y 2 = y := rfl
  have hZ : embedding c.val * z + embedding (r + c.val * t) = a * W := by
    rw [map_add, map_mul]
    change a * z + (embedding r + a * embedding t) = a * W
    dsimp only [W]
    rw [mul_add, ← mul_div_assoc, mul_div_cancel_left₀ _ ha]
    ring
  have hn : 0 ≤ elementNorm c.val := by unfold elementNorm normSquared; positivity
  have hd : 0 ≤ normSquared W + y ^ 2 := by unfold normSquared; positivity
  unfold Hyperbolic.rowHeight
  rw [hx, h₂, hZ]
  have hfactor : ‖a * W‖ ^ 2 + ‖a‖ ^ 2 * y ^ 2 = elementNorm c.val * (normSquared W + y ^ 2) := by
    simp only [elementNorm, normSquared, norm_mul, mul_pow]
    ring
  change ((y / (‖a * W‖ ^ 2 + ‖a‖ ^ 2 * y ^ 2) : ℝ) : ℂ) ^ s = _
  rw [hfactor, Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hy.le (mul_nonneg hn hd),
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hn hd]
  rw [Complex.cpow_neg, div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv]
  ring

open private primitiveRowsByFirst residueTranslateEquiv primitive_shift_iff from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cusp
open private primitivePair W_primary prime_symbol_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeries

private theorem isCoprime_of_quotient_unit {c d : Integer}
    (hu : IsUnit (Ideal.Quotient.mk (principal c) d)) : IsCoprime c d := by
  let q := Ideal.Quotient.mk (principal c)
  obtain ⟨v, hv⟩ := hu
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑v⁻¹ : Integer ⧸ principal c)
  change q b = _ at hb
  have hmem : 1 - b * d ∈ principal c := Ideal.Quotient.eq_zero_iff_mem.mp (by
    change q (1 - b * d) = 0
    rw [map_sub, map_one, map_mul, hb, ← hv, Units.inv_mul, sub_self])
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hmem
  exact ⟨a, b, by linear_combination -ha⟩

private theorem cubicSymbol_non_coprime (c : PrimaryModulus) (d : Integer)
    (hn : ¬IsCoprime c.val d) : cubicSymbol (modulusIdeal c) d = 0 :=
  (Symbols.symbol_nonunit 3 (modulusIdeal c) 1 d (Or.inr (Or.inl rfl))
    (fun _P hP hle => primary_three_not_mem c.property.1 hP
      (hle (Ideal.mem_span_singleton_self _)))).mpr (fun hu => hn (isCoprime_of_quotient_unit hu))

private theorem u_coefficient_at_any_index (ν : Character) (π : PrimaryPrime) (h : Integer)
    (hh : h ≠ 0) (s : ℂ) (hs : 2 < s.re) (y : ℝ) (hy : 0 < y) :
    coefficient (U ν π) h y s = transform h y s * deletedSeries ν π (π.val ^ 2 * h) s := by
  classical
  let : Countable Integer := Function.Injective.countable
    (f := fun z : Integer => (z.re, z.im)) fun x z h =>
      QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  let T (v : PrimitiveRow) := ∫ z in infinityCell.region,
    summand (uWeight ν π) s v (coordinatesAt z y) * star (characterAt h z) ∂haar
  obtain ⟨hT, he⟩ := coefficient_eq_tsum_row s
    ((ZSeries.normal_convergence.1 ν s hs).2 π).1 h y hy
  change Summable T at hT
  change coefficient (U ν π) h y s = ∑' v, T v at he
  let R (c : Integer) (d : {d : Integer // IsCoprime c d}) :=
    T (primitiveRowsByFirst ⟨c, d⟩)
  have hR : Summable (fun cd : Σ c : Integer, {d : Integer // IsCoprime c d} => R cd.1 cd.2) :=
    hT.comp_injective primitiveRowsByFirst.injective
  let S : Set Integer := {c | (IsPrimary c ∧ c ≠ 0) ∧ ¬ π.val ∣ c}
  have hS : Function.support (fun c => ∑' d, R c d) ⊆ S := by
    intro c hc
    by_contra! hbad
    have hzero (d : {d : Integer // IsCoprime c d}) :
        uWeight ν π (primitiveRowsByFirst ⟨c, d⟩) = 0 := by
      change characterValue ν c * KubSpec.W ![c, d.val] * cubicSymbol (primeIdeal π) c = 0
      by_cases hcp : IsPrimary c
      · have hdiv : π.val ∣ c := by simpa [S, hcp, primary_nonzero hcp] using hbad
        rw [prime_symbol_zero hdiv, mul_zero]
      · simp [characterValue, hcp]
    apply hc
    trans (∑' _ : {d : Integer // IsCoprime c d}, (0 : ℂ))
    · apply tsum_congr
      intro d
      simp [R, T, summand, hzero]
    · exact tsum_zero
  have hGrouped : coefficient (U ν π) h y s = ∑' c : DeletedModulus π,
      ∑' d : {d : Integer // IsCoprime c.val.val d}, R c.val.val d := by
    let I : DeletedModulus π ≃ S :=
      ⟨fun c => ⟨c.val.val, c.val.property, c.property⟩,
        fun c => ⟨⟨c.val, c.property.1⟩, c.property.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [he, ← primitiveRowsByFirst.tsum_eq, hR.tsum_sigma,
      ← tsum_subtype_eq_of_support_subset hS, ← I.tsum_eq]
    rfl
  have hFixed (c : DeletedModulus π) :
      (∑' d : {d : Integer // IsCoprime c.val.val d}, R c.val.val d) =
        transform h y s * dirichletTerm ν (π.val ^ 2 * h) s c.val := by
    let C := c.val.val
    let q := principal C
    let A := characterValue ν C * cubicSymbol (primeIdeal π) C * (elementNorm C : ℂ) ^ (-s)
    let W (d : Integer) :=
      if hp : IsCoprime C d then R C ⟨d, hp⟩ else 0
    have hW : Summable W := by
      let S : Set Integer := {d | IsCoprime C d}
      have hsub : Summable (fun d : S => W d.val) :=
        (hR.sigma_factor C).congr (fun d => by simp [W, d.property])
      have hind : Summable (S.indicator W) := summable_subtype_iff_indicator.mp hsub
      apply hind.congr
      intro d
      by_cases hd : IsCoprime C d <;> simp [S, W, hd]
    let I := residueTranslateEquiv C c.val.property.2
    have hWI : Summable (fun dt : (Integer ⧸ q) × Integer => W (I dt)) :=
      hW.comp_injective I.injective
    have hRow (d : Integer ⧸ q) (t : Integer) :
        W (I (d, t)) =
          (A * cubicSymbol (modulusIdeal c.val) (representative C d)) *
          (∫ z in infinityCell.region,
            ((y : ℂ) ^ s /
              ((normSquared (embedding (representative C d) / embedding C + (embedding t + z)) +
                y ^ 2 : ℝ) : ℂ) ^ s) * star (characterAt h z) ∂haar) := by
      let r := representative C d
      have heq : IsCoprime C (r + C * t) ↔ IsCoprime C r := primitive_shift_iff C r t
      by_cases hd : IsCoprime C r
      · let D := r + C * t
        let v := primitivePair C D (heq.mpr hd)
        rw [show I (d, t) = D from rfl]
        change (if hp : IsCoprime C D then R C ⟨D, hp⟩ else 0) = _
        rw [dite_eq_left (heq.mpr hd)]
        have hWeight := W_primary v c.val.property.1
        have hmod :
            Ideal.Quotient.mk q D = Ideal.Quotient.mk q r := by
          have hc : Ideal.Quotient.mk q C = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
          dsimp only [D]
          rw [map_add, map_mul, hc, zero_mul, add_zero]
        have hz := Symbols.symbol_mk_eq 3 (modulusIdeal c.val) 1 D r hmod
        change cubicSymbol (modulusIdeal c.val) D = cubicSymbol (modulusIdeal c.val) r at hz
        change KubSpec.W v.val = cubicSymbol (modulusIdeal c.val) D at hWeight
        rw [hz] at hWeight
        change (∫ z in infinityCell.region,
          summand (uWeight ν π) s v (coordinatesAt z y) * star (characterAt h z) ∂haar) = _
        rw [← integral_const_mul]
        apply setIntegral_congr_fun infinityCell_compact.measurableSet
        intro z _
        dsimp only []
        unfold summand uWeight eWeight kernelTerm
        rw [hWeight]
        change (characterValue ν C * _ * cubicSymbol (primeIdeal π) C) *
          ((Hyperbolic.rowHeight (embedding C) (embedding (r + C * t)) (coordinatesAt z y) : ℂ) ^ s) * _ = _
        rw [kernel_at_horizontal_shift c.val r t z s y hy]
        unfold A
        ring
      · change (if hp : IsCoprime C (r + C * t) then R C ⟨_, hp⟩ else 0) = _
        rw [dite_eq_right (fun hp => hd (heq.mp hp)), cubicSymbol_non_coprime c.val r hd, mul_zero, zero_mul]
    have hSum (d : Integer ⧸ q) : (∑' t, W (I (d, t))) =
        (A * cubicSymbol (modulusIdeal c.val) (representative C d)) *
          (characterAt h (embedding (representative C d) / embedding C) * transform h y s) := by
      simp_rw [hRow, tsum_mul_left]
      rw [twisted_periodization_integral h s y hh hs hy]
    have hInitial : (∑' d : {d : Integer // IsCoprime C d}, R C d) = ∑' d : Integer, W d := by
      rw [← tsum_subtype_eq_of_support_subset (s := {d | IsCoprime C d})
        (show Function.support W ⊆ {d | IsCoprime C d} from fun d hd => by
          by_contra h
          exact hd (dite_eq_right h))]
      apply tsum_congr
      intro d
      simp [W, d.property]
    change (∑' d : {d : Integer // IsCoprime C d}, R C d) = _
    rw [hInitial, ← I.tsum_eq, hWI.tsum_prod]
    simp_rw [hSum]
    have hRewrite (d : Integer ⧸ q) :
        characterAt h (embedding (representative C d) / embedding C) =
          phase (embedding (h * representative C d) / embedding C) := by
      rw [characterAt, map_mul, mul_div_assoc]
    simp_rw [hRewrite, show ∀ x z : ℂ, (A * x) * (z * transform h y s) =
      (A * transform h y s) * (x * z) by intros; ring, tsum_mul_left]
    change A * transform h y s * gaussSum h c.val = _
    rw [dirichletTerm, ← deleted_gauss_twist π h c]
    unfold A
    ring
  rw [hGrouped]
  simp_rw [hFixed, tsum_mul_left]
  rfl

private theorem transform_dilate (π : PrimaryPrime) (h : Integer) (y : ℝ) (s : ℂ) :
    transform h (‖embedding π.val‖ * y) s =
      (‖embedding π.val‖ : ℂ) * (primeNorm π : ℂ) ^ (-((s - 1) / 2)) *
        transform (π.val * h) y s := by
  have hP0 : 0 ≤ primeNorm π := by rw [primeNorm_eq_norm_sq]; positivity
  have hP : 0 < primeNorm π := by rw [primeNorm_eq_norm_sq]; exact pow_pos (prime_norm_pos π) _
  have hh0 : 0 ≤ elementNorm h := by unfold elementNorm normSquared; positivity
  have hn : elementNorm (π.val * h) = primeNorm π * elementNorm h := by
    rw [primeNorm_eq_norm_sq]
    simp [elementNorm, normSquared, mul_pow]
  have hb : 4 * Real.pi * ‖embedding h / lambda‖ * (‖embedding π.val‖ * y) =
      4 * Real.pi * ‖embedding (π.val * h) / lambda‖ * y := by
    rw [map_mul, mul_div_assoc, norm_mul]
    ring
  have hp : (primeNorm π : ℂ) ^ ((s - 1) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hP.ne'))
  rw [transform, transform, hn, hb, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hP0 hh0, Complex.cpow_neg]
  field_simp

private theorem analytic_prime_power (π : PrimaryPrime) {q : ℂ → ℂ} {s : ℂ}
    (hq : AnalyticAt ℂ q s) :
    AnalyticAt ℂ (fun z => (primeNorm π : ℂ) ^ (q z)) s := by
  have hP : 0 < primeNorm π := by rw [primeNorm_eq_norm_sq]; exact pow_pos (prime_norm_pos π) _
  simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hP.ne')]
  exact (analyticAt_const.mul hq).cexp

private theorem residue_of_analytic_mul {J F : ℂ → ℂ} {r : ℂ}
    (hJ : AnalyticAt ℂ J criticalParameter) (hr : WeakSpec.HasResidue F r) :
    WeakSpec.HasResidue (fun s => J s * F s) (J criticalParameter * r) := by
  have h := hJ.continuousAt.tendsto.mono_left
    (show 𝓝[≠] criticalParameter ≤ 𝓝 criticalParameter from nhdsWithin_le_nhds)
  unfold WeakSpec.HasResidue at hr ⊢
  convert h.mul hr using 1
  ext z
  simp only [smul_eq_mul]
  ring

private theorem residue_of_matching_meromorphic_germs {F G : ℂ → ℂ} {a b : ℂ}
    (hf : MeromorphicOn F continuationDomain) (hg : MeromorphicOn G continuationDomain)
    (he : F =ᶠ[𝓝[≠] (3 : ℂ)] G)
    (ha : WeakSpec.HasResidue F a) (hb : WeakSpec.HasResidue G b) : a = b := by
  have h := continuation_germs_from_neighborhood hf hg
    (convergence_subset three_mem_convergence) he
  apply tendsto_nhds_unique ha
  apply hb.congr'
  filter_upwards [h] with z hz
  rw [hz]

private theorem prime_power_critical_values (π : PrimaryPrime) :
    (primeNorm π : ℂ) ^ (criticalParameter / 2) =
      ((primeNorm π ^ (2 / 3 : ℝ) : ℝ) : ℂ) ∧
    (primeNorm π : ℂ) ^ (-criticalParameter / 2) =
      ((primeNorm π ^ (-(2 / 3) : ℝ) : ℝ) : ℂ) ∧
    (‖embedding π.val‖ : ℂ) * (primeNorm π : ℂ) ^ (-((criticalParameter - 1) / 2)) =
      ((primeNorm π ^ (1 / 3 : ℝ) : ℝ) : ℂ) := by
  have hp : 0 < primeNorm π := by rw [primeNorm_eq_norm_sq]; exact pow_pos (prime_norm_pos π) _
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.ofReal_cpow hp.le]
    congr 1
    norm_num [criticalParameter]
  · rw [Complex.ofReal_cpow hp.le]
    congr 1
    norm_num [criticalParameter]
  · have hNorm : ‖embedding π.val‖ = primeNorm π ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, primeNorm_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    have he : -((criticalParameter - 1) / 2) = ((-(1 / 6 : ℝ)) : ℂ) := by
      push_cast
      norm_num [criticalParameter]
    rw [hNorm, he]
    have hr := Complex.ofReal_cpow hp.le (-(1 / 6 : ℝ))
    rw [Complex.ofReal_neg] at hr
    rw [← hr, ← Complex.ofReal_mul, ← Real.rpow_add hp]
    norm_num

private theorem tested_meromorphic_dilation {F Uc Vc : ℂ → ℂ} {e u v : ℂ}
    (π : PrimaryPrime) (hf : MeromorphicOn F continuationDomain)
    (hu : MeromorphicOn Uc continuationDomain) (hv : MeromorphicOn Vc continuationDomain)
    (he : F =ᶠ[𝓝[≠] (3 : ℂ)] fun s => (primeNorm π : ℂ) ^ (s / 2) * Vc s +
      (primeNorm π : ℂ) ^ (-s / 2) * Uc s)
    (hre : WeakSpec.HasResidue F e) (hru : WeakSpec.HasResidue Uc u)
    (hrv : WeakSpec.HasResidue Vc v)
    (hrel : u = ((primeNorm π ^ (1 / 3 : ℝ) : ℝ) : ℂ) * v) :
    e = (((primeNorm π ^ (1 / 3 : ℝ) : ℝ) : ℂ) +
      ((primeNorm π ^ (-(2 / 3) : ℝ) : ℝ) : ℂ)) * u := by
  let P := primeNorm π
  let W (s : ℂ) := (P : ℂ) ^ (s / 2) * Vc s + (P : ℂ) ^ (-s / 2) * Uc s
  have h₁ (x : ℂ) : AnalyticAt ℂ (fun s => (P : ℂ) ^ (s / 2)) x :=
    analytic_prime_power π (analyticAt_id.div_const)
  have h₂ (x : ℂ) : AnalyticAt ℂ (fun s => (P : ℂ) ^ (-s / 2)) x :=
    analytic_prime_power π (analyticAt_id.neg.div_const)
  have hW : MeromorphicOn W continuationDomain := fun s hs =>
    ((h₁ s).meromorphicAt.mul (hv s hs)).add ((h₂ s).meromorphicAt.mul (hu s hs))
  have hRes₁ := residue_of_analytic_mul (h₁ _) hrv
  have hRes₂ := residue_of_analytic_mul (h₂ _) hru
  have hRes : WeakSpec.HasResidue W
      ((P : ℂ) ^ (criticalParameter / 2) * v + (P : ℂ) ^ (-criticalParameter / 2) * u) := by
    unfold WeakSpec.HasResidue at hRes₁ hRes₂ ⊢
    convert hRes₁.add hRes₂ using 1
    ext s
    simp only [W, smul_add]
  rw [residue_of_matching_meromorphic_germs hf hW he hre hRes]
  have hP : 0 < P := by
    change 0 < primeNorm π
    rw [primeNorm_eq_norm_sq]
    exact pow_pos (prime_norm_pos π) _
  have hPower : P ^ (2 / 3 : ℝ) = P ^ (1 / 3 : ℝ) * P ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hP]
    norm_num
  obtain ⟨hP₁, hP₂, _⟩ := prime_power_critical_values π
  change (primeNorm π : ℂ) ^ (criticalParameter / 2) * v +
    (primeNorm π : ℂ) ^ (-criticalParameter / 2) * u = _
  rw [hP₁, hP₂]
  change ((P ^ (2 / 3 : ℝ) : ℝ) : ℂ) * v + _ = _
  rw [hPower, Complex.ofReal_mul, mul_assoc]
  change (((P ^ (1 / 3 : ℝ) : ℝ) : ℂ) * (((P ^ (1 / 3 : ℝ) : ℝ) : ℂ) * v)) + _ = _
  rw [← hrel, add_mul]

private def testedCoefficient (a b : ℝ) (φ : ℝ → ℂ) (f : Series) (h : Integer) (s : ℂ) : ℂ :=
  ∫ y in Icc a b, coefficient f h y s * φ y

private theorem tested_coefficient_integrable {w : Weight} (s : ℂ) (hw : NormalSpatial w s)
    (h : Integer) (a b : ℝ) (ha : 0 < a) (φ : ℝ → ℂ) (hφ : Continuous φ) :
    IntegrableOn (fun y => coefficient (series w) h y s * φ y) (Icc a b) := by
  let J := Icc a b
  let Q := infinityCell.region
  let μ : Measure ℝ := volume.restrict J
  let ρ : Measure ℂ := haar.restrict Q
  let P (p : ℝ × ℂ) := coordinatesAt p.2 p.1
  let H (p : ℝ × ℂ) := series w (P p) s * star (characterAt h p.2) * φ p.1
  let : IsFiniteMeasureOnCompacts haar :=
    IsFiniteMeasureOnCompacts.smul (volume : Measure ℂ) ENNReal.ofReal_ne_top
  have hcP : Continuous P := by unfold P coordinatesAt; fun_prop
  have hc : ContinuousOn H (J ×ˢ Q) :=
    (((hw.2.2.1.continuousOn).comp hcP.continuousOn (fun p hp => by
      have hy : 0 < p.1 := ha.trans_le hp.1.1
      simpa [upper, P, coordinatesAt] using hy)).mul
      ((continuous_characterAt h).star.comp continuous_snd).continuousOn).mul
      (hφ.comp continuous_fst).continuousOn
  have hI : Integrable H (μ.prod ρ) := by
    unfold μ ρ
    rw [Measure.prod_restrict]
    exact hc.integrableOn_compact (isCompact_Icc.prod infinityCell_compact)
  change Integrable _ μ
  convert hI.integral_prod_left using 1
  funext y
  symm
  exact integral_mul_const (φ y) (fun z => series w (coordinatesAt z y) s *
    star (characterAt h z))

private theorem tested_linear_identity (ν : Character) (π : PrimaryPrime) (h : Integer)
    (s : ℂ) (hs : 2 < s.re) (a b : ℝ) (ha : 0 < a)
    (φ : ℝ → ℂ) (hφ : Continuous φ) (F : ℝ → ℂ)
    (hF : ∀ y ∈ Icc a b, F y = (primeNorm π : ℂ) ^ (s / 2) * coefficient (V ν π) h y s +
      (primeNorm π : ℂ) ^ (-s / 2) * coefficient (U ν π) h y s) :
    (∫ y in Icc a b, F y * φ y) =
      (primeNorm π : ℂ) ^ (s / 2) * testedCoefficient a b φ (V ν π) h s +
      (primeNorm π : ℂ) ^ (-s / 2) * testedCoefficient a b φ (U ν π) h s := by
  obtain ⟨hU, hV⟩ := (ZSeries.normal_convergence.1 ν s hs).2 π
  have iV := tested_coefficient_integrable s hV h a b ha φ hφ
  have iU := tested_coefficient_integrable s hU h a b ha φ hφ
  calc
    _ = ∫ y in Icc a b, ((primeNorm π : ℂ) ^ (s / 2) * (coefficient (V ν π) h y s * φ y) +
        (primeNorm π : ℂ) ^ (-s / 2) * (coefficient (U ν π) h y s * φ y)) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro y hy
      dsimp only []
      rw [hF y hy]
      ring
    _ = _ := by
      unfold V U testedCoefficient
      rw [integral_add (iV.const_mul _) (iU.const_mul _), integral_const_mul, integral_const_mul]

private theorem tested_U_identity (ν : Character) (π : PrimaryPrime) (h : Integer) (hh : h ≠ 0)
    (s : ℂ) (hs : 2 < s.re) (a b : ℝ) (ha : 0 < a) (φ : ℝ → ℂ) :
    testedCoefficient a b φ (U ν π) h s =
      heightIntegral a b φ h s * deletedSeries ν π (π.val ^ 2 * h) s := by
  unfold testedCoefficient heightIntegral
  rw [← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  dsimp only []
  rw [u_coefficient_at_any_index ν π h hh s hs y (ha.trans_le hy.1)]
  ring

private def VResidueTest : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime) (h : Integer), h ≠ 0 →
    ∀ (a b : ℝ), 0 < a → a < b →
    ∀ (φ : ℝ → ℂ), ZHeightTestSpec.HeightTest a b φ →
    ∃ (Vc : ℂ → ℂ) (v : ℂ),
      MeromorphicOn Vc continuationDomain ∧
      Vc =ᶠ[𝓝[≠] (3 : ℂ)] testedCoefficient a b φ (V ν π) h ∧
      WeakSpec.HasResidue Vc v ∧
      heightIntegral a b φ h criticalParameter * ADeleted ν π (π.val ^ 2 * h) =
        ((primeNorm π ^ (1 / 3 : ℝ) : ℝ) : ℂ) * v

private theorem comparison_of_VResidueTest
    (hbase : baseFourierStatement) (hcont : continuationStatement)
    (hheight : heightIntegralStatement) (hVTest : VResidueTest) :
    comparisonStatement := by
  apply comparison_of_tested_dilation
  · intro ν π h hh
    have hp : π.val * h ≠ 0 := mul_ne_zero π.property.2.ne_zero hh
    have hres := residue_spec_conditional hcont
    obtain ⟨D, hD, eD, _, rD⟩ := (hres.1 ν h hh _).mpr rfl
    obtain ⟨Ddel, hDdel, eDdel, _, rDdel⟩ := (hres.2 ν π h hh _).mpr rfl
    obtain ⟨hI, φ, hφ, _, _, hpos, _⟩ :=
      hheight _ hp 1 2 (by norm_num) (by norm_num)
    obtain ⟨Vc, v, hVc, eVc, rVc, hRel⟩ := hVTest ν π _ hp 1 2
      (by norm_num) (by norm_num) φ hφ
    let J := heightIntegral 1 2 φ (π.val * h)
    let r := primeNorm π
    let k (s : ℂ) := (‖embedding π.val‖ : ℂ) * (r : ℂ) ^ (-((s - 1) / 2))
    have hk (s : ℂ) : AnalyticAt ℂ k s := analyticAt_const.mul
      (analytic_prime_power π ((analyticAt_id.sub analyticAt_const).div_const.neg))
    let Etest (s : ℂ) := k s * J s * D s
    let Utest (s : ℂ) := J s * Ddel s
    have hJ := hI φ hφ
    have hE : MeromorphicOn Etest continuationDomain := fun z hz =>
      ((((hk z).mul (hJ z hz)).meromorphicAt).mul (hD z hz))
    have hU : MeromorphicOn Utest continuationDomain := fun z hz =>
      (hJ z hz).meromorphicAt.mul (hDdel z hz)
    have hu := residue_of_analytic_mul (hJ _ critical_mem) rDdel
    have he := residue_of_analytic_mul ((hk _).mul (hJ _ critical_mem)) rD
    have hcubes := deleted_residue_cube hcont ν π h hh
    rw [show π.val ^ 2 * (π.val * h) = π.val ^ 3 * h by ring, hcubes] at hRel
    have hEq : Etest =ᶠ[𝓝[≠] (3 : ℂ)] fun s => (r : ℂ) ^ (s / 2) * Vc s +
        (r : ℂ) ^ (-s / 2) * Utest s := by
      filter_upwards [eventually_in_convergence, eVc] with s hs hVs
      change (2 : ℝ) < s.re at hs
      have hY : 0 < ‖embedding π.val‖ := prime_norm_pos π
      have hL := tested_linear_identity ν π (π.val * h) s hs 1 2 (by norm_num) φ
        hφ.1.continuous (fun y => coefficient (E ν) h (‖embedding π.val‖ * y) s)
        (fun y hy => coefficient_dilation_at_multiple ν π h s hs y (zero_lt_one.trans_le hy.1))
      have hEeq : (∫ y in Icc (1 : ℝ) 2,
          coefficient (E ν) h (‖embedding π.val‖ * y) s * φ y) = Etest s := by
        unfold Etest J heightIntegral
        rw [← integral_const_mul, ← integral_mul_const, eD hs]
        apply setIntegral_congr_fun measurableSet_Icc
        intro y hy
        dsimp only []
        rw [(hbase ν h hh s hs).2 _ (mul_pos hY (zero_lt_one.trans_le hy.1)),
          transform_dilate]
        unfold k
        ring
      have hUeq : testedCoefficient 1 2 φ (U ν π) (π.val * h) s = Utest s := by
        rw [tested_U_identity ν π _ hp s hs 1 2 (by norm_num) φ]
        unfold Utest
        rw [eDdel hs, show π.val ^ 2 * (π.val * h) = π.val ^ 3 * h by ring,
          deleted_series_cube]
      rw [hEeq, hUeq, ← hVs] at hL
      exact hL
    have hhTest := tested_meromorphic_dilation π hE hU hVc hEq he hu rVc hRel
    have hkcrit := (prime_power_critical_values π).2.2
    change k criticalParameter = _ at hkcrit
    simp only [Pi.mul_apply] at hhTest
    rw [hkcrit] at hhTest
    have hJne : J criticalParameter ≠ 0 := fun he =>
      (ne_of_gt hpos) (by simpa [J] using congrArg Complex.re he)
    apply mul_left_cancel₀ hJne
    convert hhTest using 1 <;> ring
  · intro ν π h hh hnd
    have hph : π.val ^ 2 * h ≠ 0 := mul_ne_zero (pow_ne_zero _ π.property.2.ne_zero) hh
    obtain ⟨Ddel, hDdel, eDdel, _, rDdel⟩ :=
      ((residue_spec_conditional hcont).2 ν π _ hph _).mpr rfl
    obtain ⟨hI, φ, hφ, _, _, hpos, _⟩ :=
      hheight h hh 1 2 (by norm_num) (by norm_num)
    obtain ⟨Vc, v, hVc, eVc, rVc, hRel⟩ := hVTest ν π h hh 1 2
      (by norm_num) (by norm_num) φ hφ
    let J := heightIntegral 1 2 φ h
    let Utest (s : ℂ) := J s * Ddel s
    have hJ := hI φ hφ
    have hU : MeromorphicOn Utest continuationDomain := fun z hz =>
      (hJ z hz).meromorphicAt.mul (hDdel z hz)
    have hu := residue_of_analytic_mul (hJ _ critical_mem) rDdel
    have hEq : (fun _ : ℂ => (0 : ℂ)) =ᶠ[𝓝[≠] (3 : ℂ)] fun s =>
        (primeNorm π : ℂ) ^ (s / 2) * Vc s + (primeNorm π : ℂ) ^ (-s / 2) * Utest s := by
      filter_upwards [eventually_in_convergence, eVc] with s hs hVs
      change (2 : ℝ) < s.re at hs
      have hL := tested_linear_identity ν π h s hs 1 2 (by norm_num) φ hφ.1.continuous
        (fun _ => 0) (fun y hy => coefficient_dilation_at_coprime ν π h hnd s hs y
          (zero_lt_one.trans_le hy.1))
      have hUeq : testedCoefficient 1 2 φ (U ν π) h s = Utest s := by
        rw [tested_U_identity ν π h hh s hs 1 2 (by norm_num) φ]
        unfold Utest
        rw [eDdel hs]
      simpa only [zero_mul, integral_zero, hUeq, ← hVs] using hL
    have he : WeakSpec.HasResidue (fun _ : ℂ => (0 : ℂ)) 0 := by
      simp [WeakSpec.HasResidue]
    have hM : MeromorphicOn (fun _ : ℂ => (0 : ℂ)) continuationDomain :=
      fun s _ => analyticAt_const.meromorphicAt
    have hhTest := tested_meromorphic_dilation π hM hU hVc hEq he hu rVc hRel
    have hJne : J criticalParameter ≠ 0 := fun he =>
      (ne_of_gt hpos) (by simpa [J] using congrArg Complex.re he)
    apply mul_left_cancel₀ hJne
    simpa only [mul_zero, mul_left_comm (J criticalParameter)] using hhTest.symm

private def prismCoordinates : (ℝ × ℂ) ≃ᵐ Hyperbolic.Coordinates :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) Complex.measurableEquivPi).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm

private theorem prismCoordinates_apply (p : ℝ × ℂ) :
    prismCoordinates p = coordinatesAt p.2 p.1 := by
  ext i
  fin_cases i <;> rfl

private theorem prismCoordinates_volume : MeasurePreserving prismCoordinates := by
  unfold prismCoordinates
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm.comp
    ((MeasurePreserving.id volume).prod Complex.volume_preserving_equiv_pi)

open ZHeightTestSpec (prism prismVolume)

private theorem integral_prism_eq_iterated (a b : ℝ) (F : Hyperbolic.Coordinates → ℂ)
    (hF : Integrable F (prismVolume infinityCell a b)) :
    (∫ p, F p ∂prismVolume infinityCell a b) =
      ∫ y in Icc a b, ∫ z in infinityCell.region, F (coordinatesAt z y) := by
  let e := prismCoordinates
  let Q := Icc a b ×ˢ infinityCell.region
  let S := prism infinityCell a b
  have hPre : e ⁻¹' S = Q := by
    ext p
    change (horizontal (e p) ∈ infinityCell.region ∧ (e p) 2 ∈ Icc a b) ↔
      p.1 ∈ Icc a b ∧ p.2 ∈ infinityCell.region
    rw [prismCoordinates_apply]
    have he : horizontal (coordinatesAt p.2 p.1) = p.2 := by
      apply Complex.ext <;> simp [horizontal, coordinatesAt]
    rw [he]
    exact and_comm
  have hm : MeasurePreserving e (volume.restrict Q) (prismVolume infinityCell a b) := by
    rw [← hPre]
    have hmS : MeasurableSet S := by
      rw [← e.image_preimage S, hPre]
      exact e.measurableSet_image.mpr (measurableSet_Icc.prod infinityCell_compact.measurableSet)
    exact prismCoordinates_volume.restrict_preimage hmS
  change _ = (∫ y, ∫ z, F (coordinatesAt z y) ∂volume.restrict infinityCell.region ∂volume.restrict (Icc a b))
  rw [← hm.integral_comp e.measurableEmbedding]
  rw [show (volume : Measure (ℝ × ℂ)).restrict Q =
      (volume.restrict (Icc a b)).prod (volume.restrict infinityCell.region) by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]]
  have hi := hm.integrable_comp_of_integrable hF
  rw [show (volume : Measure (ℝ × ℂ)).restrict Q =
      (volume.restrict (Icc a b)).prod (volume.restrict infinityCell.region) by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]] at hi
  change Integrable (fun p => F (e p)) _ at hi
  rw [integral_prod _ hi]
  simp_rw [show ∀ (p : ℝ × ℂ), e p = coordinatesAt p.2 p.1 from prismCoordinates_apply]

private theorem compact_infinity_prism (a b : ℝ) : IsCompact (prism infinityCell a b) := by
  let p (yz : ℝ × ℂ) := coordinatesAt yz.2 yz.1
  have hp : Continuous p := by unfold p coordinatesAt; fun_prop
  have hS : prism infinityCell a b = p '' (Icc a b ×ˢ infinityCell.region) := by
    ext x
    constructor
    · intro hx
      change horizontal x ∈ infinityCell.region ∧ x 2 ∈ Icc a b at hx
      refine ⟨(x 2, horizontal x), ⟨hx.2, hx.1⟩, ?_⟩
      funext i
      fin_cases i <;> rfl
    · rintro ⟨⟨y, z⟩, hz, rfl⟩
      exact ⟨by simpa [p, coordinatesAt, horizontal] using hz.2, hz.1⟩
  rw [hS]
  exact (isCompact_Icc.prod infinityCell_compact).image hp

private theorem prism_multiplication (a b : ℝ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    (h : Integer) :
    ∃ L : ZHeightTestSpec.L2 (prismVolume infinityCell a b) →L[ℂ] ℂ,
      ∀ f, L f = (∫ p, f p * star (characterAt h (horizontal p)) * φ (p 2)
        ∂prismVolume infinityCell a b) := by
  let μ := prismVolume infinityCell a b
  let F (p : Hyperbolic.Coordinates) := characterAt h (horizontal p) * star (φ (p 2))
  have hc : Continuous F := by
    have hhor : Continuous horizontal := by
      change Continuous (fun p : Hyperbolic.Coordinates =>
        Complex.equivRealProdCLM.symm (p 0, p 1))
      exact Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_apply 0).prodMk (continuous_apply 1))
    exact ((continuous_characterAt h).comp hhor).mul (hφ.comp (continuous_apply 2)).star
  have hK := compact_infinity_prism a b
  let : IsFiniteMeasure μ := ⟨by
    change (volume.restrict (prism infinityCell a b)) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have hLp : MemLp F 2 μ := MemLp.of_bound hc.aestronglyMeasurable C (by
    filter_upwards [ae_restrict_mem hK.measurableSet (μ := volume)] with p hp
    exact hC p hp)
  let w := hLp.toLp F
  refine ⟨innerSL ℂ w, ?_⟩
  intro f
  rw [innerSL_apply_apply, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hLp.coeFn_toLp] with p hp
  rw [RCLike.inner_apply, hp]
  simp [F, mul_comm, mul_assoc]

private theorem testedCoefficient_eq_prism {w : Weight} (s : ℂ) (hw : NormalSpatial w s)
    (h : Integer) (a b : ℝ) (ha : 0 < a) (φ : ℝ → ℂ) (hφ : Continuous φ) :
    testedCoefficient a b φ (series w) h s =
      ((2 / Real.sqrt 3 : ℝ) : ℂ) *
        (∫ p, series w p s * star (characterAt h (horizontal p)) * φ (p 2)
          ∂prismVolume infinityCell a b) := by
  let F (p : Hyperbolic.Coordinates) :=
    series w p s * star (characterAt h (horizontal p)) * φ (p 2)
  have hsub : prism infinityCell a b ⊆ upper :=
    fun p hp => ha.trans_le hp.2.1
  have hhor : Continuous horizontal := by
    change Continuous (fun p : Hyperbolic.Coordinates =>
      Complex.equivRealProdCLM.symm (p 0, p 1))
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_apply 0).prodMk (continuous_apply 1))
  have hc : ContinuousOn F (prism infinityCell a b) :=
    ((hw.2.2.1.continuousOn.mono hsub).mul
      ((continuous_characterAt h).star.comp hhor).continuousOn).mul
      (hφ.comp (continuous_apply 2)).continuousOn
  have hF : Integrable F (prismVolume infinityCell a b) :=
    hc.integrableOn_compact (compact_infinity_prism a b)
  change _ = _ * (∫ p, F p ∂prismVolume infinityCell a b)
  rw [integral_prism_eq_iterated a b F hF, ← integral_const_mul]
  unfold testedCoefficient coefficient haar
  simp only [Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / Real.sqrt 3)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  dsimp only []
  simp only [F, show ∀ z : ℂ, horizontal (coordinatesAt z y) = z by
      intro z; apply Complex.ext <;> simp [horizontal, coordinatesAt],
    show ∀ z : ℂ, coordinatesAt z y 2 = y by intro z; rfl, integral_mul_const,
    Complex.real_smul]
  ring

/-- A scalar residue comparison on compact height tests, obtained by applying
the same bounded functional to the two local meromorphic families. -/
private def ScalarResidueComparison : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime) (h : Integer),
    ∀ (a b : ℝ), 0 < a → a < b →
    ∀ (φ : ℝ → ℂ), ZHeightTestSpec.HeightTest a b φ →
    ∃ (Uc Vc : ℂ → ℂ) (u v : ℂ),
      MeromorphicOn Uc continuationDomain ∧ MeromorphicOn Vc continuationDomain ∧
      Uc =ᶠ[𝓝[≠] (3 : ℂ)] testedCoefficient a b φ (U ν π) h ∧
      Vc =ᶠ[𝓝[≠] (3 : ℂ)] testedCoefficient a b φ (V ν π) h ∧
      WeakSpec.HasResidue Uc u ∧ WeakSpec.HasResidue Vc v ∧
      u = ((primeNorm π ^ (1 / 3 : ℝ) : ℝ) : ℂ) * v

private theorem VResidueTest_of_scalar_comparison (hcont : continuationStatement)
    (hheight : heightIntegralStatement) (hcomp : ScalarResidueComparison) :
    VResidueTest := by
  intro ν π h hh a b ha hab φ hφ
  obtain ⟨Uc, Vc, u, v, hU, hV, eU, eV, rU, rV, hRel⟩ :=
    hcomp ν π h a b ha hab φ hφ
  have hph : π.val ^ 2 * h ≠ 0 := mul_ne_zero (pow_ne_zero _ π.property.2.ne_zero) hh
  obtain ⟨Ddel, hDdel, eDdel, _, rDdel⟩ :=
    ((residue_spec_conditional hcont).2 ν π _ hph _).mpr rfl
  let J := heightIntegral a b φ h
  let F (s : ℂ) := J s * Ddel s
  have hJ := (hheight h hh a b ha hab).1 φ hφ
  have hF : MeromorphicOn F continuationDomain := fun s hs =>
    (hJ s hs).meromorphicAt.mul (hDdel s hs)
  have hEq : F =ᶠ[𝓝[≠] (3 : ℂ)] Uc := by
    filter_upwards [eventually_in_convergence, eU] with s hs hUs
    unfold F
    rw [eDdel hs, hUs]
    exact (tested_U_identity ν π h hh s hs a b ha φ).symm
  have hres := residue_of_matching_meromorphic_germs hF hU hEq
    (residue_of_analytic_mul (hJ _ critical_mem) rDdel) rU
  exact ⟨Vc, v, hV, eV, rV, hres.trans hRel⟩

private theorem comparison_of_scalar_residues
    (hbase : baseFourierStatement) (hcont : continuationStatement)
    (hheight : heightIntegralStatement) (hcomp : ScalarResidueComparison) :
    comparisonStatement :=
  comparison_of_VResidueTest hbase hcont hheight (VResidueTest_of_scalar_comparison hcont hheight hcomp)

open ZQuotientSpec (OrbitSpace project Geometry)
open ZEnergySpec (VolumeFrame ScalarL2 EnergySpace scalarMap SmoothTest)
open ZHeightTestSpec (L2 projection)
open KubSpec (Group level)

local instance orbitMeasurableSpace (H : Subgroup Group) : MeasurableSpace (OrbitSpace H) :=
  borel (OrbitSpace H)

private theorem scalar_residues_on_prism {H : Subgroup Group} {d : VolumeFrame H}
    (ν : Character) (π : PrimaryPrime) (h : Integer) (a b : ℝ) (ha : 0 < a)
    (φ : ℝ → ℂ) (hφ : Continuous φ)
    (χ : OrbitSpace H → ℂ) (hχ : EqOn χ 1 (projection H '' prism infinityCell a b))
    (P : ScalarL2 d →L[ℂ] L2 (prismVolume infinityCell a b))
    (hP : ∀ f, P f =ᵐ[prismVolume infinityCell a b] fun p => f (projection H p))
    (hAE : ∀ {R : OrbitSpace H → Prop}, (∀ᵐ x ∂d.measure, R x) →
      ∀ᵐ p ∂prismVolume infinityCell a b, R (projection H p))
    (Uχ Vχ : ℂ → EnergySpace d) (rU rV : EnergySpace d)
    (hU : WeakSpec.IsLocalContinuation ν π ![0, 1, 0] χ Uχ)
    (hV : WeakSpec.IsLocalContinuation ν π ![0, 0, 1] χ Vχ)
    (hu : WeakSpec.HasResidue Uχ rU) (hv : WeakSpec.HasResidue Vχ rV)
    (hrel : rU = ((primeNorm π ^ (1 / 3 : ℝ) : ℝ) : ℂ) • rV) :
    ∃ (Uc Vc : ℂ → ℂ) (u v : ℂ),
      MeromorphicOn Uc continuationDomain ∧ MeromorphicOn Vc continuationDomain ∧
      Uc =ᶠ[𝓝[≠] (3 : ℂ)] testedCoefficient a b φ (U ν π) h ∧
      Vc =ᶠ[𝓝[≠] (3 : ℂ)] testedCoefficient a b φ (V ν π) h ∧
      WeakSpec.HasResidue Uc u ∧ WeakSpec.HasResidue Vc v ∧
      u = ((primeNorm π ^ (1 / 3 : ℝ) : ℝ) : ℂ) * v := by
  obtain ⟨L, hL⟩ := prism_multiplication a b φ hφ h
  let C := ((2 / Real.sqrt 3 : ℝ) : ℂ)
  let T : EnergySpace d →L[ℂ] ℂ := C • (L.comp (P.comp (scalarMap d)))
  have hRep {weights : Fin 3 → ℂ} (w : Weight)
      (hweights : combination ν π weights = series w)
      (hNormal : ∀ s : ℂ, 2 < s.re → NormalSpatial w s)
      {F : ℂ → EnergySpace d} (hF : WeakSpec.IsLocalContinuation ν π weights χ F) :
      T ∘ F =ᶠ[𝓝[≠] (3 : ℂ)] testedCoefficient a b φ (series w) h := by
    filter_upwards [eventually_in_convergence, hF.2 3 three_mem_convergence] with s hs hRep
    obtain ⟨f, hf, hrep⟩ := hRep
    have haeχ := hAE hrep
    have hmatch : (fun p => P (scalarMap d (F s)) p) =ᵐ[prismVolume infinityCell a b]
        (fun p => series w p s) := by
      filter_upwards [haeχ, hP (scalarMap d (F s)),
        ae_restrict_mem (compact_infinity_prism a b).measurableSet
          (μ := volume)] with p hp₁ hp₂ hp₃
      have hpos : p ∈ upper := ha.trans_le hp₃.2.1
      have hproj : projection H p = project H ⟨p, hpos⟩ := by simp [projection, hpos]
      rw [hp₂, hp₁]
      change χ (projection H p) * f (projection H p) = _
      rw [hχ ⟨p, hp₃, rfl⟩, Pi.one_apply, one_mul, hproj, hf, hweights]
    change C * L (P (scalarMap d (F s))) = _
    rw [hL, testedCoefficient_eq_prism s (hNormal s hs) h a b ha φ hφ]
    congr 1
    apply integral_congr_ae
    filter_upwards [hmatch] with p hp
    rw [hp]
  have hMerom {F : ℂ → EnergySpace d} (hf : MeromorphicOn F continuationDomain) :
      MeromorphicOn (T ∘ F) continuationDomain := by
    intro z hz
    obtain ⟨n, hn⟩ := hf z hz
    refine ⟨n, ?_⟩
    convert (T.analyticAt _).comp hn using 1
    funext s
    exact (T.map_smul _ _).symm
  have hMap {F : ℂ → EnergySpace d} {r : EnergySpace d}
      (hf : WeakSpec.HasResidue F r) : WeakSpec.HasResidue (T ∘ F) (T r) := by
    unfold WeakSpec.HasResidue at hf ⊢
    convert (T.continuous.tendsto r).comp hf using 1
    funext s
    exact (T.map_smul _ _).symm
  refine ⟨T ∘ Uχ, T ∘ Vχ, T rU, T rV, hMerom hU.1, hMerom hV.1,
    hRep (uWeight ν π) ?_ (fun s hs => ((ZSeries.normal_convergence.1 ν s hs).2 π).1) hU,
    hRep (vWeight ν π) ?_ (fun s hs => ((ZSeries.normal_convergence.1 ν s hs).2 π).2) hV,
    hMap hu, hMap hv, ?_⟩
  · funext p s
    simp [combination, ZContinuationInitialEnergySpec.combination, U]
  · funext p s
    simp [combination, ZContinuationInitialEnergySpec.combination, V]
  · rw [hrel, map_smul, smul_eq_mul]

open ZEnergySpec (Chart)
open ZHeightTestSpec (IsQuotientVolume translatedProjection)
open private project_open from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuotient
open private projection_measurable pullback_measure_le integralAction_one integralAction_measurable
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZHeightTest

private theorem quotientVolume_of_frame {H : Subgroup Group} (d : VolumeFrame H) :
    IsQuotientVolume H d.measure := by
  intro W hW huW hi
  let Wu : Set ZQuotientSpec.Upper := Subtype.val ⁻¹' W
  have hWu : IsOpen Wu := hW.preimage continuous_subtype_val
  let I : W ≃ₜ Wu :=
    { toFun := fun p => ⟨⟨p.val, huW p.property⟩, p.property⟩
      invFun := fun p => ⟨p.val.val, p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _ |>.subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let f (p : W) := project H ⟨p.val, huW p.property⟩
  have hef : f = (project H) ∘ (Subtype.val : Wu → ZQuotientSpec.Upper) ∘ I := rfl
  have hfOpen : IsOpenMap f := by
    rw [hef]
    exact (project_open H).isOpenMap.comp (hWu.isOpenMap_subtype_val.comp I.isOpenMap)
  have hfCont : Continuous f := by
    rw [hef]
    exact (project_open H).continuous.comp (continuous_subtype_val.comp I.continuous)
  have hfEq (p : W) : f p = projection H p.val := by
    simp [f, projection, huW p.property]
  have hfInj : Function.Injective f := fun p q hpq =>
    Subtype.ext (hi p.property q.property (by rw [← hfEq p, ← hfEq q, hpq]))
  let c : Chart H := ⟨W, hW, huW, Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hfCont hfInj hfOpen⟩
  have hchart := d.local_volume c
  change Measure.map f (Measure.comap (Subtype.val : W → Hyperbolic.Coordinates)
    Hyperbolic.hyperbolicVolume) = _ at hchart
  rw [← map_comap_subtype_coe hW.measurableSet, Measure.map_map
    (projection_measurable H) continuous_subtype_val.measurable]
  convert hchart using 2
  · funext p
    exact (hfEq p).symm
  · change projection H '' W = Set.range f
    rw [Set.image_eq_range]
    congr 1
    funext p
    exact (hfEq p).symm

private theorem projection_preserves_ae_on_prism {H : Subgroup Group}
    {m : Integer} (hg : Geometry H m) (d : VolumeFrame H) (a b : ℝ) (ha : 0 < a)
    {R : OrbitSpace H → Prop} (hR : ∀ᵐ x ∂d.measure, R x) :
    ∀ᵐ p ∂prismVolume infinityCell a b, R (projection H p) := by
  obtain ⟨c, _, hc⟩ := pullback_measure_le hg.2.2.1 (quotientVolume_of_frame d)
    (1 : Group) infinityCell ha isOpen_univ (Set.subset_univ
      (translatedProjection H 1 '' prism infinityCell a b))
  rw [Measure.restrict_univ] at hc
  have hmap : ∀ᵐ x ∂Measure.map (translatedProjection H 1) (prismVolume infinityCell a b), R x :=
    (Measure.ae_smul_measure hR c).filter_mono (ae_mono hc)
  have hj : AEMeasurable (translatedProjection H 1) (prismVolume infinityCell a b) := by
    exact ((projection_measurable H).comp (integralAction_measurable (1 : Group))).aemeasurable
  have hp := Measure.tendsto_ae_map hj hmap
  filter_upwards [hp, ae_restrict_mem (compact_infinity_prism a b).measurableSet
    (μ := volume)] with p hp₁ hp₂
  have hpos : p ∈ upper := ha.trans_le hp₂.2.1
  simpa [translatedProjection, integralAction_one hpos] using hp₁

private theorem scalar_comparison_of_weak (hcont : continuationStatement)
    (hweak : WeakSpec.residueComparisonStatement) : ScalarResidueComparison := by
  intro ν π h a b ha hab φ hφ
  obtain ⟨_, H, _, _, _, _, _, _, hi, hg⟩ := ZQuotient.common_quotient ν π
  obtain ⟨d⟩ := ZEnergy.volume_frame H (level * π.val) hg
  obtain ⟨_, _, _, _, _, _, hloc⟩ :=
    hcont ν π 1 (by decide)
  obtain ⟨χ, _, P, _, hχ, hcut, _, hP, _, _⟩ := (hloc H hg hi d).2 a b ha hab
  obtain ⟨Uχ, Vχ, rU, rV, hU, hu, hV, hv, hrel⟩ := hweak ν π H hg hi d χ hχ
  exact scalar_residues_on_prism ν π h a b ha φ hφ.1.continuous χ hcut P hP
    (fun hR => projection_preserves_ae_on_prism hg d a b ha hR)
    Uχ Vχ rU rV hU hV hu hv hrel

theorem residue_comparison_conditional
    (hbase : baseFourierStatement) (hcont : continuationStatement)
    (hheight : heightIntegralStatement) : comparisonStatement :=
  comparison_of_scalar_residues hbase hcont hheight
    (scalar_comparison_of_weak hcont Weak.residue_comparison)

theorem coefficient_recursion_conditional
    (hbase : baseFourierStatement) (hcont : continuationStatement)
    (hheight : heightIntegralStatement) : recursionStatement :=
  recursion_of_comparison hbase hcont (residue_comparison_conditional hbase hcont hheight)

theorem coefficient_support_conditional
    (hbase : baseFourierStatement) (hcont : continuationStatement)
    (hheight : heightIntegralStatement) : supportStatement :=
  support_of_comparison hbase hcont (residue_comparison_conditional hbase hcont hheight)

def A : residueType := ZRecursionSpec.A

def ADeleted : deletedResidueType := ZRecursionSpec.ADeleted

def d : residueType := ZRecursionSpec.d

theorem residue_spec : residueStatement :=
  residue_spec_conditional ZFourier.continuation

theorem residue_comparison : comparisonStatement :=
  residue_comparison_conditional ZFourier.base_fourier ZFourier.continuation
    ZFourier.height_integral

theorem coefficient_recursion : recursionStatement :=
  coefficient_recursion_conditional ZFourier.base_fourier ZFourier.continuation
    ZFourier.height_integral

theorem coefficient_support : supportStatement :=
  coefficient_support_conditional ZFourier.base_fourier ZFourier.continuation
    ZFourier.height_integral

end
end LocalUniformity.Eisenstein.ZRecursion
