import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticLowerEnergy
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticEnergy
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticPrimeIdeals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.SexticLowerEnergy

open LocalUniformity.Eisenstein LocalUniformity.Eisenstein.CompletedSpec
open Filter hiding principal
open Classical
open scoped BigOperators

noncomputable section

open private idealFinset mem_idealFinset idealFinset_linear_bound idealMul idealNorm_mul
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

private abbrev Exclusions {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) :=
  SexticInverseSeriesSpec.excludedIdeals ψ

private theorem exclusions_valid {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) :
    ValidExclusions ∅ (Exclusions ψ) := by
  apply SexticIdeals.coefficient_exclusions_valid ψ.conductor
  · exact Nat.pos_of_ne_zero ψ.conductor_ne_zero
  · simp
  · simp

private theorem six_not_mem {S : Set (Ideal Integer)} (hS : ValidExclusions ∅ S)
    (I P : NonzeroIdeal) (hI : IsGood S I.val) (hp : P.val.IsPrime) (hle : I.val ≤ P.val) :
    (6 : Integer) ∉ P.val := by
  intro h
  have hm : (2 : Integer) * 3 ∈ P.val := by
    simpa only [show (2 : Integer) * 3 = 6 by decide] using h
  have h23 := hp.mem_or_mem hm
  exact hI P.val (hS.2.2.2 P.val P.property hp (h23.imp id Or.inl)) hle

private theorem local_at_sixth (P : NonzeroIdeal) (hp : P.val.IsPrime)
    (h6 : (6 : Integer) ∉ P.val) (x : Integer) :
    localSymbolPower 6 P 1 (x ^ 6) = if x ∈ P.val then 0 else 1 := by
  classical
  by_cases hx : x ∈ P.val
  · have hx6 : x ^ 6 ∈ P.val := P.val.pow_mem_of_mem hx 6 (by decide)
    simp [localSymbolPower, hx, hx6]
  · have hx6 : x ^ 6 ∉ P.val := fun h => hx (hp.mem_of_pow_mem _ h)
    obtain ⟨u, ⟨hu, hq, _⟩, _⟩ := SexticIdeals.sextic_prime_lift P hp h6 x hx
    let mk := Ideal.Quotient.mk P.val
    have hq1 : mk (1 : Integer) = mk (x ^ 6) ^ ((idealNorm P - 1) / 6) := by
      rw [map_pow, ← pow_mul, Nat.mul_comm 6, pow_mul]
      rw [← hq, ← map_pow, hu]
    have hr := (Symbols.residue_root 6 P (Or.inr (Or.inr rfl)) hp h6).2
      (mk (x ^ 6)) (fun h => hx6 (Ideal.Quotient.eq_zero_iff_mem.mp h)) 1
    have he := hr.mp ⟨one_pow _, hq1⟩
    rw [ite_eq_right hx, localSymbolPower, ite_eq_right hx6, zpow_one, residueSymbol, ← he, map_one]

private theorem symbol_at_sixth {S : Set (Ideal Integer)} (hS : ValidExclusions ∅ S)
    (I : NonzeroIdeal) (hI : IsGood S I.val) (x : Integer) :
    sexticSymbol I (x ^ 6) = if ∃ P : NonzeroIdeal,
      P.val.IsPrime ∧ I.val ≤ P.val ∧ x ∈ P.val then 0 else 1 := by
  classical
  have hfin : (Function.mulSupport fun P : NonzeroIdeal =>
      localSymbolPower 6 P 1 (x ^ 6) ^ idealValuation P.val I).Finite :=
    ((Eis.prime_ideal_factorization I).1.preimage (f := Subtype.val)
      Subtype.val_injective.injOn).subset (fun P h => by
        contrapose! h
        simp_all [Function.mem_support, Function.mem_mulSupport])
  unfold sexticSymbol residueSymbolPower
  split_ifs with h
  · obtain ⟨P, hp, hle, hx⟩ := h
    have hv : 1 ≤ idealValuation P.val I :=
      (Eis.valuation_le_iff P.val I hp P.property 1).2 (by simpa using hle)
    exact finprod_eq_zero _ P
      (by rw [local_at_sixth P hp (six_not_mem hS I P hI hp hle), ite_eq_left hx,
        zero_pow (by omega)]) hfin
  · apply finprod_eq_one_of_forall_eq_one
    intro P
    by_cases hv : idealValuation P.val I = 0
    · simp [hv]
    have hp : P.val.IsPrime := by
      by_contra hp
      exact hv (by simp [idealValuation, hp])
    have hle : I.val ≤ P.val := by
      simpa using (Eis.valuation_le_iff P.val I hp P.property 1).1 (by omega)
    have hx : x ∉ P.val := fun hx => h ⟨P, hp, hle, hx⟩
    simp [local_at_sixth P hp (six_not_mem hS I P hI hp hle), hx]

private theorem symbol_one {S : Set (Ideal Integer)} (hS : ValidExclusions ∅ S)
    (I : NonzeroIdeal) (hI : IsGood S I.val) : sexticSymbol I 1 = 1 := by
  have h : ¬ ∃ P : NonzeroIdeal, P.val.IsPrime ∧ I.val ≤ P.val ∧ (1 : Integer) ∈ P.val := by
    rintro ⟨P, hp, _, hm⟩
    exact hp.ne_top ((Ideal.eq_top_iff_one P.val).mpr hm)
  simpa only [one_pow, ite_eq_right h] using symbol_at_sixth hS I hI 1

private theorem symbol_norm_le_one {S : Set (Ideal Integer)} (hS : ValidExclusions ∅ S)
    (I : NonzeroIdeal) (hI : IsGood S I.val) (z : Integer) : ‖sexticSymbol I z‖ ≤ 1 := by
  classical
  let s := ((Eis.prime_ideal_factorization I).1.preimage (f := Subtype.val)
    (Subtype.val_injective (p := fun J : Ideal Integer => J ≠ ⊥)).injOn).toFinset
  unfold sexticSymbol residueSymbolPower
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := s)]
  · rw [norm_prod]
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro P hP
    have hv : idealValuation P.val I ≠ 0 := by simpa [s, Function.mem_support] using hP
    have hp : P.val.IsPrime := by
      by_contra hp
      exact hv (by simp [idealValuation, hp])
    have hle : I.val ≤ P.val := by
      simpa using (Eis.valuation_le_iff P.val I hp P.property 1).1 (by omega)
    rw [norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    by_cases hz : z ∈ P.val
    · simp [localSymbolPower, hz]
    · obtain ⟨u, ⟨hu, _, hs⟩, _⟩ :=
        SexticIdeals.sextic_prime_lift P hp (six_not_mem hS I P hI hp hle) z hz
      rw [hs]
      have h : (embedding u) ^ 6 = 1 := by rw [← map_pow, hu, map_one]
      exact (Complex.norm_eq_one_of_pow_eq_one h (by decide)).le
  · intro P hP
    by_contra hm
    have hv : idealValuation P.val I = 0 := by simpa [s, Function.mem_support] using hm
    exact hP (by simp [hv])

private theorem generator_principal (P : NonzeroIdeal) :
    principal (normalizedGenerator P) = P.val :=
  (SexticIdeals.normalized_generator_spec P).1.1

private theorem generator_mem_prime_iff {P Q : NonzeroIdeal}
    (hp : P.val.IsPrime) (hq : Q.val.IsPrime) :
    normalizedGenerator P ∈ Q.val ↔ P = Q := by
  constructor
  · intro hm
    have hle : P.val ≤ Q.val := by
      rw [← generator_principal P, principal, Ideal.span_singleton_le_iff_mem]
      exact hm
    exact Subtype.ext ((hp.isMaximal P.property).eq_of_le hq.ne_top hle)
  · rintro rfl
    rw [← generator_principal P]
    exact Ideal.subset_span (by simp)

private theorem symbol_at_prime_sixth {S : Set (Ideal Integer)} (hS : ValidExclusions ∅ S)
    (I : NonzeroIdeal) (hI : IsGood S I.val) (P : NonzeroIdeal) (hp : P.val.IsPrime) :
    sexticSymbol I (normalizedGenerator P ^ 6) = if I.val ≤ P.val then 0 else 1 := by
  rw [symbol_at_sixth hS I hI]
  have he : (∃ Q : NonzeroIdeal,
      Q.val.IsPrime ∧ I.val ≤ Q.val ∧ normalizedGenerator P ∈ Q.val) ↔ I.val ≤ P.val := by
    constructor
    · rintro ⟨Q, hQ, hle, hm⟩
      rwa [← (generator_mem_prime_iff hp hQ).mp hm] at hle
    · exact fun hle => ⟨P, hp, hle, (generator_mem_prime_iff hp hp).mpr rfl⟩
  simp only [he]

private theorem sixth_injective {P Q : NonzeroIdeal} (hp : P.val.IsPrime)
    (hq : Q.val.IsPrime) (h : normalizedGenerator P ^ 6 = normalizedGenerator Q ^ 6) :
    P = Q := by
  symm
  apply (generator_mem_prime_iff hq hp).mp
  apply hp.mem_of_pow_mem 6
  rw [← h]
  exact P.val.pow_mem_of_mem ((generator_mem_prime_iff hp hp).mpr rfl) 6 (by decide)

private abbrev Columns {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) :=
  SquarefreeGoodIdeal (Exclusions ψ)

private def columnSet {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (D : PositiveScale) :
    Finset (Columns ψ) :=
  ((ZCount.ideals_up_to_finite (2 * D.val)).preimage
    (f := fun n : Columns ψ => n.val.val)
    (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))).toFinset

private theorem mem_columnSet {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q}
    {D : PositiveScale} {n : Columns ψ} :
    n ∈ columnSet ψ D ↔ (idealNorm n.val.val : ℝ) ≤ 2 * D.val := by
  simp [columnSet, idealsUpTo]

private def coefficient {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ)
    (W : SexticEnergy.Weight) (D : PositiveScale) (n : Columns ψ) : ℂ :=
  let qn := idealNorm n.val.val
  (idealMobius n.val.val : ℂ) * characterSequence ψ qn *
    LocalUniformity.archimedeanTwist v qn * W.val ((qn : ℝ) / D.val)

private theorem norm_coefficient_le {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q} {v : ℝ}
    {B : ℕ → ℝ} {W : SexticEnergy.Weight} {D : PositiveScale}
    (hW : SexticEnergy.WeightBounds B W) (n : Columns ψ) :
    ‖coefficient ψ v W D n‖ ≤ B 0 := by
  have hW0 (x : ℝ) : ‖W.val x‖ ≤ B 0 := by
    simpa using (hW 0 x (Set.mem_univ x)).2 0 (le_refl 0)
  have hm : ‖(idealMobius n.val.val : ℂ)‖ = 1 := by
    have hs : ∀ P, idealValuation P n.val.val ≤ 1 := n.property
    simp [idealMobius, hs, norm_pow]
  have hχ : ‖characterSequence ψ (idealNorm n.val.val)‖ ≤ 1 := ψ.norm_le_one _
  have ht : ‖LocalUniformity.archimedeanTwist v (idealNorm n.val.val)‖ = 1 := by
    simp only [LocalUniformity.archimedeanTwist, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, Real.exp_zero]
  simp only [coefficient, norm_mul, hm, ht, one_mul, mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) hχ).trans (hW0 _)

private theorem idealSum_eq_sum {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (W : SexticEnergy.Weight) (D : PositiveScale) (z : Integer) :
    SexticEnergy.idealSum ψ v W D z =
      ∑ n ∈ columnSet ψ D, coefficient ψ v W D n * star (sexticSymbol n.val.val z) := by
  change (∑' n : Columns ψ, _) = _
  rw [tsum_eq_sum (s := columnSet ψ D)]
  · exact Finset.sum_congr rfl fun n _ => by unfold coefficient; ring
  · intro n hn
    have hW : W.val ((idealNorm n.val.val : ℝ) / D.val) = 0 := by
      by_contra h
      exact hn (mem_columnSet.mpr ((div_le_iff₀ D.property).mp (W.property.2 h).2))
    simp [hW]

private theorem summable_energy {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) {B : ℕ → ℝ} {W : SexticEnergy.Weight} (hW : SexticEnergy.WeightBounds B W)
    {Φ : ℝ → ℝ} {f : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hΦ : SexticIdeals.Spec.majorantValue Φ f CΦ)
    (D : PositiveScale) (hD : 1 ≤ D.val) :
    Summable (fun z : Integer =>
      Φ (normSquared (embedding z) / D.val) * ‖SexticEnergy.idealSum ψ v W D z‖ ^ 2) := by
  obtain ⟨C, _, h⟩ := SexticIdealSizes.radial_sum Φ f CΦ hΦ
  let A : ℝ := (columnSet ψ D).card * B 0
  have hA (z : Integer) : ‖SexticEnergy.idealSum ψ v W D z‖ ≤ A := by
    rw [idealSum_eq_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ columnSet ψ D, B 0 := by
        apply Finset.sum_le_sum
        intro n _
        rw [norm_mul, norm_star]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (symbol_norm_le_one (exclusions_valid ψ) _ n.val.property _)).trans
          (norm_coefficient_le hW n)
      _ = A := by simp [A]
  have hnonneg (z : Integer) : 0 ≤ Φ (normSquared (embedding z) / D.val) :=
    hΦ.2.2.1 _ (Set.mem_Ici.mpr (div_nonneg (sq_nonneg _) D.property.le))
  apply ((h D.val hD).1.mul_right (A ^ 2)).of_nonneg_of_le
    (fun z => mul_nonneg (hnonneg z) (sq_nonneg _))
  intro z
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hA z) 2) (hnonneg z)

private theorem multiples_card_le {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (D : PositiveScale) (P : NonzeroIdeal) (C : ℝ) (hC : 0 < C)
    (hcount : ∀ Y : ℝ, 1 ≤ Y → ((idealFinset Y).card : ℝ) ≤ C * Y) :
    (((columnSet ψ D).filter (fun n => n.val.val.val ≤ P.val)).card : ℝ) ≤
      C * (2 * D.val / (idealNorm P : ℝ)) := by
  let s := (columnSet ψ D).filter (fun n => n.val.val.val ≤ P.val)
  let Y : ℝ := 2 * D.val / (idealNorm P : ℝ)
  have hp : (0 : ℝ) < idealNorm P := by exact_mod_cast ZCount.ideal_norm_pos P
  have factors (n : s) : ∃ J : NonzeroIdeal, idealMul (P, J) = n.val.val.val := by
    have hle := (Finset.mem_filter.mp n.property).2
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
    have hj0 : J ≠ ⊥ := fun h => n.val.val.val.property (by simp [hJ, h])
    exact ⟨⟨J, hj0⟩, Subtype.ext hJ.symm⟩
  choose factor hfactor using factors
  have hmem (n : s) : factor n ∈ idealFinset Y := by
    apply mem_idealFinset.mpr
    have h := mem_columnSet.mp (Finset.mem_filter.mp n.property).1
    rw [← hfactor n, idealNorm_mul, Nat.cast_mul] at h
    exact (le_div_iff₀ hp).mpr (by simpa [mul_comm] using h)
  by_cases hs : s.Nonempty
  · obtain ⟨n, hn⟩ := hs
    have h1 : 1 ≤ Y := le_trans (by exact_mod_cast ZCount.ideal_norm_pos (factor ⟨n, hn⟩))
      (mem_idealFinset.mp (hmem ⟨n, hn⟩))
    refine le_trans ?_ (hcount Y h1)
    exact_mod_cast (show s.card ≤ (idealFinset Y).card from by
      have hcard := Fintype.card_le_of_injective
        (fun n : s => (⟨factor n, hmem n⟩ : idealFinset Y))
        (fun n m h => by
          have he : factor n = factor m := congrArg Subtype.val h
          apply Subtype.ext
          apply Subtype.ext
          apply Subtype.ext
          exact (hfactor n).symm.trans ((congrArg (fun J => idealMul (P, J)) he).trans (hfactor m)))
      simpa using hcard)
  · have he : s.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hs)
    change (s.card : ℝ) ≤ C * Y
    rw [he, Nat.cast_zero]
    exact mul_nonneg hC.le (div_nonneg (mul_nonneg (by norm_num) D.property.le) hp.le)

private theorem sixth_difference_le {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) {B : ℕ → ℝ} {W : SexticEnergy.Weight} (hW : SexticEnergy.WeightBounds B W)
    (D : PositiveScale) (P : NonzeroIdeal) (hp : P.val.IsPrime)
    (C : ℝ) (hC : 0 < C)
    (hcount : ∀ Y : ℝ, 1 ≤ Y → ((idealFinset Y).card : ℝ) ≤ C * Y) :
    ‖SexticEnergy.idealSum ψ v W D (normalizedGenerator P ^ 6) -
      SexticEnergy.idealSum ψ v W D 1‖ ≤ B 0 * (C * (2 * D.val / (idealNorm P : ℝ))) := by
  rw [idealSum_eq_sum, idealSum_eq_sum, ← Finset.sum_sub_distrib]
  have hsum :
      (∑ n ∈ columnSet ψ D,
        (coefficient ψ v W D n * star (sexticSymbol n.val.val (normalizedGenerator P ^ 6)) -
          coefficient ψ v W D n * star (sexticSymbol n.val.val 1))) =
        ∑ n ∈ (columnSet ψ D).filter (fun n => n.val.val.val ≤ P.val), -coefficient ψ v W D n := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    rw [symbol_at_prime_sixth (exclusions_valid ψ) _ n.val.property P hp,
      symbol_one (exclusions_valid ψ) _ n.val.property]
    split_ifs <;> simp
  rw [hsum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _n ∈ (columnSet ψ D).filter (fun n => n.val.val.val ≤ P.val), B 0 :=
      Finset.sum_le_sum fun n _ => by simpa using norm_coefficient_le hW n
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_comm (B 0)]
      apply mul_le_mul_of_nonneg_right (multiples_card_le ψ D P C hC hcount)
      simpa using (norm_nonneg _).trans ((hW 0 0 (Set.mem_univ 0)).2 0 (le_refl 0))

private theorem generator_sixth_norm (P : NonzeroIdeal) :
    normSquared (embedding (normalizedGenerator P ^ 6)) = (idealNorm P : ℝ) ^ (6 : ℕ) := by
  rw [map_pow]
  have h := SexticIdeals.ideal_element_norm P
  change ‖embedding (normalizedGenerator P)‖ ^ (2 : ℕ) = _ at h
  unfold normSquared
  rw [norm_pow, ← pow_mul, show 6 * 2 = 2 * 6 by decide, pow_mul, h]

private theorem energy_from_band {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ)
    {B : ℕ → ℝ} {W : SexticEnergy.Weight} (hW : SexticEnergy.WeightBounds B W)
    {Φ : ℝ → ℝ} {f : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hΦ : SexticIdeals.Spec.majorantValue Φ f CΦ)
    (D : PositiveScale) (hD : 1 ≤ D.val) (c₀ T L : ℝ) (hL : 0 ≤ L)
    (hT : T ^ (6 : ℕ) = D.val)
    (hvalue : ∀ P ∈ SexticPrimeIdeals.Spec.goodPrimeBand (Exclusions ψ) c₀ T,
      L ≤ ‖SexticEnergy.idealSum ψ v W D (normalizedGenerator P ^ 6)‖) :
    (Nat.card (SexticPrimeIdeals.Spec.goodPrimeBand (Exclusions ψ) c₀ T) : ℝ) * L ^ 2 ≤
      SexticEnergy.energy ψ v W Φ D := by
  let band := SexticPrimeIdeals.Spec.goodPrimeBand (Exclusions ψ) c₀ T
  have hfin : band.Finite := (ZCount.ideals_up_to_finite T).subset (fun _ h => h.2.2.2)
  let s := hfin.toFinset
  let g (P : NonzeroIdeal) := normalizedGenerator P ^ 6
  have hinj : Set.InjOn g s := by
    intro P hP Q hQ he
    exact sixth_injective (hfin.mem_toFinset.mp hP).1 (hfin.mem_toFinset.mp hQ).1 he
  let term (z : Integer) :=
    Φ (normSquared (embedding z) / D.val) * ‖SexticEnergy.idealSum ψ v W D z‖ ^ 2
  have hnonneg (z : Integer) : 0 ≤ term z := mul_nonneg
    (hΦ.2.2.1 _ (Set.mem_Ici.mpr (div_nonneg (sq_nonneg _) D.property.le))) (sq_nonneg _)
  have hcard : s.card = Nat.card band := by
    let := hfin.fintype
    rw [Nat.card_eq_fintype_card]
    exact Set.Finite.card_toFinset hfin
  calc
    _ = ∑ _P ∈ s, L ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ ∑ P ∈ s, term (g P) := by
      apply Finset.sum_le_sum
      intro P hP
      have hb := hfin.mem_toFinset.mp hP
      have harg : normSquared (embedding (g P)) / D.val ∈ Set.Icc 0 1 := by
        refine ⟨div_nonneg (sq_nonneg _) D.property.le, ?_⟩
        apply (div_le_iff₀ D.property).mpr
        rw [one_mul, ← hT, generator_sixth_norm]
        exact pow_le_pow_left₀ (by positivity) hb.2.2.2 6
      exact (pow_le_pow_left₀ hL (hvalue P hb) 2).trans
        (le_mul_of_one_le_left (sq_nonneg _) (hΦ.2.2.2.1 _ harg))
    _ = ∑ z ∈ s.image g, term z := (Finset.sum_image hinj).symm
    _ ≤ _ := (summable_energy ψ v hW hΦ D hD).sum_le_tsum _ (fun z _ => hnonneg z)

private theorem power_le_trigger {d : ℝ} (hd : 0 < d) {N : ℕ}
    (hlog : (N : ℝ) / 5 ≤ Real.log d) :
    d ^ (-(1 / 40000 : ℝ)) ≤ Real.exp (-(5 / 1000000 : ℝ) * N) := by
  rw [Real.rpow_def_of_pos hd, Real.exp_le_exp]
  linarith

private theorem strict_margin {d K : ℝ} {N : ℕ} (hd : 1 < d) (hK : 0 < K)
    (hlog : (N : ℝ) / 5 ≤ Real.log d)
    (hsmall : Real.log d ≤ (K / 2) * d ^ (1 / 20000 : ℝ)) :
    d ^ (1 / 6 - 1 / 10000 : ℝ) <
      K * (d ^ (1 / 6 : ℝ) / Real.log d) * Real.exp (-(1 / 100000 : ℝ) * N) := by
  have hd₀ : 0 < d := by linarith
  have hl := Real.log_pos hd
  have he : d ^ (-(1 / 20000 : ℝ)) ≤ Real.exp (-(1 / 100000 : ℝ) * N) := by
    rw [Real.rpow_def_of_pos hd₀, Real.exp_le_exp]
    linarith
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  apply (lt_div_iff₀ hl).mpr
  calc
    _ ≤ d ^ (1 / 6 - 1 / 10000 : ℝ) * ((K / 2) * d ^ (1 / 20000 : ℝ)) :=
      mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hd₀.le _)
    _ = (K / 2) * d ^ (1 / 6 - 1 / 20000 : ℝ) := by
      rw [mul_left_comm, ← Real.rpow_add hd₀]
      congr 2
      ring
    _ < K * d ^ (1 / 6 - 1 / 20000 : ℝ) := by
      gcongr
      linarith
    _ = (K * d ^ (1 / 6 : ℝ)) * d ^ (-(1 / 20000 : ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add hd₀]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

theorem lower_energy : Spec.lowerEnergyStatement := by
  intro q inst ψ v B Φ f CΦ hΦ
  obtain ⟨c₀, k, T₀, hc₀, _, hk, _, hband⟩ :=
    SexticPrimeIdeals.prime_band_lower_bound ∅ (Exclusions ψ) (exclusions_valid ψ)
  obtain ⟨C, hC, hcount⟩ := idealFinset_linear_bound
  let A := (|B 0| + 1) * C * 2 / c₀
  let K := k * 6 / 4
  have hA : 0 < A := by dsimp [A]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hlargeT := (tendsto_rpow_atTop (y := (1 / 6 : ℝ)) (by norm_num)).eventually_ge_atTop T₀
  have hlargeA := (tendsto_rpow_atTop
    (y := (1 / 6 - 1 / 40000 : ℝ)) (by norm_num)).eventually_ge_atTop (2 * A)
  have hlittle := (isLittleO_log_rpow_atTop (r := (1 / 20000 : ℝ)) (by norm_num)).bound
    (show 0 < K / 2 by positivity)
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((eventually_ge_atTop (2 : ℝ)).and
    (hlargeT.and (hlargeA.and hlittle)))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (5 * R)
  refine ⟨K, hK, N₀, ?_⟩
  intro N hN W D hW hlow _ htrigger
  change D.val * Real.exp (-(5 / 1000000 : ℝ) * N) ≤ ‖SexticEnergy.idealSum ψ v W D 1‖ at htrigger
  have hN' : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  have hRD : R ≤ D.val := by
    have he := Real.add_one_le_exp ((N : ℝ) / 5)
    linarith
  obtain ⟨hD, hT₀, herror, hsmall⟩ := hR D.val hRD
  let d := D.val
  let T := d ^ (1 / 6 : ℝ)
  let E := Real.exp (-(5 / 1000000 : ℝ) * N)
  have hd : 0 < d := D.property
  have hd₁ : 1 < d := by dsimp [d]; linarith
  have hlogD : 0 < Real.log d := Real.log_pos hd₁
  have hlog : (N : ℝ) / 5 ≤ Real.log d := by
    simpa using Real.log_le_log (Real.exp_pos _) hlow
  have hT : T ^ (6 : ℕ) = d := by
    dsimp [T]
    rw [← Real.rpow_mul_natCast hd.le]
    norm_num
  have hTpos : 0 < T := Real.rpow_pos_of_pos hd _
  have hlogT : Real.log T = Real.log d / 6 := by
    dsimp [T]
    rw [Real.log_rpow hd]
    ring
  have htail : A * (d / T) ≤ d * E / 2 := by
    have hdiff : 2 * A ≤ T * E := calc
      2 * A ≤ d ^ (1 / 6 - 1 / 40000 : ℝ) := herror
      _ = T * d ^ (-(1 / 40000 : ℝ)) := by
        dsimp [T]
        rw [← Real.rpow_add hd]
        rfl
      _ ≤ T * E := mul_le_mul_of_nonneg_left (power_le_trigger hd hlog) hTpos.le
    have hh := mul_le_mul_of_nonneg_left hdiff hd.le
    calc
      A * (d / T) = (A * d) / T := (mul_div_assoc A d T).symm
      _ ≤ d * E / 2 := by
        apply (div_le_iff₀ hTpos).mpr
        rw [show d * E / 2 * T = d * E * T / 2 by ring]
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
        nlinarith only [hh]
  have hvalue : ∀ P ∈ SexticPrimeIdeals.Spec.goodPrimeBand (Exclusions ψ) c₀ T,
      d * E / 2 ≤ ‖SexticEnergy.idealSum ψ v W D (normalizedGenerator P ^ 6)‖ := by
    intro P hp
    have hb : 0 ≤ B 0 := by
      simpa using (norm_nonneg _).trans ((hW 0 0 (Set.mem_univ 0)).2 0 (le_refl 0))
    have hden : 0 < c₀ * T := mul_pos hc₀ hTpos
    have hq : c₀ * T ≤ (idealNorm P : ℝ) := hp.2.2.1.le
    have hdiff := sixth_difference_le ψ v hW D P hp.1 C hC hcount
    have hdiff' : ‖SexticEnergy.idealSum ψ v W D (normalizedGenerator P ^ 6) -
        SexticEnergy.idealSum ψ v W D 1‖ ≤ d * E / 2 := by
      apply hdiff.trans
      apply le_trans _ htail
      calc
        _ ≤ (|B 0| + 1) * (C * (2 * d / (c₀ * T))) := by
          gcongr
          exact (le_abs_self _).trans (by linarith)
        _ = A * (d / T) := by dsimp [A]; ring
    have htri := norm_sub_norm_le (SexticEnergy.idealSum ψ v W D 1)
      (SexticEnergy.idealSum ψ v W D (normalizedGenerator P ^ 6))
    rw [norm_sub_rev] at htri
    change d * E ≤ ‖SexticEnergy.idealSum ψ v W D 1‖ at htrigger
    linarith
  let M := SexticEnergy.energy ψ v W Φ D
  have henergy := energy_from_band ψ v hW hΦ D (by linarith) c₀ T (d * E / 2)
    (by dsimp [E]; positivity) hT hvalue
  have hnormalized :
      K * (d ^ (1 / 6 : ℝ) / Real.log d) * Real.exp (-(1 / 100000 : ℝ) * N) ≤ M / d ^ 2 := by
    apply (le_div_iff₀ (pow_pos hd _)).mpr
    have he : E ^ (2 : ℕ) = Real.exp (-(1 / 100000 : ℝ) * N) := by
      simp only [E, pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [← he]
    calc
      _ = k * (T / Real.log T) * (d * E / 2) ^ 2 := by
        rw [hlogT]
        dsimp [K, T]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (hband T hT₀) (sq_nonneg _)).trans henergy
  have hsmall' : Real.log d ≤ K / 2 * d ^ (1 / 20000 : ℝ) := by
    change ‖Real.log d‖ ≤ K / 2 * ‖d ^ (1 / 20000 : ℝ)‖ at hsmall
    simpa only [Real.norm_eq_abs, abs_of_pos hlogD,
      abs_of_pos (Real.rpow_pos_of_pos hd (1 / 20000 : ℝ))] using hsmall
  change _ ≤ M / d ^ 2 ∧ _ < M / d ^ 2
  exact ⟨hnormalized, (strict_margin hd₁ hK hlog hsmall').trans_le hnormalized⟩

end
end OrdinaryV89.SexticLowerEnergy
