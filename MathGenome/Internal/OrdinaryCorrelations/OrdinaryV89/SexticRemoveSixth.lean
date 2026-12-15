import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticRemoveSixth
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticTranspose
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticIdealSizes
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Rows
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.SexticRemoveSixth

open LocalUniformity.Eisenstein
open SexticSieveDefs.Spec SexticIdealSizes.Spec
open UniqueFactorizationMonoid
open scoped BigOperators

noncomputable section

open private valuation_eq_count sixUnits sixUnits_spec from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private symbol_mul_and_norm from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.Rows

private theorem norm_one_le (I : NonzeroIdeal) : 1 ≤ (idealNorm I : ℝ) := by
  exact_mod_cast ZCount.ideal_norm_pos I

private theorem generator_ideal (I : NonzeroIdeal) : principal (normalizedGenerator I) = I.val :=
  (Eis.normalized_generator_spec I).1.1

private theorem elem_norm_mul (x y : Integer) :
    normSquared (embedding (x * y)) = normSquared (embedding x) * normSquared (embedding y) := by
  simp only [map_mul, normSquared, norm_mul, mul_pow]

private theorem elem_norm_pow (x : Integer) (n : ℕ) :
    normSquared (embedding (x ^ n)) = normSquared (embedding x) ^ n := by
  simp only [map_pow, normSquared, norm_pow, ← pow_mul, Nat.mul_comm]

private theorem elem_norm_generator (I : NonzeroIdeal) :
    normSquared (embedding (normalizedGenerator I)) = (idealNorm I : ℝ) :=
  SexticIdeals.ideal_element_norm I

private theorem elem_norm_unit {u : Integer} (hu : IsUnit u) :
    normSquared (embedding u) = 1 := by
  have h : principal u = ⊤ := Ideal.span_singleton_eq_top.mpr hu
  rw [← Eis.norm_index u hu.ne_zero, h]
  norm_num [Nat.card_eq_one_iff_unique]

private def primeProduct (s : Finset (Ideal Integer)) (e : Ideal Integer → ℕ)
    (hs : ∀ P ∈ s, P ≠ ⊥ ∧ P.IsPrime) : NonzeroIdeal :=
  ⟨∏ P ∈ s, P ^ e P, by
    change (∏ P ∈ s, P ^ e P) ≠ 0
    exact Finset.prod_ne_zero_iff.mpr (fun P hP => pow_ne_zero _ (hs P hP).1)⟩

private theorem valuation_primeProduct (s : Finset (Ideal Integer))
    (e : Ideal Integer → ℕ) (hs : ∀ P ∈ s, P ≠ ⊥ ∧ P.IsPrime) (Q : Ideal Integer) :
    idealValuation Q (primeProduct s e hs) = if Q ∈ s then e Q else 0 := by
  classical
  rw [show idealValuation Q (primeProduct s e hs) = _ from
    valuation_eq_count Q (primeProduct s e hs)]
  change (normalizedFactors (∏ P ∈ s, P ^ e P)).count Q = _
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, normalizedFactors_one]
    simp
  | insert P s hP ih =>
    have hPs := hs P (Finset.mem_insert_self ..)
    have hprime := Ideal.prime_of_isPrime hPs.1 hPs.2
    have hs' : ∀ R ∈ s, R ≠ ⊥ ∧ R.IsPrime := fun R hR => hs R (Finset.mem_insert_of_mem hR)
    have hz : (∏ R ∈ s, R ^ e R) ≠ 0 := (primeProduct s e hs').property
    rw [Finset.prod_insert hP, normalizedFactors_mul (pow_ne_zero _ hprime.ne_zero) hz,
      Multiset.count_add, ih hs', hprime.irreducible.normalizedFactors_pow]
    by_cases h : Q = P
    · subst Q
      simp [hP]
    · simp [h, Multiset.mem_replicate]

private def badPart {S : Set (Ideal Integer)} (hS : ValidExclusions ∅ S)
    (d : S → Fin 6) : NonzeroIdeal := by
  classical
  exact primeProduct hS.2.1.toFinset
    (fun P => if h : P ∈ S then (d ⟨P, h⟩).val else 0)
    (fun P hP => hS.2.2.1 P (hS.2.1.mem_toFinset.mp hP))

private theorem separate_sixth {S : Set (Ideal Integer)} (hS : ValidExclusions ∅ S)
    {k : Integer} (hk : k ≠ 0) :
    ∃ (i : Fin 6) (d : S → Fin 6) (l m : NonzeroIdeal),
      IsGood S m.val ∧ sixthPowerFreeValue m ∧
      k = (sixUnits i * normalizedGenerator (badPart hS d)) *
        normalizedGenerator m * normalizedGenerator l ^ 6 := by
  classical
  let I : NonzeroIdeal := ⟨principal k, Ideal.span_singleton_eq_bot.not.mpr hk⟩
  let v (P : Ideal Integer) := idealValuation P I
  let t := (SexticIdeals.prime_ideal_factorization I).1.toFinset
  have ht (P : Ideal Integer) : P ∈ t ↔ v P ≠ 0 :=
    Set.Finite.mem_toFinset _
  have hp (P) (hP : P ∈ t) : P ≠ ⊥ ∧ P.IsPrime := by
    by_contra hn
    apply (ht P).mp hP
    change idealValuation P I = 0
    rw [idealValuation, ite_eq_right (fun hp => hn ⟨hp.2, hp.1⟩)]
  let d (P : S) : Fin 6 := ⟨v P.val % 6, Nat.mod_lt _ (by decide)⟩
  let l := primeProduct t (fun P => v P / 6) hp
  let m := primeProduct t (fun P => if P ∈ S then 0 else v P % 6) hp
  have hval (P) : idealValuation P m = if P ∈ S then 0 else v P % 6 := by
    rw [valuation_primeProduct]
    by_cases he : P ∈ t
    · rw [ite_eq_left he]
    · simp [he, not_ne_iff.mp (mt (ht P).mpr he)]
  have hgood : IsGood S m.val := by
    intro P hP hle
    obtain ⟨hP0, hPp⟩ := hS.2.2.1 P hP
    have hv := (Eis.valuation_le_iff P m hPp hP0 1).mpr (by simpa using hle)
    rw [hval, ite_eq_left hP] at hv
    omega
  have hfree : sixthPowerFreeValue m := by
    intro P
    rw [hval]
    split
    · decide
    · exact Nat.mod_lt _ (by decide)
  have hbad : (badPart hS d).val = ∏ P ∈ t, P ^ (if P ∈ S then v P % 6 else 0) := by
    change (∏ P ∈ hS.2.1.toFinset, P ^ (if h : P ∈ S then (d ⟨P, h⟩).val else 0)) = _
    simp only [d, dite_eq_ite]
    let f (P : Ideal Integer) := P ^ (if P ∈ S then v P % 6 else 0)
    change (∏ P ∈ hS.2.1.toFinset, f P) = ∏ P ∈ t, f P
    calc
      _ = ∏ P ∈ t ∪ hS.2.1.toFinset, f P := by
        apply Finset.prod_subset Finset.subset_union_right
        intro P _ he
        have hn : P ∉ S := fun h => he (hS.2.1.mem_toFinset.mpr h)
        dsimp only [f]
        rw [ite_eq_right hn, pow_zero]
      _ = _ := by
        symm
        apply Finset.prod_subset Finset.subset_union_left
        intro P _ he
        simp [f, not_ne_iff.mp (mt (ht P).mpr he)]
  have hfactors : (badPart hS d).val * m.val * l.val ^ 6 = principal k := by
    rw [hbad, ← show I.val = principal k from rfl, ← (SexticIdeals.prime_ideal_factorization I).2]
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := t)
      (fun P hP => (ht P).mpr (fun he => hP (by change P ^ v P = 1; simp [he])))]
    change (∏ P ∈ t, P ^ (if P ∈ S then v P % 6 else 0)) *
        (∏ P ∈ t, P ^ (if P ∈ S then 0 else v P % 6)) *
        (∏ P ∈ t, P ^ (v P / 6)) ^ 6 = ∏ P ∈ t, P ^ v P
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun P _ => ?_
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    split_ifs <;> omega
  let x := normalizedGenerator (badPart hS d) * normalizedGenerator m * normalizedGenerator l ^ 6
  have hspan : principal x = principal k := by
    calc
      principal x = principal (normalizedGenerator (badPart hS d)) *
          principal (normalizedGenerator m) * principal (normalizedGenerator l) ^ 6 := by
        simp only [x, principal, Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow]
      _ = principal k := by simpa only [generator_ideal] using hfactors
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  obtain ⟨i, hi⟩ := (sixUnits_spec (u : Integer)).mp u.isUnit
  refine ⟨i, d, l, m, hgood, hfree, ?_⟩
  rw [← hu, hi]
  dsimp [x]
  ac_rfl

private def sixthCutoff (A : ℝ) (l : NonzeroIdeal) : ℝ :=
  A / (idealNorm l : ℝ) ^ (6 : ℕ)

private theorem sixth_root_pow {A : ℝ} (hA : 0 ≤ A) :
    (A ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = A := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hA]
  norm_num

private theorem sixthCutoff_bounds {A : ℝ} (hA : 1 ≤ A)
    (l : idealsUpTo (A ^ (1 / 6 : ℝ))) :
    1 ≤ sixthCutoff A l.val ∧ sixthCutoff A l.val ≤ A := by
  have hq := norm_one_le l.val
  have hq6 : (idealNorm l.val : ℝ) ^ (6 : ℕ) ≤ A := by
    exact (pow_le_pow_left₀ (by positivity) l.property 6).trans_eq
      (sixth_root_pow (zero_le_one.trans hA))
  refine ⟨(le_div_iff₀ (by positivity)).mpr (by simpa using hq6), ?_⟩
  exact div_le_self (zero_le_one.trans hA) (one_le_pow₀ hq)

private theorem sixthCutoff_rpow_le {A γ : ℝ} (hA : 0 ≤ A) (hγ : 1 / 3 ≤ γ)
    (l : NonzeroIdeal) :
    sixthCutoff A l ^ γ ≤ A ^ γ * (idealNorm l : ℝ) ^ (-(3 / 2) : ℝ) := by
  have hq := norm_one_le l
  rw [sixthCutoff, Real.div_rpow hA (by positivity), div_eq_mul_inv,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (idealNorm l : ℝ)),
    ← Real.rpow_neg (by positivity : 0 ≤ (idealNorm l : ℝ))]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hq (by push_cast; linarith)) (by positivity)

private def powerTerms (β A B : ℝ) : ℝ :=
  A ^ β + A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ) + A ^ (1 / 3 : ℝ) * B ^ (5 / 6 : ℝ)

private theorem powerTerms_nonneg (β : ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ powerTerms β A B := by
  unfold powerTerms
  positivity

private theorem powerTerms_cutoff_le {β A B : ℝ} (hβ : 1 ≤ β)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (l : NonzeroIdeal) :
    powerTerms β (sixthCutoff A l) B ≤
      (idealNorm l : ℝ) ^ (-(3 / 2) : ℝ) * powerTerms β A B := by
  have h₁ := sixthCutoff_rpow_le hA (show 1 / 3 ≤ β by linarith) l
  have h₂ := mul_le_mul_of_nonneg_right
    (sixthCutoff_rpow_le hA (by norm_num : (1 / 3 : ℝ) ≤ 5 / 6) l)
    (Real.rpow_nonneg hB (1 / 3 : ℝ))
  have h₃ := mul_le_mul_of_nonneg_right
    (sixthCutoff_rpow_le hA le_rfl l) (Real.rpow_nonneg hB (5 / 6 : ℝ))
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by unfold powerTerms; ring)

private theorem sum_cutoff_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (β A B : ℝ), 1 ≤ β → 1 ≤ A → 1 ≤ B →
      (∑ᶠ l : idealsUpTo (A ^ (1 / 6 : ℝ)), (B + powerTerms β (sixthCutoff A l.val) B))
        ≤ C * dualBoundValue β A B := by
  classical
  obtain ⟨_, _, C, hC, hcount⟩ := SexticIdealSizes.element_count
  have hcard (x : ℝ) (hx : 0 ≤ x) : (Nat.card (idealsUpTo x) : ℝ) ≤ C * x := by
    have h := hcount x hx
    rw [(SexticIdealSizes.element_count.1 x).2, Nat.cast_mul, Nat.cast_ofNat] at h
    have : 0 ≤ (Nat.card (idealsUpTo x) : ℝ) := by positivity
    linarith
  -- Every positive cutoff exponent is at least one third. The accepted
  -- series of q^(-3/2) therefore bounds all three sums at once.
  let W : ℝ := ∑' l : NonzeroIdeal, (idealNorm l : ℝ) ^ (-(3 / 2) : ℝ)
  have hW : 0 ≤ W := tsum_nonneg (fun _ => by positivity)
  refine ⟨C + W, by linarith, ?_⟩
  intro β A B hβ hA hB
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  let x : ℝ := A ^ (1 / 6 : ℝ)
  let : Fintype (idealsUpTo x) := (ZCount.ideals_up_to_finite x).fintype
  change (∑ᶠ l : idealsUpTo x, _) ≤ _
  rw [finsum_eq_sum_of_fintype]
  have hsum : (∑ l : idealsUpTo x, (idealNorm l.val : ℝ) ^ (-(3 / 2) : ℝ)) ≤ W := by
    let f (l : NonzeroIdeal) := (idealNorm l : ℝ) ^ (-(3 / 2) : ℝ)
    let e : idealsUpTo x ↪ NonzeroIdeal := ⟨Subtype.val, Subtype.val_injective⟩
    change (∑ l : idealsUpTo x, f (e l)) ≤ _
    rw [← Finset.sum_map]
    exact SexticIdealSizes.norm_series.sum_le_tsum _ (fun _ _ => by positivity)
  have hnonneg := powerTerms_nonneg β hA0 hB0
  calc
    _ ≤ ∑ l : idealsUpTo x, (B + (idealNorm l.val : ℝ) ^ (-(3 / 2) : ℝ) * powerTerms β A B) :=
      Finset.sum_le_sum (fun l _ => add_le_add_right (powerTerms_cutoff_le hβ hA0 hB0 l.val) B)
    _ = (Nat.card (idealsUpTo x) : ℝ) * B +
        (∑ l : idealsUpTo x, (idealNorm l.val : ℝ) ^ (-(3 / 2) : ℝ)) * powerTerms β A B := by
      rw [Finset.sum_add_distrib, Finset.sum_mul]
      simp [Nat.card_eq_fintype_card, nsmul_eq_mul]
    _ ≤ C * x * B + W * powerTerms β A B := by
      exact add_le_add (mul_le_mul_of_nonneg_right (hcard x (by positivity)) hB0)
        (mul_le_mul_of_nonneg_right hsum hnonneg)
    _ ≤ (C + W) * dualBoundValue β A B := by
      have hBW : 0 ≤ W * (B * x) := by positivity
      have hCP := mul_nonneg hC.le hnonneg
      change _ ≤ (C + W) * (B * x + _ + _ + _)
      unfold powerTerms at *
      linarith only [hBW, hCP]

private theorem restricted_bound {S : Set (Ideal Integer)} {β : ℝ}
    (hS : ValidExclusions ∅ S) (hβ : hypothesisValue S β) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B T : ℝ, 1 ≤ B → 1 ≤ T → T ≤ A →
      ∀ z : columnsValue S B → ℂ,
      (∑ᶠ m : columnsValue S T, ‖∑ᶠ b : columnsValue S B,
        z b * sexticSymbol b.val (normalizedGenerator m.val)‖ ^ 2)
        ≤ C * (2 * A * B) ^ ε * (B + powerTerms β T B) *
          ∑ᶠ b : columnsValue S B, ‖z b‖ ^ 2 := by
  obtain ⟨C₁, hC₁, htranspose⟩ := SexticTranspose.transpose_bound S hS
  obtain ⟨C₂, hC₂, hhyp⟩ := hβ.2 ε hε
  refine ⟨C₁ * C₂, by positivity, ?_⟩
  intro A B T hB hT hTA z
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hA0 : 0 ≤ A := hT0.trans hTA
  have hp : 0 ≤ B + powerTerms β T B :=
    add_nonneg hB0 (powerTerms_nonneg β hT0 hB0)
  have hab : (2 * B * T) ^ ε ≤ (2 * A * B) ^ ε := by
    apply Real.rpow_le_rpow (by positivity) _ hε.le
    calc
      _ = 2 * T * B := by ring
      _ ≤ _ := by gcongr
  have hh : sieveNormValue S B T ≤ C₂ * (2 * B * T) ^ ε * (B + powerTerms β T B) := by
    have he : B + powerTerms β T B =
        B + T ^ β + B ^ (5 / 6 : ℝ) * T ^ (1 / 3 : ℝ) +
          B ^ (1 / 3 : ℝ) * T ^ (5 / 6 : ℝ) := by unfold powerTerms; ring
    rw [he]
    exact hhyp (B, T) hB hT
  let K : ℝ := (C₁ * C₂) * (2 * A * B) ^ ε * (B + powerTerms β T B)
  have hk : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (by positivity) hp
  have hs : sieveNormValue S T B ≤ K := calc
    _ ≤ C₁ * sieveNormValue S B T := htranspose T B hT hB
    _ ≤ C₁ * (C₂ * (2 * B * T) ^ ε * (B + powerTerms β T B)) :=
      mul_le_mul_of_nonneg_left hh hC₁.le
    _ = (C₁ * C₂) * (2 * B * T) ^ ε * (B + powerTerms β T B) := by ring
    _ ≤ K := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (by positivity)) hp
  change _ ≤ K * _
  simpa only [matrixValue, mul_comm] using (SexticTranspose.extremal S T B K hk).mp hs z

private theorem unrestricted_of_hypothesis {S : Set (Ideal Integer)} {β : ℝ}
    (hS : ValidExclusions ∅ S) (hβ : 1 ≤ β) (hH : hypothesisValue S β) :
    Spec.unrestrictedBound S β := by
  classical
  constructor
  · intro i hA hB
    have hdual : 0 ≤ dualBoundValue β i.1.1 i.1.2 := by
      have hA0 : 0 ≤ i.1.1 := zero_le_one.trans hA
      have hB0 : 0 ≤ i.1.2 := zero_le_one.trans hB
      unfold dualBoundValue
      positivity
    exact ⟨finsum_nonneg (fun _ => sq_nonneg _),
      mul_nonneg hdual (finsum_nonneg (fun _ => sq_nonneg _))⟩
  intro ε hε
  obtain ⟨C, hC, hrestricted⟩ := restricted_bound hS hH ε hε
  obtain ⟨D, hD, hcut⟩ := sum_cutoff_bounds
  let : Fintype S := hS.2.1.fintype
  let U := Fin 6 × (S → Fin 6)
  let : Fintype U := inferInstanceAs (Fintype (Fin 6 × (S → Fin 6)))
  refine ⟨(Fintype.card U + 1 : ℝ) * C * D, by positivity, ?_⟩
  rintro ⟨⟨A, B⟩, z⟩ hA hB
  let L := idealsUpTo (A ^ (1 / 6 : ℝ))
  let T (l : L) : ℝ := sixthCutoff A l.val
  let M (l : L) := columnsValue S (T l)
  let : Fintype L := (ZCount.ideals_up_to_finite _).fintype
  let (l : L) : Fintype (M l) := (SexticSieveDefs.columns_finite S (T l)).fintype
  let : Fintype (elementsUpTo A) := (SexticIdealSizes.element_count.1 A).1.fintype
  let : Fintype (columnsValue S B) := (SexticSieveDefs.columns_finite S B).fintype
  let arg (u : U) : Integer := sixUnits u.1 * normalizedGenerator (badPart hS u.2)
  let row (r : Σ l : L, U × M l) : Integer :=
    arg r.2.1 * normalizedGenerator r.2.2.val * normalizedGenerator r.1.val ^ 6
  -- Discard the norm of the excluded-prime part when enlarging the row range.
  have hex (k : elementsUpTo A) : ∃ r, row r = k.val := by
    obtain ⟨i, d, l, m, hm, hfree, hrow⟩ := separate_sixth hS k.property.1
    have hu : IsUnit (sixUnits i) := (sixUnits_spec _).mpr ⟨i, rfl⟩
    have hnorm := k.property.2
    rw [hrow, elem_norm_mul, elem_norm_mul, elem_norm_mul, elem_norm_unit hu, one_mul,
      elem_norm_pow, elem_norm_generator, elem_norm_generator, elem_norm_generator] at hnorm
    have hmcut : (idealNorm m : ℝ) * (idealNorm l : ℝ) ^ (6 : ℕ) ≤ A := by
      refine le_trans ?_ hnorm
      have ha := norm_one_le (badPart hS d)
      calc
        _ = (1 * (idealNorm m : ℝ)) * (idealNorm l : ℝ) ^ (6 : ℕ) := by simp
        _ ≤ _ := by gcongr
    have hlcut : (idealNorm l : ℝ) ^ (6 : ℕ) ≤ A := by
      exact (le_mul_of_one_le_left (by positivity) (norm_one_le m)).trans hmcut
    have hl : l ∈ L := by
      change (idealNorm l : ℝ) ≤ A ^ (1 / 6 : ℝ)
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 6 ≠ 0)).mp
      exact hlcut.trans_eq (sixth_root_pow (zero_le_one.trans hA)).symm
    have hml : m ∈ M ⟨l, hl⟩ := by
      refine ⟨hm, hfree, ?_⟩
      change (idealNorm m : ℝ) ≤ A / (idealNorm l : ℝ) ^ (6 : ℕ)
      exact (le_div_iff₀ (pow_pos (zero_lt_one.trans_le (norm_one_le l)) _)).mpr hmcut
    exact ⟨⟨⟨l, hl⟩, (i, d), ⟨m, hml⟩⟩, hrow.symm⟩
  -- A selected tuple recovers its original element, so the selection is injective.
  let e : elementsUpTo A ↪ (Σ l : L, U × M l) :=
    ⟨fun k => Classical.choose (hex k), fun k k' he => Subtype.ext <| calc
      k.val = row (Classical.choose (hex k)) := (Classical.choose_spec (hex k)).symm
      _ = row (Classical.choose (hex k')) := congrArg row he
      _ = k'.val := Classical.choose_spec (hex k')⟩
  let F (k : Integer) : ℝ := ‖∑ b : columnsValue S B, z b * sexticSymbol b.val k‖ ^ 2
  let mass : ℝ := ∑ b : columnsValue S B, ‖z b‖ ^ 2
  have hmass : 0 ≤ mass := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let H : ℝ := C * (2 * A * B) ^ ε
  have hH0 : 0 ≤ H := by dsimp [H]; positivity
  have hres (l : L) (u : U) :
      (∑ m : M l, F (row ⟨l, u, m⟩)) ≤ H * (B + powerTerms β (T l) B) * mass := by
    -- Keep the actual character value on the sixth power, including its zeros.
    let w (b : columnsValue S B) :=
      z b * (sexticSymbol b.val (arg u) *
        sexticSymbol b.val (normalizedGenerator l.val ^ 6))
    have hs (b : columnsValue S B) :=
      symbol_mul_and_norm (n := b.val) (⟨hS, b.property.1⟩ : CoeffSpec.Good ∅ S b.val)
    have hw : (∑ b, ‖w b‖ ^ 2) ≤ mass := by
      apply Finset.sum_le_sum
      intro b _
      have hb : ‖w b‖ ≤ ‖z b‖ := by
        simp only [w, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) <|
          (mul_le_of_le_one_right (norm_nonneg _) ((hs b).2 _)).trans ((hs b).2 _)
      gcongr
    have hentry (m : M l) :
        F (row ⟨l, u, m⟩) =
          ‖∑ b : columnsValue S B,
            w b * sexticSymbol b.val (normalizedGenerator m.val)‖ ^ 2 := by
      dsimp only [F, row]
      congr 2
      apply Finset.sum_congr rfl
      intro b _
      rw [(hs b).1, (hs b).1]
      dsimp only [w]
      ring
    obtain ⟨hT, hTA⟩ := sixthCutoff_bounds hA l
    have hrest := hrestricted A B (T l) hB hT hTA w
    simp only [finsum_eq_sum_of_fintype] at hrest
    simp only [hentry]
    exact hrest.trans <| mul_le_mul_of_nonneg_left hw
      (mul_nonneg hH0 (add_nonneg (by positivity)
        (powerTerms_nonneg β (zero_le_one.trans hT) (zero_le_one.trans hB))))
  have hinj : (∑ k : elementsUpTo A, F k.val) ≤ ∑ r, F (row r) := by
    calc
      _ = ∑ k : elementsUpTo A, F (row (e k)) := by
        apply Finset.sum_congr rfl
        intro k _
        exact congrArg F (Classical.choose_spec (hex k)).symm
      _ ≤ _ := by
        rw [← Finset.sum_map Finset.univ e (fun r => F (row r))]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hgroup :
      (∑ r, F (row r)) ≤ (Fintype.card U : ℝ) * H *
        (∑ l : L, (B + powerTerms β (T l) B)) * mass := by
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ l : L, ∑ _ : U, H * (B + powerTerms β (T l) B) * mass :=
        Finset.sum_le_sum (fun l _ => Finset.sum_le_sum (fun u _ => hres l u))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_mul,
          ← mul_assoc, Finset.mul_sum]
  have hsum := hcut β A B hβ hA hB
  change (∑ᶠ l : L, (B + powerTerms β (T l) B)) ≤ _ at hsum
  rw [finsum_eq_sum_of_fintype] at hsum
  have hdual : 0 ≤ dualBoundValue β A B := by
    have : 0 ≤ A := zero_le_one.trans hA
    have : 0 ≤ B := zero_le_one.trans hB
    unfold dualBoundValue
    positivity
  change (∑ᶠ k : elementsUpTo A, ‖∑ᶠ b : columnsValue S B, z b * sexticSymbol b.val k.val‖ ^ 2) ≤ _
  simp only [finsum_eq_sum_of_fintype]
  change (∑ k : elementsUpTo A, F k.val) ≤
    (↑(Fintype.card U) + 1) * C * D * (2 * A * B) ^ ε * (dualBoundValue β A B * mass)
  calc
    _ ≤ _ := hinj
    _ ≤ _ := hgroup
    _ ≤ (Fintype.card U : ℝ) * H * (D * dualBoundValue β A B) * mass :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity)) hmass
    _ ≤ (↑(Fintype.card U) + 1) * H * (D * dualBoundValue β A B) * mass := by
      apply mul_le_mul_of_nonneg_right _ hmass
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hH0)
        (mul_nonneg hD.le hdual)
    _ = _ := by dsimp only [H]; ring

theorem remove_sixth : Spec.removeSixthStatement := by
  intro S β hS hβ _ hH
  exact unrestricted_of_hypothesis hS (by linarith) hH

theorem remove_sixth_one : Spec.removeSixthOneStatement := by
  intro S hS hH
  exact unrestricted_of_hypothesis hS le_rfl hH

end

end OrdinaryV89.SexticRemoveSixth
