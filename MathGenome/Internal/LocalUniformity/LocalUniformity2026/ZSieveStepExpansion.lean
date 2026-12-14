import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSieveStepExpansion
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveKernel
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Eisenstein.ZSieveStepExpansion

noncomputable section
open scoped BigOperators
open Classical SieveKernelSpec SieveNormSpec SieveStepExpansionSpec

open private idealFinset mem_idealFinset from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
open private finite_divisors divides_norm_le quadratic_norm_le_one ideal_scale_sum
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveKernel

private theorem mem_finiteSet {s : Set NonzeroIdeal} (hs : s.Finite) (I : NonzeroIdeal) :
    I ∈ finiteSet s ↔ I ∈ s := by
  rw [finiteSet, dite_eq_left hs, Set.Finite.mem_toFinset]

theorem mem_retainedRows (M N : ℝ) (m : NonzeroIdeal) :
    m ∈ retainedRows M N ↔ q m.val ≤ 3 * M ∧ squarefreeCutoff M N < q (idealSquarefreePart m) := by
  rw [retainedRows, Finset.mem_filter,
    show m ∈ finiteSet {a | q a.val ≤ 3 * M} ↔ _ from
      mem_finiteSet (ZCount.ideals_up_to_finite (3 * M)) m]
  rfl

private theorem retainedRows_eq_filter (M N : ℝ) :
    retainedRows M N = (idealFinset (3 * M)).filter
      (fun m => squarefreeCutoff M N < q (idealSquarefreePart m)) := by
  ext m
  rw [mem_retainedRows, Finset.mem_filter]
  exact and_congr mem_idealFinset.symm Iff.rfl

theorem mem_idealDivisors (b r : NonzeroIdeal) :
    r ∈ idealDivisors b ↔ b.val ≤ r.val :=
  mem_finiteSet (finite_divisors b) r

theorem idealDivisors_eq_filter (b : NonzeroIdeal) :
    idealDivisors b = (idealFinset (q b.val)).filter (fun r => b.val ≤ r.val) := by
  ext r
  rw [mem_idealDivisors, Finset.mem_filter, mem_idealFinset]
  exact ⟨fun h => ⟨divides_norm_le h, h⟩, And.right⟩

open private quadratic_sq_on_unit entry_zero_of_common_prime unit_of_coprime
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveNorm

private theorem divisor_good {S : Set (Ideal Integer)} {I J : NonzeroIdeal}
    (h : I.val ≤ J.val) (hI : IsGood S I.val) : IsGood S J.val :=
  fun P hP hJ => hI P hP (h.trans hJ)

private theorem conj_quadratic {S : Set (Ideal Integer)} {moduli : Finset (Ideal Integer)}
    (hs : ValidExclusions moduli S) {I m : NonzeroIdeal} (hI : IsGood S I.val) :
    star (quadraticSymbol I (normalizedGenerator m)) =
      quadraticSymbol I (normalizedGenerator m) := by
  by_cases h : I.val ⊔ m.val = ⊤
  · have hsq := quadratic_sq_on_unit hs hI (normalizedGenerator m) (unit_of_coprime h)
    rcases eq_or_eq_neg_of_sq_eq_sq _ (1 : ℂ) (hsq.trans (one_pow _).symm) with h₁ | h₁
    all_goals simp [h₁]
  · simp [entry_zero_of_common_prime hs hI h]

/-- Identify the coefficient of a pair of columns on an arbitrary ideal row. -/
theorem quadratic_pair_product {S : Set (Ideal Integer)} {moduli : Finset (Ideal Integer)}
    (hs : ValidExclusions moduli S) {N : ℝ} {n₁ n₂ : Band S N} {d b c : NonzeroIdeal}
    (hp : ColumnPair n₁ n₂ d b c) (m : NonzeroIdeal) :
    quadraticSymbol n₁.val (normalizedGenerator m) *
        star (quadraticSymbol n₂.val (normalizedGenerator m)) =
      if Coprime m.val d.val then pairCharacter b c m else 0 := by
  classical
  rw [conj_quadratic hs n₂.property.1]
  have hd : IsGood S d.val :=
    divisor_good (Ideal.dvd_iff_le.mp ⟨b.val, hp.1⟩) n₁.property.1
  have hm₁ : quadraticSymbol n₁.val (normalizedGenerator m) =
      quadraticSymbol d (normalizedGenerator m) * quadraticSymbol b (normalizedGenerator m) :=
    Symbols.symbol_mul_denominator 2 1 d b n₁.val _ hp.1
  have hm₂ : quadraticSymbol n₂.val (normalizedGenerator m) =
      quadraticSymbol d (normalizedGenerator m) * quadraticSymbol c (normalizedGenerator m) :=
    Symbols.symbol_mul_denominator 2 1 d c n₂.val _ hp.2.1
  rw [hm₁, hm₂]
  split_ifs with h
  · have hsq := quadratic_sq_on_unit hs hd (normalizedGenerator m)
      (unit_of_coprime (show d.val ⊔ m.val = ⊤ by simpa [Coprime, sup_comm] using h))
    calc
      _ = quadraticSymbol d (normalizedGenerator m) ^ 2 * pairCharacter b c m := by
        unfold pairCharacter
        ring
      _ = _ := by rw [hsq, one_mul]
  · have hn : d.val ⊔ m.val ≠ ⊤ := by simpa [Coprime, sup_comm] using h
    simp [entry_zero_of_common_prime hs hd hn]

theorem retained_kernel_formula
    {S : Set (Ideal Integer)} {moduli : Finset (Ideal Integer)} (hs : ValidExclusions moduli S)
    {M N : ℝ} (hN : 1 ≤ N) (hNM : N ≤ M) {W : ℝ → ℝ} (hW : IsWeight W)
    {n₁ n₂ : Band S N} {d b c : NonzeroIdeal} (hp : ColumnPair n₁ n₂ d b c) :
    retainedPairKernel W M N n₁ n₂ =
      dualKernel W M d b c - removedKernel W M (squarefreeCutoff M N) d b c := by
  have hM : 0 < M := by linarith
  let allRows := (ZCount.ideals_up_to_finite (3 * M)).toFinset
  let f := fun m : NonzeroIdeal => if Coprime m.val d.val then
    (W (q m.val / M) : ℂ) * pairCharacter b c m else 0
  let p := fun m : NonzeroIdeal => q (idealSquarefreePart m) ≤ squarefreeCutoff M N
  have hfs : Function.support f ⊆ (allRows : Set NonzeroIdeal) := by
    intro m hm
    refine (Set.Finite.mem_toFinset _).2 ?_
    show q m.val ≤ 3 * M
    have hWm : W (q m.val / M) ≠ 0 := by
      intro hz
      apply hm
      simp [f, hz]
    exact (div_le_iff₀ hM).1 ((hW.2.1 hWm).2)
  have hrem : removedKernel W M (squarefreeCutoff M N) d b c =
      ∑ m ∈ allRows.filter p, f m := by
    have he : (fun m => if Coprime m.val d.val ∧ p m then
        (W (q m.val / M) : ℂ) * pairCharacter b c m else 0) =
        (fun m => if p m then f m else 0) := by
      funext m
      by_cases hm : p m <;> simp [hm, f]
    change (∑ᶠ m, _) = _
    rw [show (fun m => if Coprime m.val d.val ∧
      q (idealSquarefreePart m) ≤ squarefreeCutoff M N then
        (W (q m.val / M) : ℂ) * pairCharacter b c m else 0) = _ from he]
    rw [finsum_eq_sum_of_support_subset _ (s := allRows.filter p)]
    · exact Finset.sum_congr rfl (fun m hm => ite_eq_left (Finset.mem_filter.1 hm).2)
    · intro m hm
      have hpm : p m := by
        by_contra hn
        exact hm (ite_eq_right hn)
      exact Finset.mem_filter.2 ⟨hfs (fun hz => hm (by simp [hpm, hz])), hpm⟩
  have hfull : dualKernel W M d b c = ∑ m ∈ allRows, f m := by
    rw [← (ZSieveKernel.poissonKernel moduli S hs M N (hN.trans hNM) hN W hW n₁ n₂ d b c hp).2]
    exact finsum_eq_sum_of_support_subset f hfs
  have hrows : retainedRows M N = allRows.filter (fun m => ¬ p m) := by
    rw [retainedRows_eq_filter]
    ext m
    simp only [Finset.mem_filter, p, allRows, not_le]
    rfl
  rw [retainedPairKernel, hfull, hrem, hrows]
  rw [← Finset.sum_filter_add_sum_filter_not allRows p f, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [quadratic_pair_product hs hp m]
  by_cases hm : Coprime m.val d.val <;> simp [f, hm]

open private idealMul ideal_factors_mul ideal_from_factors exponentsEquiv idealNorm_mul
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
open private valuation_eq_count from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open UniqueFactorizationMonoid

private theorem valuation_count (P : Ideal Integer) (I : NonzeroIdeal) :
    idealValuation P I = (normalizedFactors I.val).count P :=
  valuation_eq_count P I


theorem ideal_ext_by_valuation {I J : NonzeroIdeal}
    (h : ∀ P, idealValuation P I = idealValuation P J) : I = J := by
  apply ideal_from_factors
  ext P
  simpa only [valuation_count] using h P

private theorem valuation_mul (P : Ideal Integer) (a b : NonzeroIdeal) :
    idealValuation P (idealMul (a,b)) = idealValuation P a + idealValuation P b := by
  simp only [valuation_count, ideal_factors_mul, Multiset.count_add]

private theorem factor_of_valuations (I : NonzeroIdeal) (v : Ideal Integer → ℕ)
    (hv : ∀ P, v P ≤ idealValuation P I) :
    ∃ J : NonzeroIdeal, ∀ P, idealValuation P J = v P := by
  classical
  let s := (normalizedFactors I.val).toFinset
  let ks (P : s) : Fin ((normalizedFactors I.val).count P.val + 1) :=
    ⟨v P.val, Nat.lt_succ_of_le (by simpa [valuation_count] using hv P.val)⟩
  let p := (exponentsEquiv I).symm ks
  refine ⟨p.val.1, fun P => ?_⟩
  by_cases hp : P ∈ s
  · have h := congrArg (fun t => (t ⟨P, hp⟩).val)
      ((exponentsEquiv I).apply_symm_apply ks)
    rw [valuation_count]
    exact h
  · have hz : idealValuation P I = 0 := by
      rw [valuation_count]
      exact Multiset.count_eq_zero_of_notMem (fun h => hp (Multiset.mem_toFinset.2 h))
    have h := valuation_mul P p.val.1 p.val.2
    change idealValuation P (idealMul p.val) = _ at h
    rw [p.property, hz] at h
    have hle := hv P
    omega

private def squareIdeal (I : NonzeroIdeal) : NonzeroIdeal :=
  idealMul (I,I)

open private squareDecomposition from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveKernel

abbrev squarefreeSquareEquiv := squareDecomposition

open private ideal_odd from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveNorm
open private quadratic_num_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuadratic

private theorem norm_mul_ideals (a b : NonzeroIdeal) :
    q (idealMul (a,b)).val = q a.val * q b.val := by
  change (idealNorm (idealMul (a,b)) : ℝ) = (idealNorm a : ℝ) * (idealNorm b : ℝ)
  exact_mod_cast idealNorm_mul (a,b)

private theorem norm_square_ideal (l : NonzeroIdeal) :
    q (squareIdeal l).val = q l.val ^ 2 := by
  rw [squareIdeal, norm_mul_ideals, pow_two]

private theorem coprime_mul_right {I J K : Ideal Integer} :
    Coprime I (J * K) ↔ Coprime I J ∧ Coprime I K := by
  unfold Coprime
  constructor
  · intro h
    exact ⟨top_unique (h ▸ sup_le_sup_left Ideal.mul_le_left I),
      top_unique (h ▸ sup_le_sup_left Ideal.mul_le_right I)⟩
  · rintro ⟨hJ, hK⟩
    rw [Ideal.sup_mul_eq_of_coprime_right hK, hJ]

private theorem quadratic_square_product {S : Set (Ideal Integer)} {moduli : Finset (Ideal Integer)}
    (hs : ValidExclusions moduli S) {b : NonzeroIdeal} (hb : IsGood S b.val) (a l : NonzeroIdeal) :
    quadraticSymbol b (normalizedGenerator (idealMul (a, squareIdeal l))) =
      if Coprime l.val b.val then quadraticSymbol b (normalizedGenerator a) else 0 := by
  have ho := ideal_odd hs hb
  rw [Eis.normalized_generator_mul a (squareIdeal l) _ rfl,
    Eis.normalized_generator_mul l l (squareIdeal l) rfl,
    quadratic_num_mul b ho, quadratic_num_mul b ho, ← sq]
  split_ifs with h
  · rw [quadratic_sq_on_unit hs hb _ (unit_of_coprime (by simpa [Coprime, sup_comm] using h)),
      mul_one]
  · rw [entry_zero_of_common_prime (J := l) hs hb (by simpa [Coprime, sup_comm] using h), zero_pow (by decide),
      mul_zero]

theorem pairCharacter_square_product {S : Set (Ideal Integer)} {moduli : Finset (Ideal Integer)}
    (hs : ValidExclusions moduli S) {b c : NonzeroIdeal}
    (hb : IsGood S b.val) (hc : IsGood S c.val) (a l : NonzeroIdeal) :
    pairCharacter b c (idealMul (a, squareIdeal l)) =
      if Coprime l.val (b.val * c.val) then pairCharacter b c a else 0 := by
  unfold pairCharacter
  rw [quadratic_square_product hs hb, quadratic_square_product hs hc]
  simp only [coprime_mul_right]
  by_cases h₁ : Coprime l.val b.val <;> by_cases h₂ : Coprime l.val c.val <;> simp [h₁, h₂]

/-- Reindex the summable dual frequencies into a squarefree part and a square. -/
private theorem dual_frequency_square_sum_and_summable {S : Set (Ideal Integer)} {moduli : Finset (Ideal Integer)}
    (hs : ValidExclusions moduli S) {b c : NonzeroIdeal}
    (hb : IsGood S b.val) (hc : IsGood S c.val)
    (U : ℝ → ℂ) (X : ℝ)
    (hf : Summable fun j : NonzeroIdeal => pairCharacter b c j * U (X * q j.val)) :
    (∑' j : NonzeroIdeal, pairCharacter b c j * U (X * q j.val)) =
      (∑' a : {a : NonzeroIdeal // IsSquarefree a}, pairCharacter b c a.val *
        ∑' l : NonzeroIdeal, if Coprime l.val (b.val * c.val) then
          U (X * (q a.val.val * q l.val ^ 2)) else 0) ∧
    Summable (fun a : {a : NonzeroIdeal // IsSquarefree a} => pairCharacter b c a.val *
        ∑' l : NonzeroIdeal, if Coprime l.val (b.val * c.val) then
          U (X * (q a.val.val * q l.val ^ 2)) else 0) := by
  let f := fun j : NonzeroIdeal => pairCharacter b c j * U (X * q j.val)
  let e := squarefreeSquareEquiv
  have he : Summable (f ∘ e) := e.summable_iff.mpr hf
  have hinner (a : {a : NonzeroIdeal // IsSquarefree a}) :
      (∑' l : NonzeroIdeal, (f ∘ e) (a,l)) = pairCharacter b c a.val *
        ∑' l : NonzeroIdeal, if Coprime l.val (b.val * c.val) then
          U (X * (q a.val.val * q l.val ^ 2)) else 0 := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro l
    change pairCharacter b c (idealMul (a.val, squareIdeal l)) *
      U (X * q (idealMul (a.val, squareIdeal l)).val) = _
    rw [pairCharacter_square_product hs hb hc, norm_mul_ideals, norm_square_ideal]
    split_ifs <;> simp
  constructor
  · change (∑' j, f j) = _
    calc
      _ = ∑' p, (f ∘ e) p := (e.tsum_eq f).symm
      _ = ∑' a, ∑' l, (f ∘ e) (a,l) := he.tsum_prod
      _ = _ := tsum_congr hinner
  · exact he.prod.congr hinner
private def multiplesEquiv (r : NonzeroIdeal) : NonzeroIdeal ≃ {l : NonzeroIdeal // l.val ≤ r.val} := by
  let f (l : NonzeroIdeal) : {l : NonzeroIdeal // l.val ≤ r.val} :=
    ⟨idealMul (r,l), Ideal.mul_le_left⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    have hf : r.val * a.val = r.val * b.val := congrArg
      (fun l : {l : NonzeroIdeal // l.val ≤ r.val} => l.val.val) h
    exact Subtype.ext (mul_left_cancel₀ r.property hf)
  · intro l
    obtain ⟨b, hb⟩ := Ideal.dvd_iff_le.mpr l.property
    have hb0 : b ≠ ⊥ := fun h => l.val.property (hb.trans (by rw [h, Ideal.mul_bot]))
    exact ⟨⟨b, hb0⟩, Subtype.ext (Subtype.ext hb.symm)⟩
private theorem mobius_indicator (b l : NonzeroIdeal) :
    (∑ r ∈ idealDivisors b, if l.val ≤ r.val then (idealMobius r : ℂ) else 0) =
      if Coprime l.val b.val then 1 else 0 := by
  let g : NonzeroIdeal := ⟨l.val ⊔ b.val,
    fun h => l.property (le_bot_iff.mp (le_sup_left.trans_eq h))⟩
  let F := fun r : NonzeroIdeal => if g.val ≤ r.val then idealMobius r else 0
  have hs : Function.support F ⊆ (idealDivisors b : Set NonzeroIdeal) := by
    intro r hr
    apply (mem_idealDivisors b r).2
    by_contra hn
    have hg : ¬g.val ≤ r.val := fun hg => hn (le_sup_right.trans hg)
    exact hr (ite_eq_right hg)
  have he := Eis.mobius_divisor_sum g
  change (∑ᶠ r, F r) = _ at he
  rw [finsum_eq_sum_of_support_subset F hs] at he
  have hc := congrArg (fun z : ℤ => (z : ℂ)) he
  push_cast at hc
  change _ = if Coprime l.val b.val then 1 else 0 at hc
  rw [← hc]
  apply Finset.sum_congr rfl
  intro r hr
  have hb := (mem_idealDivisors b r).1 hr
  have hg : g.val ≤ r.val ↔ l.val ≤ r.val := by
    change l.val ⊔ b.val ≤ r.val ↔ _
    rw [sup_le_iff, and_iff_left hb]
  simp only [F, hg, Int.cast_ite, Int.cast_zero]

/-- Möbius inclusion in the square-factor sum. This can be used for either
weight and later with the two independent divisor sets of the columns. -/
theorem coprime_radial_sum (U : ℝ → ℂ) (Z : ℝ) (b : NonzeroIdeal)
    (hf : Summable fun l : NonzeroIdeal => U ((q l.val / Z) ^ 2)) :
    (∑' l : NonzeroIdeal, if Coprime l.val b.val then U ((q l.val / Z) ^ 2) else 0) =
      ∑ r ∈ idealDivisors b, (idealMobius r : ℂ) * radialSum U (Z / q r.val) := by
  let f := fun l : NonzeroIdeal => U ((q l.val / Z) ^ 2)
  have he (r l : NonzeroIdeal) : (if l.val ≤ r.val then (idealMobius r : ℂ) else 0) * f l =
      if l.val ≤ r.val then (idealMobius r : ℂ) * f l else 0 := by split_ifs <;> simp
  calc
    _ = ∑' l : NonzeroIdeal, ∑ r ∈ idealDivisors b,
        if l.val ≤ r.val then (idealMobius r : ℂ) * f l else 0 := by
      apply tsum_congr
      intro l
      simp_rw [← he]
      rw [← Finset.sum_mul, mobius_indicator]
      split_ifs <;> simp [f]
    _ = ∑ r ∈ idealDivisors b, ∑' l : NonzeroIdeal,
        if l.val ≤ r.val then (idealMobius r : ℂ) * f l else 0 := by
      apply Summable.tsum_finsetSum
      intro r _
      change Summable ({l : NonzeroIdeal | l.val ≤ r.val}.indicator
        (fun l => (idealMobius r : ℂ) * f l))
      exact (hf.mul_left (idealMobius r : ℂ)).indicator _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      let e := multiplesEquiv r
      change (∑' l : NonzeroIdeal, {l : NonzeroIdeal | l.val ≤ r.val}.indicator
        (fun l => (idealMobius r : ℂ) * f l) l) = _
      rw [← tsum_subtype]
      let g : {l : NonzeroIdeal // l.val ≤ r.val} → ℂ :=
        fun l => (idealMobius r : ℂ) * f l.val
      change (∑' x, g x) = _
      rw [← e.tsum_eq g, radialSum, ← tsum_mul_left]
      apply tsum_congr
      intro l
      change (idealMobius r : ℂ) * U ((q (idealMul (r,l)).val / Z) ^ 2) = _
      rw [norm_mul_ideals]
      congr 3
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring

open private factor_pairs_card from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

theorem idealDivisors_card (b : NonzeroIdeal) : (idealDivisors b).card = idealDivisorCount b := by
  let f : {p : NonzeroIdeal × NonzeroIdeal // idealMul p = b} → idealDivisors b :=
    fun p => ⟨p.val.1, (mem_idealDivisors b p.val.1).2 (by
      exact (congrArg Subtype.val p.property).symm.le.trans Ideal.mul_le_left)⟩
  let e := Equiv.ofBijective f (by
    constructor
    · intro a c hac
      have h₁ : a.val.1 = c.val.1 := congrArg Subtype.val hac
      have hm : a.val.1.val * a.val.2.val = c.val.1.val * c.val.2.val :=
        congrArg Subtype.val (a.property.trans c.property.symm)
      rw [← h₁] at hm
      have h₂ : a.val.2 = c.val.2 := Subtype.ext (mul_left_cancel₀ a.val.1.property hm)
      exact Subtype.ext (Prod.ext h₁ h₂)
    · intro r
      obtain ⟨l, hl⟩ := (multiplesEquiv r.val).surjective
        ⟨b, (mem_idealDivisors b r.val).1 r.property⟩
      exact ⟨⟨(r.val,l), congrArg Subtype.val hl⟩, Subtype.ext rfl⟩)
  calc
    _ = Nat.card (idealDivisors b) := by simp [Nat.card_eq_fintype_card]
    _ = Nat.card {p : NonzeroIdeal × NonzeroIdeal // idealMul p = b} := Nat.card_congr e.symm
    _ = _ := factor_pairs_card b

private theorem ideal_le_iff_valuation {I J : NonzeroIdeal} :
    I.val ≤ J.val ↔ ∀ P, idealValuation P J ≤ idealValuation P I := by
  simp only [valuation_count, ← Multiset.le_iff_count, ← Ideal.dvd_iff_le]
  exact dvd_iff_normalizedFactors_le_normalizedFactors J.property I.property

private theorem coprime_iff_valuation {I J : NonzeroIdeal} :
    SieveKernelSpec.Coprime I.val J.val ↔
      ∀ P, idealValuation P I = 0 ∨ idealValuation P J = 0 := by
  constructor
  · intro h P
    rw [SieveKernelSpec.Coprime] at h
    rw [valuation_count, valuation_count]
    by_contra! hn
    have hi := Multiset.count_pos.mpr (Multiset.count_ne_zero.mp hn.1)
    have hj := Multiset.count_pos.mpr (Multiset.count_ne_zero.mp hn.2)
    have hp := prime_of_normalized_factor P (Multiset.count_pos.mp hi)
    have hIp : I.val ≤ P := Ideal.dvd_iff_le.mp
      (dvd_of_mem_normalizedFactors (Multiset.count_pos.mp hi))
    have hJp : J.val ≤ P := Ideal.dvd_iff_le.mp
      (dvd_of_mem_normalizedFactors (Multiset.count_pos.mp hj))
    have he : (⊤ : Ideal Integer) ≤ P := h ▸ sup_le hIp hJp
    exact (Ideal.isPrime_of_prime hp).ne_top (top_unique he)
  · intro h
    unfold SieveKernelSpec.Coprime
    rw [Ideal.sup_eq_prod_inf_factors I.property J.property]
    have he : normalizedFactors I.val ∩ normalizedFactors J.val = 0 := by
      apply Multiset.ext.mpr
      intro P
      rw [Multiset.count_inter, Multiset.count_zero]
      rw [← valuation_count P I, ← valuation_count P J]
      rcases h P with hP | hP
      · rw [hP, zero_min]
      · rw [hP, min_zero]
    simp [he, Ideal.one_eq_top]

private theorem squarefree_factors {I J : NonzeroIdeal}
    (h : IsSquarefree (idealMul (I, J))) :
    IsSquarefree I ∧ IsSquarefree J ∧ SieveKernelSpec.Coprime I.val J.val := by
  have hs (P : Ideal Integer) := h P
  simp only [valuation_mul] at hs
  refine ⟨fun P => by have := hs P; omega, fun P => by have := hs P; omega, ?_⟩
  exact coprime_iff_valuation.mpr fun P => by have := hs P; omega

private theorem squarefree_mul_of_coprime {I J : NonzeroIdeal}
    (hI : IsSquarefree I) (hJ : IsSquarefree J) (h : SieveKernelSpec.Coprime I.val J.val) :
    IsSquarefree (idealMul (I, J)) := by
  intro P
  rw [valuation_mul]
  rcases coprime_iff_valuation.mp h P with hp | hp
  · simpa [hp] using hJ P
  · simpa [hp] using hI P

theorem squarefree_divisor {I J : NonzeroIdeal} (hI : IsSquarefree I)
    (h : I.val ≤ J.val) : IsSquarefree J :=
  fun P => (ideal_le_iff_valuation.mp h P).trans (hI P)

private theorem q_pos (I : NonzeroIdeal) : 0 < q I.val := by
  change (0 : ℝ) < (idealNorm I : ℝ)
  exact_mod_cast ZCount.ideal_norm_pos I

private theorem q_ge_one (I : NonzeroIdeal) : 1 ≤ q I.val := by
  change (1 : ℝ) ≤ (idealNorm I : ℝ)
  exact_mod_cast ZCount.ideal_norm_pos I

open private mobius_eq_factors from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private normCard normCard_prod from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

/-- The finite ideal divisor expansion of the Euler density multiplying a radial main term. -/
theorem eulerDensity_eq_divisor_sum (I : NonzeroIdeal) :
    eulerDensity I = ∑ r ∈ idealDivisors I, (idealMobius r : ℝ) / q r.val := by
  let s := (normalizedFactors I.val).toFinset
  have hp (t : Finset (Ideal Integer)) (ht : t ⊆ s) :
      ∀ P ∈ t.val, Prime P := fun P hP => prime_of_normalized_factor P
        (Multiset.mem_toFinset.mp (ht (by simpa only [Finset.mem_val] using hP)))
  let g (t : s.powerset) : NonzeroIdeal :=
    ⟨t.val.val.prod, t.val.val.prod_ne_zero_of_prime (hp _ (Finset.mem_powerset.mp t.property))⟩
  have hg (t : s.powerset) : normalizedFactors (g t).val = t.val.val :=
    normalizedFactors_prod_of_prime (hp _ (Finset.mem_powerset.mp t.property))
  have hinj : Function.Injective g := by
    intro t u h
    apply Subtype.ext
    apply Finset.val_injective
    rw [← hg, ← hg, h]
  have hμ (r : NonzeroIdeal) :
      idealMobius r = if (normalizedFactors r.val).Nodup then
        (-1 : ℤ) ^ (normalizedFactors r.val).card else 0 :=
    mobius_eq_factors r
  have himage : s.powerset.attach.image g =
      (idealDivisors I).filter (fun r => (normalizedFactors r.val).Nodup) := by
    ext r
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_filter, mem_idealDivisors]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨?_, by rw [hg]; exact t.val.nodup⟩
      apply Ideal.dvd_iff_le.mp
      rw [dvd_iff_normalizedFactors_le_normalizedFactors (g t).property I.property, hg]
      exact (Finset.val_le_iff.mpr (Finset.mem_powerset.mp t.property)).trans (Multiset.dedup_le _)
    · rintro ⟨hr, hn⟩
      have hsub := (dvd_iff_normalizedFactors_le_normalizedFactors r.property I.property).mp
        (Ideal.dvd_iff_le.mpr hr)
      let t : s.powerset := ⟨(normalizedFactors r.val).toFinset,
        Finset.mem_powerset.mpr (Multiset.toFinset_subset.mpr (Multiset.subset_of_le hsub))⟩
      exact ⟨t, ideal_from_factors ((hg t).trans (by
        change (normalizedFactors r.val).dedup = _
        exact hn.dedup))⟩
  have hq (t : s.powerset) : q (g t).val = ∏ P ∈ t.val, q P := by
    have he := normCard_prod t.val id fun P hP => (hp _ (Finset.mem_powerset.mp t.property) P hP).ne_zero
    rw [← Finset.prod_val] at he
    change (normCard (g t).val : ℝ) = ∏ P ∈ t.val, (normCard P : ℝ)
    exact_mod_cast he
  have hterm (t : s.powerset) :
      (idealMobius (g t) : ℝ) / q (g t).val = ∏ P ∈ t.val, -(q P)⁻¹ := by
    rw [hμ, hg, ite_eq_left t.val.nodup, hq]
    simp [Finset.prod_neg, Finset.prod_inv_distrib, div_eq_mul_inv]
  have hsum : (∑ r ∈ idealDivisors I, (idealMobius r : ℝ) / q r.val) =
      ∑ t ∈ s.powerset, ∏ P ∈ t, -(q P)⁻¹ := by
    rw [← Finset.sum_filter_add_sum_filter_not (idealDivisors I)
      (fun r => (normalizedFactors r.val).Nodup), ← himage,
      Finset.sum_image (fun a _ b _ h => hinj h)]
    have hz : (∑ r ∈ (idealDivisors I).filter (fun r => ¬(normalizedFactors r.val).Nodup),
        (idealMobius r : ℝ) / q r.val) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      simp [hμ, (Finset.mem_filter.mp hr).2]
    rw [hz, add_zero]
    simp_rw [hterm]
    exact Finset.sum_attach s.powerset (fun t => ∏ P ∈ t, -(q P)⁻¹)
  rw [hsum, eulerDensity, finprod_eq_prod_of_mulSupport_subset _
    (s := s) (by
      intro P hP
      apply Multiset.mem_toFinset.mpr
      by_contra hn
      apply hP
      dsimp only
      rw [valuation_count, Multiset.count_eq_zero_of_notMem hn]
      simp)]
  have hexp := Finset.prod_sub (fun _ : Ideal Integer => (1 : ℝ)) (fun P => (q P)⁻¹) s
  simp only [Finset.prod_const_one, mul_one] at hexp
  simp only [Finset.prod_neg]
  rw [← hexp]
  exact Finset.prod_congr rfl fun P hP => by
    rw [ite_eq_left (by rw [valuation_count]; exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hP))]

private theorem pairCharacter_mul_product {S : Set (Ideal Integer)} {moduli : Finset (Ideal Integer)}
    (hs : ValidExclusions moduli S) {b c : NonzeroIdeal}
    (hb : IsGood S b.val) (hc : IsGood S c.val) (i j : NonzeroIdeal) :
    pairCharacter b c (idealMul (i, j)) = pairCharacter b c i * pairCharacter b c j := by
  unfold pairCharacter
  rw [Eis.normalized_generator_mul i j _ rfl,
    quadratic_num_mul b (ideal_odd hs hb), quadratic_num_mul c (ideal_odd hs hc)]
  ring


theorem pairCharacter_mul : pairCharacter_mulStatement := by
  intro S moduli hs b c hb hc x y j hj
  have he : j = idealMul (x,y) := Subtype.ext hj
  subst j
  exact pairCharacter_mul_product hs hb hc x y

private theorem exists_squarefree_twist (a : SquarefreeIdeal) (e : NonzeroIdeal) :
    ∃ b : SquarefreeIdeal, ∀ P, idealValuation P b.val =
      (idealValuation P a.val + idealValuation P e) % 2 := by
  obtain ⟨b, hb⟩ := factor_of_valuations (idealMul (a.val,e))
    (fun P => (idealValuation P a.val + idealValuation P e) % 2)
    (fun P => by rw [valuation_mul]; exact Nat.mod_le _ _)
  refine ⟨⟨b, fun P => ?_⟩, hb⟩
  rw [hb]
  omega

theorem squarefreeTwist_valuation (e : NonzeroIdeal) (a : SquarefreeIdeal) (P : Ideal Integer) :
    idealValuation P (squarefreeTwist e a).val =
      (idealValuation P a.val + idealValuation P e) % 2 := by
  unfold squarefreeTwist
  rw [dite_eq_left (exists_squarefree_twist a e)]
  exact (exists_squarefree_twist a e).choose_spec P

theorem squarefreeTwist_val (e : NonzeroIdeal) (a : SquarefreeIdeal) :
    (squarefreeTwist e a).val.val = squarefreeProduct a.val e := by
  rw [← (Eis.prime_ideal_factorization (squarefreeTwist e a).val).2]
  unfold squarefreeProduct
  congr 1
  funext P
  rw [squarefreeTwist_valuation]

theorem squarefreeTwist_involutive (e : NonzeroIdeal) :
    Function.Involutive (squarefreeTwist e) := by
  intro a
  apply Subtype.ext
  apply ideal_ext_by_valuation
  intro P
  rw [squarefreeTwist_valuation, squarefreeTwist_valuation]
  have := a.property P
  omega

def squarefreeTwistEquiv (e : NonzeroIdeal) : SquarefreeIdeal ≃ SquarefreeIdeal :=
  (squarefreeTwist_involutive e).toPerm _

theorem mem_smallSquarefree (K : ℝ) (a : SquarefreeIdeal) :
    a ∈ smallSquarefree K ↔ q a.val.val ≤ K := by
  have h : {a : SquarefreeIdeal | q a.val.val ≤ K}.Finite :=
    (ZCount.ideals_up_to_finite K).preimage Subtype.val_injective.injOn
  rw [smallSquarefree, dite_eq_left h, Set.Finite.mem_toFinset]
  rfl

private theorem radialMain_div (U : ℝ → ℂ) (Z R : ℝ) :
    radialMain U (Z / R) = (R⁻¹ : ℝ) • radialMain U Z := by
  unfold radialMain
  rw [smul_smul]
  congr 1
  ring

private theorem radial_divisor_expansion (U : ℝ → ℂ) (Z : ℝ) (I : NonzeroIdeal) :
    (∑ r ∈ idealDivisors I, (idealMobius r : ℂ) * radialSum U (Z / q r.val)) =
      (eulerDensity I : ℂ) * radialMain U Z +
        ∑ r ∈ idealDivisors I, (idealMobius r : ℂ) * radialRemainder U (Z / q r.val) := by
  rw [eulerDensity_eq_divisor_sum]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [radialRemainder, mul_sub, radialMain_div, Complex.real_smul, Complex.ofReal_inv]
  ring

private theorem q_mem_idealFinset (X : ℝ) (I : NonzeroIdeal) :
    I ∈ idealFinset X ↔ q I.val ≤ X :=
  Set.Finite.mem_toFinset _

private theorem squarefree_cutoff_finsum (F : NonzeroIdeal → ℂ) (K : ℝ) :
    (∑ᶠ a : NonzeroIdeal, if IsSquarefree a ∧ q a.val ≤ K then F a else 0) =
      ∑ a ∈ smallSquarefree K, F a.val := by
  let T := (idealFinset K).filter IsSquarefree
  have hsup : Function.support (fun a : NonzeroIdeal =>
      if IsSquarefree a ∧ q a.val ≤ K then F a else 0) ⊆ (↑T : Set NonzeroIdeal) := by
    intro a ha
    by_cases h : IsSquarefree a ∧ q a.val ≤ K
    · exact Finset.mem_filter.mpr ⟨(q_mem_idealFinset K a).mpr h.2, h.1⟩
    · exact (ha (ite_eq_right h)).elim
  rw [finsum_eq_sum_of_support_subset _ hsup]
  calc
    _ = ∑ a ∈ T, F a := by
      apply Finset.sum_congr rfl
      intro a ha
      have hm := Finset.mem_filter.mp ha
      rw [ite_eq_left ⟨hm.2, (q_mem_idealFinset K a).mp hm.1⟩]
    _ = _ := by
      refine Finset.sum_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).2⟩)
        (fun a ha => (mem_smallSquarefree K _).mpr
          ((q_mem_idealFinset K a).mp (Finset.mem_filter.mp ha).1))
        (fun a _ b _ hab => congrArg Subtype.val hab) ?_ (fun _ _ => rfl)
      intro a ha
      exact ⟨a.val, Finset.mem_filter.mpr
        ⟨(q_mem_idealFinset K a.val).mpr ((mem_smallSquarefree K a).mp ha), a.property⟩,
        Subtype.ext rfl⟩

private theorem radial_argument (U : ℝ) (hU : 0 < U) (a l : NonzeroIdeal) :
    (q l.val / Real.sqrt (U / q a.val)) ^ 2 = q a.val * q l.val ^ 2 / U := by
  rw [div_pow, Real.sq_sqrt (div_nonneg hU.le (q_pos a).le)]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

private theorem direct_square_sum (hRadial : radialSumStatement)
    (W : ℝ → ℝ) (hW : IsWeight W) (M : ℝ) (hM : 0 < M) (a I : NonzeroIdeal) :
    (∑ᶠ l : NonzeroIdeal, if SieveKernelSpec.Coprime l.val I.val then
      (W (q a.val * q l.val ^ 2 / M) : ℂ) else 0) =
      (eulerDensity I : ℂ) * radialMain (fun x => (W x : ℂ)) (Real.sqrt (M / q a.val)) +
        ∑ r ∈ idealDivisors I, (idealMobius r : ℂ) *
          radialRemainder (fun x => (W x : ℂ)) (Real.sqrt (M / q a.val) / q r.val) := by
  let f : NonzeroIdeal → ℂ := fun l => if SieveKernelSpec.Coprime l.val I.val then
    (W (q a.val * q l.val ^ 2 / M) : ℂ) else 0
  have hsup : f.support ⊆ (↑(idealFinset (Real.sqrt (3 * M / q a.val))) : Set NonzeroIdeal) := by
    intro l hl
    apply (q_mem_idealFinset _ _).mpr
    have hw : W (q a.val * q l.val ^ 2 / M) ≠ 0 := by
      intro h
      exact hl (by simp [f, h])
    have hu := (hW.2.1 hw).2
    have hh : q l.val ^ 2 ≤ 3 * M / q a.val := by
      rw [le_div_iff₀ (q_pos a)]
      simpa only [mul_comm (q l.val ^ 2)] using (div_le_iff₀ hM).mp hu
    simpa only [Real.sqrt_sq (q_pos l).le] using Real.sqrt_le_sqrt hh
  change (∑ᶠ l, f l) = _
  rw [← tsum_eq_finsum (L := SummationFilter.unconditional NonzeroIdeal)
    ((idealFinset _).finite_toSet.subset hsup)]
  dsimp only [f]
  simp_rw [← radial_argument M hM a]
  rw [coprime_radial_sum (fun x => (W x : ℂ)) _ I
    ((hRadial W hW _ (Or.inl rfl)).1 _ (Real.sqrt_pos.2 (div_pos hM (q_pos a)))),
    radial_divisor_expansion]

private def directError (W : ℝ → ℝ) (M K : ℝ) (d b c : NonzeroIdeal) : ℂ :=
  ∑ a ∈ smallSquarefree K, if SieveKernelSpec.Coprime a.val.val d.val then
    pairCharacter b c a.val * ∑ r ∈ idealDivisors (idealMul (idealMul (b,c),d)),
      (idealMobius r : ℂ) * radialRemainder (fun x => (W x : ℂ))
        (Real.sqrt (M / q a.val.val) / q r.val)
  else 0

private theorem removedKernel_main_add_error
    (hRemoved : removedKernelStatement) (hRadial : radialSumStatement)
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} (hs : ValidExclusions moduli S)
    {M N : ℝ} (hN : 1 ≤ N) (hNM : N ≤ M) {W : ℝ → ℝ} (hW : IsWeight W)
    {n₁ n₂ : Band S N} {d b c : NonzeroIdeal} (hp : ColumnPair n₁ n₂ d b c) :
    removedKernel W M (squarefreeCutoff M N) d b c =
      (∑ a ∈ smallSquarefree (squarefreeCutoff M N),
        pairCharacter b c a.val *
          (directCoefficient d (idealMul (idealMul (b,c),d)) a.val : ℂ) *
          radialMain (fun x => (W x : ℂ)) (Real.sqrt (M / q a.val.val))) +
      directError W M (squarefreeCutoff M N) d b c := by
  let K := squarefreeCutoff M N
  let I := idealMul (idealMul (b,c),d)
  let F : NonzeroIdeal → ℂ := fun a =>
    if SieveKernelSpec.Coprime a.val d.val then pairCharacter b c a *
      (∑ᶠ l : NonzeroIdeal, if SieveKernelSpec.Coprime l.val I.val then
        (W (q a.val * q l.val ^ 2 / M) : ℂ) else 0) else 0
  have h := hRemoved moduli S hs M N hN hNM W hW n₁ n₂ d b c hp
  dsimp only at h
  have he : (∑ᶠ a : NonzeroIdeal, if IsSquarefree a ∧ q a.val ≤ K ∧
      SieveKernelSpec.Coprime a.val d.val then pairCharacter b c a *
        (∑ᶠ l : NonzeroIdeal, if SieveKernelSpec.Coprime l.val I.val then
          (W (q a.val * q l.val ^ 2 / M) : ℂ) else 0) else 0) =
      ∑ᶠ a : NonzeroIdeal, if IsSquarefree a ∧ q a.val ≤ K then F a else 0 := by
    apply finsum_congr
    intro a
    by_cases ha : IsSquarefree a <;> by_cases hb : q a.val ≤ K <;>
      by_cases hc : SieveKernelSpec.Coprime a.val d.val <;> simp [F, ha, hb, hc]
  refine h.trans (he.trans ?_)
  change _ = (∑ a ∈ smallSquarefree K, _) + directError W M K d b c
  rw [squarefree_cutoff_finsum, directError, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : SieveKernelSpec.Coprime a.val.val d.val
  · rw [show F a.val = _ from ite_eq_left ha, directCoefficient, ite_eq_left ha,
      direct_square_sum hRadial W hW M (by linarith) a.val I, ite_eq_left ha]
    ring
  · simp [F, directCoefficient, ha]

private def dualSquareRow (W : ℝ → ℝ) (M : ℝ) (b c e : NonzeroIdeal)
    (a : {a : NonzeroIdeal // IsSquarefree a}) : ℂ :=
  pairCharacter b c a.val *
    ∑ r ∈ idealDivisors (idealMul (b,c)), (idealMobius r : ℂ) *
      radialSum (dualWeight W) (Real.sqrt (dualScale M b c e / q a.val.val) / q r.val)

private theorem dualSquareRow_sum (hRadial : radialSumStatement)
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} (hs : ValidExclusions moduli S)
    {M : ℝ} (hM : 0 < M) {W : ℝ → ℝ} (hW : IsWeight W)
    {b c : NonzeroIdeal} (hb : IsGood S b.val) (hc : IsGood S c.val) (e : NonzeroIdeal)
    (h : Summable fun j : NonzeroIdeal => pairCharacter b c j *
      dualWeight W (M * q j.val / (q b.val * q c.val * q e.val))) :
    (∑' j : NonzeroIdeal, pairCharacter b c j *
      dualWeight W (M * q j.val / (q b.val * q c.val * q e.val))) =
      (∑' a, dualSquareRow W M b c e a) ∧ Summable (dualSquareRow W M b c e) := by
  let U := dualScale M b c e
  have hU : 0 < U := div_pos (mul_pos (mul_pos (q_pos b) (q_pos c)) (q_pos e)) hM
  have hArg (j : NonzeroIdeal) :
      M * q j.val / (q b.val * q c.val * q e.val) = U⁻¹ * q j.val := by
    dsimp [U, dualScale]
    rw [inv_div]
    ring
  simp_rw [hArg] at h ⊢
  obtain ⟨heq, hsum⟩ := dual_frequency_square_sum_and_summable hs hb hc (dualWeight W) U⁻¹ h
  have hRow (a : {a : NonzeroIdeal // IsSquarefree a}) :
      (pairCharacter b c a.val *
        ∑' l : NonzeroIdeal, if Coprime l.val (b.val * c.val) then
          dualWeight W (U⁻¹ * (q a.val.val * q l.val ^ 2)) else 0) =
        dualSquareRow W M b c e a := by
    unfold dualSquareRow
    congr 1
    have ha (l : NonzeroIdeal) : U⁻¹ * (q a.val.val * q l.val ^ 2) =
        (q l.val / Real.sqrt (U / q a.val.val)) ^ 2 := by
      rw [radial_argument U hU a.val l]
      ring
    simp_rw [ha]
    exact coprime_radial_sum (dualWeight W) _ (idealMul (b,c))
      ((hRadial W hW _ (Or.inr rfl)).1 _ (Real.sqrt_pos.2 (div_pos hU (q_pos a.val))))
  exact ⟨heq.trans (tsum_congr hRow), hsum.congr hRow⟩

private theorem dualKernel_square_rows (hRadial : radialSumStatement)
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} (hs : ValidExclusions moduli S)
    {M : ℝ} (hM : 0 < M) {W : ℝ → ℝ} (hW : IsWeight W)
    {d b c : NonzeroIdeal} (hb : IsGood S b.val) (hc : IsGood S c.val)
    (h : ∀ e ∈ idealDivisors d, Summable fun j : NonzeroIdeal => pairCharacter b c j *
      dualWeight W (M * q j.val / (q b.val * q c.val * q e.val))) :
    dualKernel W M d b c =
      ∑ e ∈ idealDivisors d, dualWeightFactor M b c e * ∑' a, dualSquareRow W M b c e a := by
  let f : NonzeroIdeal → ℂ := fun e => if d.val ≤ e.val then
      ((idealMobius e : ℂ) * pairCharacter b c e / (q e.val : ℂ)) *
        (∑' j : NonzeroIdeal, pairCharacter b c j *
          dualWeight W (M * q j.val / (q b.val * q c.val * q e.val))) else 0
  have hf : f.support ⊆ (↑(idealDivisors d) : Set NonzeroIdeal) := by
    intro e he
    by_contra hn
    exact he (ite_eq_right (fun hd => hn ((mem_idealDivisors d e).mpr hd)))
  change (M / Real.sqrt (q b.val * q c.val) : ℝ) • (∑ᶠ e, f e) = _
  rw [finsum_eq_sum_of_support_subset f hf, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [show f e = _ from ite_eq_left ((mem_idealDivisors d e).mp he),
    (dualSquareRow_sum hRadial hs hM hW hb hc e (h e he)).1, dualWeightFactor,
    Complex.real_smul, mul_assoc]

private def retainedDualError (W : ℝ → ℝ) (M K : ℝ) (d b c : NonzeroIdeal) : ℂ :=
  ∑ e ∈ idealDivisors d, dualWeightFactor M b c e *
    ∑ a' ∈ smallSquarefree K, let a := squarefreeTwist e a'
      pairCharacter b c a.val *
        ∑ r ∈ idealDivisors (idealMul (b,c)), (idealMobius r : ℂ) *
          radialRemainder (dualWeight W) (Real.sqrt (dualScale M b c e / q a.val.val) / q r.val)

private def unretainedDual (W : ℝ → ℝ) (M K : ℝ) (d b c : NonzeroIdeal) : ℂ :=
  ∑ e ∈ idealDivisors d, dualWeightFactor M b c e *
    ∑' a' : {a' : {a : NonzeroIdeal // IsSquarefree a} // a' ∉ smallSquarefree K},
      dualSquareRow W M b c e (squarefreeTwist e a'.val)

private def retainedDualMain (W : ℝ → ℝ) (M K : ℝ) (d b c : NonzeroIdeal) : ℂ :=
  ∑ e ∈ idealDivisors d, dualWeightFactor M b c e *
    ∑ a' ∈ smallSquarefree K, let a := squarefreeTwist e a'
      pairCharacter b c a.val * (eulerDensity (idealMul (b,c)) : ℂ) *
        radialMain (dualWeight W) (Real.sqrt (dualScale M b c e / q a.val.val))

set_option maxHeartbeats 800000 in
private theorem dualKernel_main_error_tail (hRadial : radialSumStatement)
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} (hs : ValidExclusions moduli S)
    {M : ℝ} (hM : 0 < M) {W : ℝ → ℝ} (hW : IsWeight W) (K : ℝ)
    {d b c : NonzeroIdeal} (hb : IsGood S b.val) (hc : IsGood S c.val)
    (h : ∀ e ∈ idealDivisors d, Summable fun j : NonzeroIdeal => pairCharacter b c j *
      dualWeight W (M * q j.val / (q b.val * q c.val * q e.val))) :
    dualKernel W M d b c = retainedDualMain W M K d b c +
      retainedDualError W M K d b c + unretainedDual W M K d b c := by
  rw [dualKernel_square_rows hRadial hs hM hW hb hc h,
    retainedDualMain, retainedDualError, unretainedDual]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  let g := dualSquareRow W M b c e
  let F := fun a => g (squarefreeTwist e a)
  have hg := (dualSquareRow_sum hRadial hs hM hW hb hc e (h e he)).2
  have hF : Summable F := (squarefreeTwistEquiv e).summable_iff.mpr hg
  have hp : (∑' a, g a) =
      (∑ a ∈ smallSquarefree K, F a) + ∑' a : {a // a ∉ smallSquarefree K}, F a.val :=
    (((squarefreeTwistEquiv e).tsum_eq g).symm).trans
      (hF.sum_add_tsum_subtype_compl (smallSquarefree K)).symm
  change _ * (∑' a, g a) = _
  rw [hp]
  rw [mul_add]
  apply congrArg (fun z : ℂ => z + dualWeightFactor M b c e *
    (∑' a : {a // a ∉ smallSquarefree K}, F a.val))
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply congrArg (fun z : ℂ => dualWeightFactor M b c e * z)
  apply Finset.sum_congr rfl
  intro a' _
  dsimp only [F, g, dualSquareRow]
  rw [radial_divisor_expansion, mul_add, mul_assoc]


private theorem squarefree_finsum_eq_sum (K : ℝ) (F : SquarefreeIdeal → ℂ) :
    (∑ᶠ a, if q a.val.val ≤ K then F a else 0) = ∑ a ∈ smallSquarefree K, F a := by
  rw [finsum_eq_sum_of_support_subset _ (s := smallSquarefree K)]
  · exact Finset.sum_congr rfl (fun a ha => ite_eq_left ((mem_smallSquarefree K a).mp ha))
  · intro a ha
    by_contra hn
    exact ha (ite_eq_right fun hx => hn ((mem_smallSquarefree K a).mpr hx))

private theorem retainedDualMain_eq
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} (hs : ValidExclusions moduli S)
    {M N : ℝ} (hM : 0 < M) {W : ℝ → ℝ} (hW : IsWeight W)
    {n₁ n₂ : Band S N} {d b c : NonzeroIdeal} (hp : ColumnPair n₁ n₂ d b c) (K : ℝ) :
    retainedDualMain W M K d b c =
      ∑ a ∈ smallSquarefree K,
        pairCharacter b c a.val *
          (directCoefficient d (idealMul (idealMul (b,c),d)) a.val : ℂ) *
          radialMain (fun x => (W x : ℂ)) (Real.sqrt (M / q a.val.val)) := by
  have heq := ZSieveKernel.retainedMain_eq_removedMain moduli S hs M N hM W hW
    n₁ n₂ d b c (idealMul (b,c)) (idealMul (idealMul (b,c),d)) hp rfl rfl K
  dsimp only at heq
  rw [squarefree_finsum_eq_sum] at heq
  rw [← heq, retainedDualMain]
  rw [finsum_eq_sum_of_support_subset _ (s := idealDivisors d)]
  · apply Finset.sum_congr rfl
    intro e he
    rw [ite_eq_left ((mem_idealDivisors d e).mp he)]
    rw [← finsum_comp_equiv (squarefreeTwistEquiv e)]
    simp only [show ∀ a : SquarefreeIdeal, (squarefreeTwistEquiv e) a = squarefreeTwist e a
      from fun _ => rfl, ← squarefreeTwist_val,
      show ∀ a, squarefreeTwist e (squarefreeTwist e a) = a from squarefreeTwist_involutive e]
    rw [squarefree_finsum_eq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [dualScale, dualWeightFactor]
    rw [show q b.val * q c.val * q e.val / M / q (squarefreeTwist e a).val.val =
      q b.val * q c.val * q e.val / (M * q (squarefreeTwist e a).val.val) by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring]
    ring
  · intro e he
    by_contra hn
    exact he (ite_eq_right fun hx => hn ((mem_idealDivisors d e).mpr hx))

theorem retainedKernel_errors
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} (hs : ValidExclusions moduli S)
    {M N : ℝ} (hN : 1 ≤ N) (hNM : N ≤ M) {W : ℝ → ℝ} (hW : IsWeight W)
    {n₁ n₂ : Band S N} {d b c : NonzeroIdeal} (hp : ColumnPair n₁ n₂ d b c) :
    retainedPairKernel W M N n₁ n₂ =
      retainedDualError W M (squarefreeCutoff M N) d b c -
      directError W M (squarefreeCutoff M N) d b c +
      unretainedDual W M (squarefreeCutoff M N) d b c := by
  have hb : IsGood S b.val :=
    divisor_good (hp.1 ▸ Ideal.mul_le_right) n₁.property.1
  have hc : IsGood S c.val :=
    divisor_good (hp.2.1 ▸ Ideal.mul_le_right) n₂.property.1
  have hseries := (ZSieveKernel.poissonKernel moduli S hs M N (hN.trans hNM) hN W hW n₁ n₂ d b c hp).1
  have hseries' : ∀ e ∈ idealDivisors d, Summable fun j : NonzeroIdeal =>
      pairCharacter b c j * dualWeight W (M * q j.val / (q b.val * q c.val * q e.val)) :=
    fun e he => hseries e ((mem_idealDivisors d e).mp he)
  rw [retained_kernel_formula hs hN hNM hW hp,
    dualKernel_main_error_tail ZSieveKernel.radialSum hs (by linarith) hW _ hb hc hseries',
    removedKernel_main_add_error ZSieveKernel.removedKernel ZSieveKernel.radialSum hs hN hNM hW hp,
    retainedDualMain_eq hs (by linarith) hW hp]
  ring

private theorem mobius_mul_coprime_squarefree {I J : NonzeroIdeal}
    (hI : IsSquarefree I) (hJ : IsSquarefree J) (h : SieveKernelSpec.Coprime I.val J.val) :
    idealMobius (idealMul (I,J)) = idealMobius I * idealMobius J := by
  have hnd (K : NonzeroIdeal) (hK : IsSquarefree K) : (normalizedFactors K.val).Nodup :=
    Multiset.nodup_iff_count_le_one.mpr fun P => (valuation_count P K).symm ▸ hK P
  rw [mobius_eq_factors (idealMul (I,J)), mobius_eq_factors I, mobius_eq_factors J,
    ite_eq_left (hnd _ (squarefree_mul_of_coprime hI hJ h)),
    ite_eq_left (hnd I hI), ite_eq_left (hnd J hJ), ideal_factors_mul, Multiset.card_add, pow_add]

/-- For coprime factors, their divisor sets are independent. -/
private theorem sum_divisors_mul {G : Type*} [AddCommMonoid G] {I J : NonzeroIdeal}
    (h : SieveKernelSpec.Coprime I.val J.val) (F : NonzeroIdeal → G) :
    (∑ r ∈ idealDivisors (idealMul (I,J)), F r) =
      ∑ i ∈ idealDivisors I, ∑ j ∈ idealDivisors J, F (idealMul (i,j)) := by
  let L := idealDivisors I ×ˢ idealDivisors J
  have himage : L.image idealMul = idealDivisors (idealMul (I,J)) := by
    ext r
    simp only [L, Finset.mem_image, Finset.mem_product, mem_idealDivisors]
    constructor
    · rintro ⟨⟨i,j⟩, ⟨hi,hj⟩, rfl⟩
      exact Ideal.mul_mono hi hj
    · intro hr
      have hr' := ideal_le_iff_valuation.mp hr
      simp only [valuation_mul] at hr'
      obtain ⟨i, hi⟩ := factor_of_valuations I (fun P =>
        min (idealValuation P r) (idealValuation P I)) (fun _ => min_le_right ..)
      obtain ⟨j, hj⟩ := factor_of_valuations J (fun P =>
        min (idealValuation P r) (idealValuation P J)) (fun _ => min_le_right ..)
      refine ⟨(i,j), ⟨ideal_le_iff_valuation.mpr (fun P => (hi P).trans_le (min_le_right ..)),
        ideal_le_iff_valuation.mpr (fun P => (hj P).trans_le (min_le_right ..))⟩, ?_⟩
      apply ideal_ext_by_valuation
      intro P
      rw [valuation_mul, hi, hj]
      rcases coprime_iff_valuation.mp h P with hP | hP <;> have := hr' P <;> omega
  have hinj : Set.InjOn idealMul (↑L : Set (NonzeroIdeal × NonzeroIdeal)) := by
    intro u hu v hv huv
    have hlu : u.1 ∈ idealDivisors I ∧ u.2 ∈ idealDivisors J := Finset.mem_product.mp hu
    have hlv : v.1 ∈ idealDivisors I ∧ v.2 ∈ idealDivisors J := Finset.mem_product.mp hv
    have h1 (P : Ideal Integer) :
        idealValuation P u.1 + idealValuation P u.2 = idealValuation P v.1 + idealValuation P v.2 :=
      (valuation_mul P u.1 u.2).symm.trans ((congrArg (idealValuation P) huv).trans (valuation_mul P _ _))
    have hu₁ := ideal_le_iff_valuation.mp ((mem_idealDivisors _ _).mp hlu.1)
    have hu₂ := ideal_le_iff_valuation.mp ((mem_idealDivisors _ _).mp hlu.2)
    have hv₁ := ideal_le_iff_valuation.mp ((mem_idealDivisors _ _).mp hlv.1)
    have hv₂ := ideal_le_iff_valuation.mp ((mem_idealDivisors _ _).mp hlv.2)
    apply Prod.ext <;> apply ideal_ext_by_valuation <;> intro P <;>
      rcases coprime_iff_valuation.mp h P with hP | hP <;>
        have := h1 P <;> have := hu₁ P <;> have := hu₂ P <;>
        have := hv₁ P <;> have := hv₂ P <;> omega
  rw [← himage, Finset.sum_image hinj]
  exact Finset.sum_product _ _ _

/-- The sum over the Möbius inclusion divisor has a product form
on coprime squarefree column factors. -/
theorem sum_mobius_divisors_mul {I J : NonzeroIdeal} (hI : IsSquarefree I) (hJ : IsSquarefree J)
    (h : SieveKernelSpec.Coprime I.val J.val) (F : ℝ → ℂ) :
    (∑ r ∈ idealDivisors (idealMul (I,J)), (idealMobius r : ℂ) * F (q r.val)) =
      ∑ i ∈ idealDivisors I, ∑ j ∈ idealDivisors J,
        (idealMobius i : ℂ) * (idealMobius j : ℂ) * F (q i.val * q j.val) := by
  rw [sum_divisors_mul h]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hi' := (mem_idealDivisors _ _).mp hi
  have hj' := (mem_idealDivisors _ _).mp hj
  have hc : SieveKernelSpec.Coprime i.val j.val :=
    top_unique (h ▸ sup_le_sup hi' hj')
  rw [mobius_mul_coprime_squarefree (squarefree_divisor hI hi') (squarefree_divisor hJ hj') hc,
    Int.cast_mul, norm_mul_ideals]


theorem sum_coprime_columns {ι : Type*} (cols : Finset ι) (b : ι → NonzeroIdeal)
    (F : ι → ι → ℂ) :
    (∑ i ∈ cols, ∑ j ∈ cols, if SieveKernelSpec.Coprime (b i).val (b j).val then F i j else 0) =
      ∑ u ∈ cols.biUnion (fun i => idealDivisors (b i)), (idealMobius u : ℂ) *
        ∑ i ∈ cols.filter (fun i => (b i).val ≤ u.val),
          ∑ j ∈ cols.filter (fun j => (b j).val ≤ u.val), F i j := by
  let ds := cols.biUnion (fun i => idealDivisors (b i))
  let H := fun (u : NonzeroIdeal) i j => if (b i).val ≤ u.val ∧ (b j).val ≤ u.val then
    (idealMobius u : ℂ) * F i j else 0
  have hpair (i j : ι) (hi : i ∈ cols) :
      (if SieveKernelSpec.Coprime (b i).val (b j).val then F i j else 0) =
        ∑ u ∈ ds, H u i j := by
    have hm := congrArg (fun x : ℂ => x * F i j) (mobius_indicator (b i) (b j))
    rw [Finset.sum_mul] at hm
    calc
      _ = ∑ u ∈ idealDivisors (b i), H u i j := by
        have hswap : SieveKernelSpec.Coprime (b i).val (b j).val ↔
            SieveKernelSpec.Coprime (b j).val (b i).val := by
          simp only [SieveKernelSpec.Coprime, sup_comm]
        refine (show _ = (if SieveKernelSpec.Coprime (b j).val (b i).val then (1 : ℂ) else 0) *
          F i j by rw [hswap]; split_ifs <;> simp).trans (hm.symm.trans ?_)
        apply Finset.sum_congr rfl
        intro u hu
        simp only [H, (mem_idealDivisors _ _).mp hu, true_and, ite_mul, zero_mul]
      _ = _ := by
        apply Finset.sum_subset
        · intro u hu
          exact Finset.mem_biUnion.mpr ⟨i, hi, hu⟩
        · intro u _ h
          have hh : ¬(b i).val ≤ u.val := fun hh => h ((mem_idealDivisors _ _).mpr hh)
          exact ite_eq_right (fun h => hh h.1)
  have hsum (u : NonzeroIdeal) :
      (∑ i ∈ cols, ∑ j ∈ cols, H u i j) =
      (idealMobius u : ℂ) * ∑ i ∈ cols.filter (fun i => (b i).val ≤ u.val),
        ∑ j ∈ cols.filter (fun j => (b j).val ≤ u.val), F i j := by
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hu : (b i).val ≤ u.val
    · rw [ite_eq_left hu, Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hj' : (b j).val ≤ u.val
      · simp only [H, hu, hj', and_self, ite_true]
      · simp only [H, hj', and_false, ite_false, mul_zero]
    · rw [ite_eq_right hu]
      exact Finset.sum_eq_zero (fun j _ => ite_eq_right (fun h => hu h.1))
  calc
    _ = ∑ i ∈ cols, ∑ j ∈ cols, ∑ u ∈ ds, H u i j := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_congr rfl fun j _ => hpair i j hi
    _ = ∑ u ∈ ds, ∑ i ∈ cols, ∑ j ∈ cols, H u i j := by
      calc
        _ = ∑ i ∈ cols, ∑ u ∈ ds, ∑ j ∈ cols, H u i j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun u _ => hsum u


theorem idealMul_residual {d I : NonzeroIdeal} (h : I.val ≤ d.val) :
    idealMul (d, SieveStepExpansionSpec.residual d I) = I := by
  obtain ⟨b, hb⟩ := (multiplesEquiv d).surjective ⟨I,h⟩
  have he : ∃ b : NonzeroIdeal, d.val * b.val = I.val :=
    ⟨b, congrArg (fun x : {l : NonzeroIdeal // l.val ≤ d.val} => x.val.val) hb⟩
  apply Subtype.ext
  unfold SieveStepExpansionSpec.residual
  rw [dite_eq_left he]
  exact he.choose_spec

theorem residual_mul (d b I : NonzeroIdeal) (h : I.val = d.val * b.val) :
    SieveStepExpansionSpec.residual d I = b := by
  apply Subtype.ext
  apply mul_left_cancel₀ d.property
  exact (congrArg Subtype.val (idealMul_residual (d := d) (I := I)
    (h ▸ Ideal.mul_le_left))).trans h

private theorem residual_gcd_coprime (I J : NonzeroIdeal) :
    SieveKernelSpec.Coprime (SieveStepExpansionSpec.residual (gcdIdeal I J) I).val (SieveStepExpansionSpec.residual (gcdIdeal I J) J).val := by
  let d := gcdIdeal I J
  have hi := congrArg Subtype.val (idealMul_residual (d := d) (I := I) le_sup_left)
  have hj := congrArg Subtype.val (idealMul_residual (d := d) (I := J) le_sup_right)
  unfold SieveKernelSpec.Coprime
  apply mul_left_cancel₀ d.property
  rw [Ideal.mul_sup]
  change (d.val * (SieveStepExpansionSpec.residual d I).val) ⊔ (d.val * (SieveStepExpansionSpec.residual d J).val) = d.val * ⊤
  rw [show d.val * (SieveStepExpansionSpec.residual d I).val = I.val from hi,
    show d.val * (SieveStepExpansionSpec.residual d J).val = J.val from hj, Ideal.mul_top]
  rfl

private theorem gcd_eq_iff_residual_coprime {d I J : NonzeroIdeal}
    (hi : I.val ≤ d.val) (hj : J.val ≤ d.val) :
    gcdIdeal I J = d ↔ SieveKernelSpec.Coprime (SieveStepExpansionSpec.residual d I).val (SieveStepExpansionSpec.residual d J).val := by
  constructor
  · intro h
    simpa only [h] using residual_gcd_coprime I J
  · intro h
    have hi' := congrArg Subtype.val (idealMul_residual hi)
    have hj' := congrArg Subtype.val (idealMul_residual hj)
    apply Subtype.ext
    change I.val ⊔ J.val = d.val
    rw [← hi', ← hj']
    change d.val * (SieveStepExpansionSpec.residual d I).val ⊔ d.val * (SieveStepExpansionSpec.residual d J).val = _
    rw [← Ideal.mul_sup, h, Ideal.mul_top]

private theorem columnPair_gcd {S : Set (Ideal Integer)} {N : ℝ}
    {i j : Band S N} (hij : i ≠ j)
    (hr : QuadraticSpec.residue 4 (normalizedGenerator i.val) =
      QuadraticSpec.residue 4 (normalizedGenerator j.val)) :
    let d := gcdIdeal i.val j.val
    ColumnPair i j d (SieveStepExpansionSpec.residual d i.val) (SieveStepExpansionSpec.residual d j.val) := by
  let d := gcdIdeal i.val j.val
  have hi := (congrArg Subtype.val (idealMul_residual (d := d) (I := i.val) le_sup_left)).symm
  have hj := (congrArg Subtype.val (idealMul_residual (d := d) (I := j.val) le_sup_right)).symm
  refine ⟨hi, hj, residual_gcd_coprime i.val j.val, ?_, hr⟩
  intro h
  apply hij
  apply Subtype.ext
  apply Subtype.ext
  exact hi.trans ((congrArg (fun b : NonzeroIdeal => d.val * b.val) h).trans hj.symm)

open private norm_eq norm_one_iff_unit from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private normCard_one norm_of_generator from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

private theorem q_eq_one_iff (I : NonzeroIdeal) : q I.val = 1 ↔ I.val = ⊤ := by
  constructor
  · intro h
    let x := normalizedGenerator I
    have hx : principal x = I.val := (Eis.normalized_generator_spec I).1.1
    have hn := norm_of_generator I hx
    change q I.val = ‖embedding x‖ ^ 2 at hn
    rw [h, ← normSquared, norm_eq] at hn
    exact hx.symm.trans (Ideal.span_singleton_eq_top.mpr
      ((norm_one_iff_unit x).mp (by exact_mod_cast hn.symm)))
  · intro h
    change (normCard I.val : ℝ) = 1
    rw [h, ← Ideal.one_eq_top, normCard_one, Nat.cast_one]

private theorem two_le_q_of_ne_top (I : NonzeroIdeal) (h : I.val ≠ ⊤) :
    2 ≤ q I.val := by
  have h1 : idealNorm I ≠ 1 := fun he => h ((q_eq_one_iff I).mp (by
    change (idealNorm I : ℝ) = 1
    exact_mod_cast he))
  have hp := ZCount.ideal_norm_pos I
  change (2 : ℝ) ≤ (idealNorm I : ℝ)
  exact_mod_cast (show 2 ≤ idealNorm I by omega)

private theorem residual_ne_top {S : Set (Ideal Integer)} {N : ℝ} {i j : Band S N}
    {d : NonzeroIdeal} (hi : i.val.val ≤ d.val) (hj : j.val.val ≤ d.val) (hne : i ≠ j) :
    (SieveStepExpansionSpec.residual d i.val).val ≠ ⊤ := by
  intro hb
  have hi' : d.val * (SieveStepExpansionSpec.residual d i.val).val = i.val.val :=
    congrArg Subtype.val (idealMul_residual hi)
  have hj' : d.val * (SieveStepExpansionSpec.residual d j.val).val = j.val.val :=
    congrArg Subtype.val (idealMul_residual hj)
  rw [hb, Ideal.mul_top] at hi'
  have hNi : N ≤ q i.val.val := i.property.2.2.1
  have hNj : q j.val.val < 2 * N := j.property.2.2.2
  have hmul : q d.val * q (SieveStepExpansionSpec.residual d j.val).val = q j.val.val :=
    (norm_mul_ideals d _).symm.trans (congrArg q hj')
  by_cases hc : (SieveStepExpansionSpec.residual d j.val).val = ⊤
  · rw [hc, Ideal.mul_top] at hj'
    exact hne (Subtype.ext (Subtype.ext (hi'.symm.trans hj')))
  · have hmin := two_le_q_of_ne_top _ hc
    have hq : N ≤ q d.val := by simpa only [hi'] using hNi
    have hl := mul_le_mul hq hmin (by norm_num : (0 : ℝ) ≤ 2) (q_pos d).le
    linarith

/-- Regroup by the common gcd, keeping the column restrictions independent
until the remaining coprimality indicator is expanded. -/
theorem sum_by_column_gcd {S : Set (Ideal Integer)} {N : ℝ}
    (cols : Finset (Band S N)) (F : NonzeroIdeal → Band S N → Band S N → ℂ) :
    (∑ i ∈ cols, ∑ j ∈ cols, if i ≠ j then F (gcdIdeal i.val j.val) i j else 0) =
      ∑ d ∈ columnGcdDivisors cols, ∑ i ∈ columnsWithResidual cols d,
        ∑ j ∈ columnsWithResidual cols d,
          if SieveKernelSpec.Coprime (SieveStepExpansionSpec.residual d i.val).val (SieveStepExpansionSpec.residual d j.val).val
            then F d i j else 0 := by
  let D := columnGcdDivisors cols
  let p := fun (d : NonzeroIdeal) (i : Band S N) => i.val.val ≤ d.val ∧ (SieveStepExpansionSpec.residual d i.val).val ≠ ⊤
  let H := fun (d : NonzeroIdeal) (i j : Band S N) =>
    if p d i ∧ p d j ∧ SieveKernelSpec.Coprime (SieveStepExpansionSpec.residual d i.val).val (SieveStepExpansionSpec.residual d j.val).val then
      F d i j else 0
  have hpart (i j : Band S N) (hi : i ∈ cols) :
      (∑ d ∈ D, H d i j) = if i ≠ j then F (gcdIdeal i.val j.val) i j else 0 := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_right (not_not.mpr rfl)]
      apply Finset.sum_eq_zero
      intro d _
      unfold H
      apply ite_eq_right
      intro hh
      exact hh.1.2 (by simpa only [SieveKernelSpec.Coprime, sup_idem] using hh.2.2)
    · rw [ite_eq_left hij]
      let d := gcdIdeal i.val j.val
      have hdi : i.val.val ≤ d.val := le_sup_left
      have hdj : j.val.val ≤ d.val := le_sup_right
      have hdD : d ∈ D :=
        Finset.mem_biUnion.mpr ⟨i, hi, (mem_idealDivisors i.val d).mpr hdi⟩
      rw [Finset.sum_eq_single_of_mem d hdD]
      · exact ite_eq_left ⟨⟨hdi, residual_ne_top hdi hdj hij⟩,
          ⟨hdj, residual_ne_top hdj hdi (fun h => hij h.symm)⟩, residual_gcd_coprime i.val j.val⟩
      · intro t _ htd
        unfold H
        apply ite_eq_right
        intro hh
        exact htd ((gcd_eq_iff_residual_coprime hh.1.1 hh.2.1.1).mpr hh.2.2).symm
  have hfilter (d : NonzeroIdeal) :
      (∑ i ∈ cols, ∑ j ∈ cols, H d i j) =
        ∑ i ∈ columnsWithResidual cols d, ∑ j ∈ columnsWithResidual cols d,
          if SieveKernelSpec.Coprime (SieveStepExpansionSpec.residual d i.val).val (SieveStepExpansionSpec.residual d j.val).val
            then F d i j else 0 := by
    change _ = ∑ i ∈ cols.filter (p d), ∑ j ∈ cols.filter (p d), _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hh : p d i
    · rw [ite_eq_left hh, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hj' : p d j
      · rw [ite_eq_left hj']
        simp only [H, hh, hj', true_and]
      · rw [ite_eq_right hj']
        exact ite_eq_right (fun h => hj' h.2.1)
    · rw [ite_eq_right hh]
      exact Finset.sum_eq_zero (fun j _ => ite_eq_right (fun h => hh h.1))
  calc
    _ = ∑ i ∈ cols, ∑ j ∈ cols, ∑ d ∈ D, H d i j := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_congr rfl fun j _ => (hpart i j hi).symm
    _ = ∑ i ∈ cols, ∑ d ∈ D, ∑ j ∈ cols, H d i j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d ∈ D, ∑ i ∈ cols, ∑ j ∈ cols, H d i j := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun d _ => hfilter d


private theorem directError_factored {W : ℝ → ℝ} {M K : ℝ} {d b c : NonzeroIdeal}
    (hd : IsSquarefree d) (hb : IsSquarefree b) (hc : IsSquarefree c)
    (hbc : SieveKernelSpec.Coprime b.val c.val)
    (hd' : SieveKernelSpec.Coprime d.val (b.val * c.val)) :
    directError W M K d b c = factoredDirect W M K d b c := by
  unfold directError factoredDirect
  apply Finset.sum_congr rfl
  intro a ha
  split_ifs with h <;> try rfl
  congr 1
  have hC : SieveKernelSpec.Coprime (idealMul (b,c)).val d.val := by
    change b.val * c.val ⊔ d.val = ⊤
    rw [sup_comm]
    exact hd'
  let F := fun R : ℝ => radialRemainder (fun x => (W x : ℂ)) (Real.sqrt (M / q a.val.val) / R)
  change (∑ r ∈ idealDivisors (idealMul (idealMul (b,c),d)), _ * F (q r.val)) = _
  rw [sum_mobius_divisors_mul (squarefree_mul_of_coprime hb hc hbc) hd hC F]
  calc
    _ = ∑ r ∈ idealDivisors (idealMul (b,c)), ∑ v ∈ idealDivisors d,
        (idealMobius v : ℂ) * ((idealMobius r : ℂ) * F (q r.val * q v.val)) := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro v _
      dsimp only [F]
      ring
    _ = ∑ v ∈ idealDivisors d, ∑ r ∈ idealDivisors (idealMul (b,c)),
        (idealMobius v : ℂ) * ((idealMobius r : ℂ) * F (q r.val * q v.val)) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.mul_sum, sum_mobius_divisors_mul hb hc hbc (fun R => F (R * q v.val))]
      rfl

private theorem retainedDualError_factored {W : ℝ → ℝ} {M K : ℝ} {d b c : NonzeroIdeal}
    (hb : IsSquarefree b) (hc : IsSquarefree c)
    (hbc : SieveKernelSpec.Coprime b.val c.val) :
    retainedDualError W M K d b c = factoredRetained W M K d b c := by
  unfold retainedDualError factoredRetained
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  apply Finset.sum_congr rfl
  intro a' _
  simp only [factoredDualRow, independentDivisors]
  rw [sum_mobius_divisors_mul hb hc hbc (fun R =>
    radialRemainder (dualWeight W) (Real.sqrt (dualScale M b c e / q (squarefreeTwist e a').val.val) / R))]

private theorem unretainedDual_factored {W : ℝ → ℝ} {M K : ℝ} {d b c : NonzeroIdeal}
    (hb : IsSquarefree b) (hc : IsSquarefree c)
    (hbc : SieveKernelSpec.Coprime b.val c.val) :
    unretainedDual W M K d b c = factoredTail W M K d b c := by
  unfold unretainedDual factoredTail
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  apply tsum_congr
  intro a'
  simp only [dualSquareRow, factoredDualRow, independentDivisors]
  rw [sum_mobius_divisors_mul hb hc hbc (fun R =>
    radialSum (dualWeight W) (Real.sqrt (dualScale M b c e / q (squarefreeTwist e a'.val).val.val) / R))]

private theorem errors_factored {W : ℝ → ℝ} {M K : ℝ} {S : Set (Ideal Integer)} {N : ℝ}
    {i j : Band S N} {d b c : NonzeroIdeal} (hp : ColumnPair i j d b c) :
    retainedDualError W M K d b c - directError W M K d b c + unretainedDual W M K d b c =
      factoredRetained W M K d b c - factoredDirect W M K d b c + factoredTail W M K d b c := by
  have h₁ : IsSquarefree (idealMul (d,b)) := by
    rw [← (show i.val = idealMul (d,b) from Subtype.ext hp.1)]
    exact i.property.2.1
  have h₂ : IsSquarefree (idealMul (d,c)) := by
    rw [← (show j.val = idealMul (d,c) from Subtype.ext hp.2.1)]
    exact j.property.2.1
  obtain ⟨hd, hb, hdb⟩ := squarefree_factors h₁
  obtain ⟨_, hc, hdc⟩ := squarefree_factors h₂
  have hbc := hp.2.2.1
  rw [retainedDualError_factored hb hc hbc,
    directError_factored hd hb hc hbc (coprime_mul_right.mpr ⟨hdb, hdc⟩),
    unretainedDual_factored hb hc hbc]

/-- The exact joint expansion before any norms are taken. Both common
divisors are fixed in the inner column sum. -/
theorem offDiagonal_common_divisors
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} (hs : ValidExclusions moduli S)
    {M N : ℝ} (hN : 1 ≤ N) (hNM : N ≤ M) {W : ℝ → ℝ} (hW : IsWeight W)
    (cols : Finset (Band S N)) (z : Band S N → ℂ)
    (hclass : ∀ i ∈ cols, ∀ j ∈ cols,
      QuadraticSpec.residue 4 (normalizedGenerator i.val) =
      QuadraticSpec.residue 4 (normalizedGenerator j.val)) :
    offDiagonal W M N cols z =
      ∑ d ∈ columnGcdDivisors cols,
        let cs := columnsWithResidual cols d
        let b := fun i : Band S N => SieveStepExpansionSpec.residual d i.val
        ∑ u ∈ cs.biUnion (fun i => idealDivisors (b i)), (idealMobius u : ℂ) *
          ∑ i ∈ cs.filter (fun i => (b i).val ≤ u.val),
            ∑ j ∈ cs.filter (fun j => (b j).val ≤ u.val), errorPairWeight W M z d i j := by
  calc
    _ = ∑ i ∈ cols, ∑ j ∈ cols, if i ≠ j then errorPairWeight W M z (gcdIdeal i.val j.val) i j else 0 := by
      unfold offDiagonal
      apply Finset.sum_congr rfl
      intro i hi
      rw [show cols.erase i = cols.filter (fun j => i ≠ j) by
        ext j
        simp only [Finset.mem_erase, Finset.mem_filter, ne_comm, and_comm]]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hij : i ≠ j
      · rw [ite_eq_left hij, ite_eq_left hij]
        have hp := columnPair_gcd hij (hclass i hi j hj)
        rw [retainedKernel_errors hs hN hNM hW hp,
          errors_factored hp]
        rfl
      · simp only [hij, ite_false]
    _ = _ := by
      rw [sum_by_column_gcd]
      apply Finset.sum_congr rfl
      intro d _
      exact sum_coprime_columns (columnsWithResidual cols d)
        (fun i => SieveStepExpansionSpec.residual d i.val) (errorPairWeight W M z d)

theorem residual_band {S : Set (Ideal Integer)} {N : ℝ} (d : NonzeroIdeal)
    (i : Band S N) (hi : i.val.val ≤ d.val) :
    IsGood S (SieveStepExpansionSpec.residual d i.val).val ∧ IsSquarefree (SieveStepExpansionSpec.residual d i.val) ∧
      InDyadicBand (N / q d.val) (q (SieveStepExpansionSpec.residual d i.val).val) := by
  let b := SieveStepExpansionSpec.residual d i.val
  have he : idealMul (d,b) = i.val := idealMul_residual hi
  have hle : i.val.val ≤ b.val := by rw [← he]; exact Ideal.mul_le_right
  have hq : q d.val * q b.val = q i.val.val := (norm_mul_ideals _ _).symm.trans (congrArg (fun a : NonzeroIdeal => q a.val) he)
  refine ⟨divisor_good hle i.property.1, squarefree_divisor i.property.2.1 hle, ?_⟩
  change N / q d.val ≤ q b.val ∧ q b.val < 2 * (N / q d.val)
  have hlo : N ≤ q i.val.val := i.property.2.2.1
  have hhi : q i.val.val < 2 * N := i.property.2.2.2
  refine ⟨(div_le_iff₀ (q_pos d)).2 (by rw [mul_comm, hq]; exact hlo), ?_⟩
  rw [← mul_div_assoc]
  exact (lt_div_iff₀ (q_pos d)).2 (by rw [mul_comm, hq]; exact hhi)

theorem residual_length_of_mem {S : Set (Ideal Integer)} {N : ℝ}
    {cols : Finset (Band S N)} {d : NonzeroIdeal} {i : Band S N}
    (hi : i ∈ columnsWithResidual cols d) :
    1 ≤ N / q d.val := by
  obtain ⟨_, hdiv, htop⟩ := Finset.mem_filter.mp hi
  have hq := two_le_q_of_ne_top _ htop
  have hband := (residual_band d i hdiv).2.2.2
  linarith

/-- The common column restriction embeds in the residual dyadic band. -/
def columnsResidualEmbedding {S : Set (Ideal Integer)} {N : ℝ}
    (cols : Finset (Band S N)) (d : NonzeroIdeal) :
    ↥(columnsWithResidual cols d) ↪ Band S (N / q d.val) where
  toFun i := ⟨SieveStepExpansionSpec.residual d i.val.val, residual_band d i.val (Finset.mem_filter.mp i.property).2.1⟩
  inj' := by
    intro i j h
    have hi := idealMul_residual (Finset.mem_filter.mp i.property).2.1
    have hj := idealMul_residual (Finset.mem_filter.mp j.property).2.1
    apply Subtype.ext
    apply Subtype.ext
    exact hi.symm.trans ((congrArg (fun b : Band S (N / q d.val) => idealMul (d,b.val)) h).trans hj)

/-- Split the prime factors of a squarefree ideal according to an arbitrary
predicate on primes, keeping the original ideal as their product. -/
private theorem split_squarefree (a : NonzeroIdeal) (ha : IsSquarefree a)
    (T : Set (Ideal Integer)) :
    ∃ t a₀ : NonzeroIdeal, idealMul (t,a₀) = a ∧
      (∀ P, idealValuation P t = if P ∈ T then idealValuation P a else 0) ∧
      (∀ P, idealValuation P a₀ = if P ∈ T then 0 else idealValuation P a) ∧
      IsSquarefree t ∧ IsSquarefree a₀ := by
  obtain ⟨t,ht⟩ := factor_of_valuations a (fun P => if P ∈ T then idealValuation P a else 0)
    (fun P => by split_ifs <;> omega)
  obtain ⟨a₀,h₀⟩ := factor_of_valuations a (fun P => if P ∈ T then 0 else idealValuation P a)
    (fun P => by split_ifs <;> omega)
  refine ⟨t,a₀,ideal_ext_by_valuation (fun P => ?_),ht,h₀,?_,?_⟩
  · rw [valuation_mul, ht, h₀]
    split_ifs <;> omega
  · intro P
    rw [ht]
    have := ha P
    split_ifs <;> omega
  · intro P
    rw [h₀]
    have := ha P
    split_ifs <;> omega


theorem mem_columnsWithResidual : mem_columnsWithResidualStatement :=
  fun _ _ _ => Finset.mem_filter

theorem columnsResidualEmbedding_val : columnsResidualEmbedding_valStatement :=
  fun cols d => ⟨columnsResidualEmbedding cols d, fun _ => rfl⟩

theorem squarefree_good_part {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hs : ValidExclusions moduli S) (a : NonzeroIdeal) (ha : IsSquarefree a) :
    ∃ t a₀ : NonzeroIdeal, t.val * a₀.val = a.val ∧ t.val ∈ excludedProducts hs ∧
      (∀ P, 0 < idealValuation P t → P ∈ S) ∧ IsSquarefree t ∧
      IsGood S a₀.val ∧ IsSquarefree a₀ := by
  obtain ⟨t,a₀,h,ht,h₀,hst,hs₀⟩ := split_squarefree a ha S
  refine ⟨t,a₀,congrArg Subtype.val h,?_,?_,hst,?_,hs₀⟩
  · let T := hs.2.1.toFinset.filter (fun P => 0 < idealValuation P t)
    have hT : T ∈ hs.2.1.toFinset.powerset :=
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    refine Finset.mem_image.mpr ⟨T,hT,?_⟩
    rw [← (Eis.prime_ideal_factorization t).2]
    have hsup : Function.mulSupport (fun P : Ideal Integer => P ^ idealValuation P t) ⊆ (↑T : Set _) := by
      intro P hP
      by_cases hm : P ∈ S
      · apply Finset.mem_filter.mpr
        exact ⟨Set.Finite.mem_toFinset _ |>.mpr hm, Nat.pos_of_ne_zero (fun h =>
          hP (by simp [h]))⟩
      · exact (hP (by simp [ht, hm])).elim
    rw [finprod_eq_prod_of_mulSupport_subset _ hsup]
    apply Finset.prod_congr rfl
    intro P hP
    have hp := (Finset.mem_filter.mp hP).2
    rw [show idealValuation P t = 1 by have := hst P; omega, pow_one]
  · intro P hp
    by_contra hn
    simp [ht, hn] at hp
  · intro P hp hle
    have hprime := hs.2.2.1 P hp
    have hv := (Eis.valuation_le_iff P a₀ hprime.2 hprime.1 1).mpr (by simpa using hle)
    rw [h₀, ite_eq_left hp] at hv
    omega

private theorem gcd_valuation (P : Ideal Integer) (a e : NonzeroIdeal) :
    idealValuation P (gcdIdeal a e) = min (idealValuation P a) (idealValuation P e) := by
  simp only [valuation_count]
  change Multiset.count P (normalizedFactors (a.val ⊔ e.val)) = _
  rw [Ideal.sup_eq_prod_inf_factors a.property e.property,
    normalizedFactors_prod_inter_eq_inter, Multiset.count_inter]

/-- The cutoff after the involutive row change can be expressed entirely
using the part of the row coprime to the fixed common factor. -/
theorem squarefreeTwist_norm_quotient (a : {a : NonzeroIdeal // IsSquarefree a})
    (e : NonzeroIdeal) (he : IsSquarefree e) :
    let t := gcdIdeal a.val e
    q (squarefreeTwist e a).val.val = q (SieveStepExpansionSpec.residual t a.val).val * q e.val / q t.val := by
  let t := gcdIdeal a.val e
  let b := SieveStepExpansionSpec.residual t a.val
  let c := SieveStepExpansionSpec.residual t e
  have ha₀ : idealMul (t,b) = a.val := idealMul_residual le_sup_left
  have he₀ : idealMul (t,c) = e := idealMul_residual le_sup_right
  have heq : (squarefreeTwist e a).val = idealMul (b,c) := by
    apply ideal_ext_by_valuation
    intro P
    rw [valuation_mul]
    rw [squarefreeTwist_valuation]
    have h₁ := valuation_mul P t b
    have h₂ := valuation_mul P t c
    rw [ha₀, gcd_valuation] at h₁
    rw [he₀, gcd_valuation] at h₂
    have h₃ := a.property P
    have h₄ := he P
    omega
  change q (squarefreeTwist e a).val.val = q b.val * q e.val / q t.val
  have hq : q e.val = q t.val * q c.val := (congrArg (fun i : NonzeroIdeal => q i.val) he₀.symm).trans
    (norm_mul_ideals t c)
  rw [heq, norm_mul_ideals, hq]
  field_simp [(q_pos t).ne']


theorem rows_split_dual : rows_split_dualStatement := by
  intro e he a
  let t := gcdIdeal a.val e
  let a₀ := SieveStepExpansionSpec.residual t a.val
  have ha₀ : idealMul (t,a₀) = a.val := idealMul_residual le_sup_left
  have ht (P : Ideal Integer) :
      idealValuation P t = min (idealValuation P a.val) (idealValuation P e) :=
    gcd_valuation P a.val e
  have hsum (P : Ideal Integer) :
      idealValuation P a.val = idealValuation P t + idealValuation P a₀ := by
    rw [← valuation_mul, ha₀]
  have hc : Coprime a₀.val e.val := coprime_iff_valuation.mpr fun P => by
    have h₁ := ht P
    have h₂ := hsum P
    have h₃ := a.property P
    have h₄ := he P
    omega
  refine ⟨congrArg Subtype.val ha₀, Ideal.dvd_iff_le.mpr le_sup_right,
    (squarefree_factors (ha₀.symm ▸ a.property)).2.1, hc, ?_, ?_⟩
  · exact (congrArg (fun I : NonzeroIdeal => q I.val) ha₀.symm).trans (norm_mul_ideals t a₀)
  · rw [← squarefreeTwist_val]
    exact squarefreeTwist_norm_quotient a e he

theorem row_dual_reindex : row_dual_reindexStatement := by
  intro e t h a he hh hc ht ha
  have ht' := Ideal.dvd_iff_le.mp ht
  have hth : Coprime t.val h.val := by
    unfold Coprime at hc ⊢
    rw [sup_comm]
    exact top_unique (hc ▸ sup_le_sup le_rfl ht')
  have hprod : a = idealMul (t,h) := Subtype.ext ha
  refine ⟨hprod.symm ▸ squarefree_mul_of_coprime (squarefree_divisor he ht') hh hth,
    ?_, residual_mul t h a ha⟩
  apply ideal_ext_by_valuation
  intro P
  rw [gcd_valuation, show a = idealMul (t,h) from Subtype.ext ha, valuation_mul]
  have hle := ideal_le_iff_valuation.mp ht' P
  rcases coprime_iff_valuation.mp hc P with hP | hP <;> omega

theorem row_good_reindex : row_good_reindexStatement := by
  intro moduli S hs f hf hfs h a hh hsf ha
  have hcop : Coprime f.val h.val := coprime_iff_valuation.mpr fun P => by
    by_cases hp : idealValuation P f = 0
    · exact Or.inl hp
    right
    by_contra hz
    have hP := hfs P (Nat.pos_of_ne_zero hp)
    have hprime := hs.2.2.1 P hP
    have hdiv : h.val ≤ P := by
      simpa using (Eis.valuation_le_iff P h hprime.2 hprime.1 1).mp (Nat.pos_of_ne_zero hz)
    exact hh P hP hdiv
  have hprod : a = idealMul (f,h) := Subtype.ext ha
  exact ⟨hprod.symm ▸ squarefree_mul_of_coprime hf hsf hcop,
    residual_mul f h a ha, (congrArg q ha).trans (ZSieveKernel.q_mul f h)⟩

/-- The row character after fixing the dual inclusion divisor, the gcd of
the squarefree frequency with it, and the excluded prime factors. -/
theorem dual_row_character {moduli S} (hs : ValidExclusions moduli S)
    {b c : NonzeroIdeal} (hb : IsGood S b.val) (hc : IsGood S c.val)
    (e t f h a : NonzeroIdeal) (ha : a.val = t.val * (f.val * h.val)) :
    pairCharacter b c e * pairCharacter b c a =
      pairCharacter b c (idealMul (idealMul (e,t),f)) * pairCharacter b c h := by
  have he : a = idealMul (t, idealMul (f,h)) := Subtype.ext ha
  rw [he]
  simp only [pairCharacter_mul_product hs hb hc]
  ring

private theorem summable_ideal_inverse_square : Summable fun a : NonzeroIdeal => (q a.val ^ 2)⁻¹ := by
  let V (y : ℝ) := ((max 1 y) ^ 2)⁻¹
  have hV (y : ℝ) (hy : 0 < y) : 0 ≤ V y ∧ V y ≤ 1 ∧ y ^ 2 * V y ≤ 1 := by
    have hp : 0 < max 1 y := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h₁ : 1 ≤ (max 1 y) ^ 2 := one_le_pow₀ (le_max_left _ _)
    have h₂ : y ^ 2 ≤ (max 1 y) ^ 2 := by gcongr; exact le_max_right _ _
    refine ⟨by positivity, ?_, ?_⟩
    · dsimp only [V]
      exact inv_le_one_of_one_le₀ h₁
    · dsimp only [V]
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact h₂
  obtain ⟨C, _, hC⟩ := ideal_scale_sum V 1 zero_lt_one hV
  simpa only [div_one, V, max_eq_right (q_ge_one _)] using (hC 1 zero_lt_one).1

/-- The radial profile at a fixed divisor scale falls as the inverse
square of the ideal norm outside a finite exceptional set. -/
private theorem summable_fixed_radial_scale (W : ℝ → ℝ) (hW : IsWeight W)
    {U R : ℝ} (hU : 0 < U) (hR : 0 < R) :
    Summable fun a : NonzeroIdeal =>
      ‖radialSum (dualWeight W) (Real.sqrt (U / q a.val) / R)‖ := by
  obtain ⟨C, hC, hb⟩ := (ZSieveKernel.radialSum W hW _ (Or.inr rfl)).2.2.2
    0 4 (by norm_num)
  let T := U / R ^ 2
  refine (summable_ideal_inverse_square.mul_left (C * T ^ 2)).of_norm_bounded_eventually ?_
  filter_upwards [(ZCount.ideals_up_to_finite T).eventually_cofinite_notMem] with a ha
  have hq : T < q a.val := lt_of_not_ge ha
  let Z := Real.sqrt (U / q a.val) / R
  have hZ : 0 < Z := div_pos (Real.sqrt_pos.2 (div_pos hU (q_pos a))) hR
  have hZsq : Z ^ 2 = T / q a.val := by
    dsimp only [Z, T]
    rw [div_pow, Real.sq_sqrt (div_nonneg hU.le (q_pos a).le)]
    ring
  have hZlt : Z < 1 := by
    have hz := (div_lt_one (q_pos a)).mpr hq
    rw [← hZsq] at hz
    nlinarith
  have hexp : Real.exp (4 * Real.log Z) = Z ^ 4 := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hZ]
  have hr := hb (Real.log Z) (Real.log_neg hZ hZlt)
  rw [iteratedDeriv_zero, Real.exp_log hZ, hexp] at hr
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  change ‖radialSum (dualWeight W) Z‖ ≤ _
  refine hr.trans_eq ?_
  rw [show Z ^ 4 = (Z ^ 2) ^ 2 by ring, hZsq, div_pow, div_eq_mul_inv, mul_assoc]

theorem factoredDualRow_summable {moduli S} (hs : ValidExclusions moduli S)
    (W : ℝ → ℝ) (hW : IsWeight W) (M : ℝ) (hM : 0 < M)
    (b c e : NonzeroIdeal) (hb : IsGood S b.val) (hc : IsGood S c.val) :
    Summable fun a : SquarefreeIdeal => ‖factoredDualRow W M b c e a radialSum‖ := by
  let U := dualScale M b c e
  have hU : 0 < U := div_pos (mul_pos (mul_pos (q_pos b) (q_pos c)) (q_pos e)) hM
  let B (r s : NonzeroIdeal) (a : SquarefreeIdeal) :=
    ‖(idealMobius r : ℂ) * (idealMobius s : ℂ)‖ *
      ‖radialSum (dualWeight W) (Real.sqrt (U / q a.val.val) / (q r.val * q s.val))‖
  have hB (r s : NonzeroIdeal) : Summable (B r s) :=
    ((summable_fixed_radial_scale W hW hU (mul_pos (q_pos r) (q_pos s))).comp_injective
      Subtype.val_injective).mul_left _
  have hsum : Summable fun a => ∑ r ∈ idealDivisors b, ∑ s ∈ idealDivisors c, B r s a :=
    summable_sum (s := idealDivisors b) (fun r _ => summable_sum (s := idealDivisors c) (fun s _ => hB r s))
  refine hsum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_)
  have hchar : ‖pairCharacter b c a.val‖ ≤ 1 := by
    rw [pairCharacter, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (quadratic_norm_le_one hs hb _)).trans
      (quadratic_norm_le_one hs hc _)
  rw [factoredDualRow, norm_mul, independentDivisors]
  refine (mul_le_of_le_one_left (norm_nonneg _) hchar).trans ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  exact norm_mul _ _ |>.le

theorem factoredTail_summable : factoredTail_summableStatement := by
  intro moduli S hs W hW M hM K b c e hb hc
  exact ((squarefreeTwistEquiv e).summable_iff.mpr
    (factoredDualRow_summable hs W hW M hM b c e hb hc)).comp_injective Subtype.val_injective

/-- With the dual inclusion divisor fixed, the squarefree frequencies are
indexed by its divisor and a squarefree factor coprime to it. -/
def dualRowsEquiv (e : NonzeroIdeal) (he : IsSquarefree e) :
    {p : NonzeroIdeal × SquarefreeIdeal // p.1.val ∣ e.val ∧ Coprime p.2.val.val e.val} ≃
      SquarefreeIdeal where
  toFun p :=
    ⟨idealMul (p.val.1,p.val.2.val),
      (row_dual_reindex e p.val.1 p.val.2.val _ he p.val.2.property p.property.2 p.property.1 rfl).1⟩
  invFun a :=
    let t := gcdIdeal a.val e
    let h := rows_split_dual e he a
    ⟨(t, ⟨SieveStepExpansionSpec.residual t a.val, h.2.2.1⟩), h.2.1, h.2.2.2.1⟩
  left_inv p := by
    obtain ⟨_, ht, hr⟩ :=
      row_dual_reindex e p.val.1 p.val.2.val (idealMul (p.val.1,p.val.2.val))
        he p.val.2.property p.property.2 p.property.1 rfl
    apply Subtype.ext
    apply Prod.ext
    · exact ht
    · apply Subtype.ext
      change SieveStepExpansionSpec.residual (gcdIdeal (idealMul (p.val.1,p.val.2.val)) e)
        (idealMul (p.val.1,p.val.2.val)) = p.val.2.val
      rw [ht, hr]
  right_inv a := Subtype.ext (Subtype.ext (rows_split_dual e he a).1)

theorem dualRowsEquiv_retained (e : NonzeroIdeal) (he : IsSquarefree e) (K : ℝ)
    (p : {p : NonzeroIdeal × SquarefreeIdeal //
      p.1.val ∣ e.val ∧ Coprime p.2.val.val e.val}) :
    squarefreeTwist e (dualRowsEquiv e he p) ∈ smallSquarefree K ↔
      q p.val.2.val.val * q e.val / q p.val.1.val ≤ K := by
  rw [mem_smallSquarefree, squarefreeTwist_norm_quotient _ e he]
  obtain ⟨_, ht, hr⟩ :=
    row_dual_reindex e p.val.1 p.val.2.val (idealMul (p.val.1,p.val.2.val))
      he p.val.2.property p.property.2 p.property.1 rfl
  change q (SieveStepExpansionSpec.residual (gcdIdeal (idealMul (p.val.1,p.val.2.val)) e)
    (idealMul (p.val.1,p.val.2.val))).val * q e.val /
      q (gcdIdeal (idealMul (p.val.1,p.val.2.val)) e).val ≤ K ↔ _
  rw [ht, hr]

/-- The complementary cutoff, expressed on the same independent row indices. -/
theorem dualRowsEquiv_unretained (e : NonzeroIdeal) (he : IsSquarefree e) (K : ℝ)
    (p : {p : NonzeroIdeal × SquarefreeIdeal //
      p.1.val ∣ e.val ∧ Coprime p.2.val.val e.val}) :
    squarefreeTwist e (dualRowsEquiv e he p) ∉ smallSquarefree K ↔
      K < q p.val.2.val.val * q e.val / q p.val.1.val := by
  rw [dualRowsEquiv_retained, not_le]

/-- The squarefree part supported on the excluded primes, and the good part. -/
abbrev GoodRowFactors {moduli S} (hs : ValidExclusions moduli S) :=
  {p : SquarefreeIdeal × SquarefreeIdeal // p.1.val.val ∈ excludedProducts hs ∧
    (∀ P, 0 < idealValuation P p.1.val → P ∈ S) ∧ IsGood S p.2.val.val}

private theorem good_valuation_zero {moduli S} (hs : ValidExclusions moduli S)
    {h : NonzeroIdeal} (hh : IsGood S h.val) {P : Ideal Integer} (hP : P ∈ S) :
    idealValuation P h = 0 := by
  by_contra hn
  have hp := hs.2.2.1 P hP
  apply hh P hP
  simpa using (Eis.valuation_le_iff P h hp.2 hp.1 1).mp (Nat.pos_of_ne_zero hn)

/-- Splitting off the fixed excluded primes is a bijective change of rows. -/
def goodRowsEquiv {moduli S} (hs : ValidExclusions moduli S) :
    GoodRowFactors hs ≃ SquarefreeIdeal :=
  Equiv.ofBijective (fun p =>
    ⟨idealMul (p.val.1.val,p.val.2.val),
      (row_good_reindex hs p.val.1.val p.val.1.property p.property.2.1
        p.val.2.val _ p.property.2.2 p.val.2.property rfl).1⟩) (by
    constructor
    · intro p p' hp
      have hv (P : Ideal Integer) : idealValuation P p.val.1.val + idealValuation P p.val.2.val =
          idealValuation P p'.val.1.val + idealValuation P p'.val.2.val := by
        rw [← valuation_mul, ← valuation_mul]
        exact congrArg (fun a : SquarefreeIdeal => idealValuation P a.val) hp
      have hf (P : Ideal Integer) : idealValuation P p.val.1.val = idealValuation P p'.val.1.val := by
        by_cases hP : P ∈ S
        · simpa only [good_valuation_zero hs p.property.2.2 hP,
            good_valuation_zero hs p'.property.2.2 hP, add_zero] using hv P
        · have h₁ := Nat.eq_zero_of_not_pos (fun h => hP (p.property.2.1 P h))
          have h₂ := Nat.eq_zero_of_not_pos (fun h => hP (p'.property.2.1 P h))
          rw [h₁, h₂]
      apply Subtype.ext
      exact Prod.ext (Subtype.ext (ideal_ext_by_valuation hf))
        (Subtype.ext (ideal_ext_by_valuation (fun P => Nat.add_left_cancel ((hf P) ▸ hv P))))
    · intro a
      obtain ⟨f, h, hmul, hmem, hsupport, hf, hgood, hh⟩ := squarefree_good_part hs a.val a.property
      exact ⟨⟨(⟨f,hf⟩,⟨h,hh⟩),hmem,hsupport,hgood⟩, Subtype.ext (Subtype.ext hmul)⟩)

theorem goodRowsEquiv_norm {moduli S} (hs : ValidExclusions moduli S) (p : GoodRowFactors hs) :
    q (goodRowsEquiv hs p).val.val = q p.val.1.val.val * q p.val.2.val.val :=
  norm_mul_ideals _ _

theorem goodRowsEquiv_norm_le {moduli S} (hs : ValidExclusions moduli S) (p : GoodRowFactors hs) :
    q p.val.2.val.val ≤ q (goodRowsEquiv hs p).val.val := by
  rw [goodRowsEquiv_norm]
  exact le_mul_of_one_le_left (q_pos p.val.2.val).le (q_ge_one p.val.1.val)

theorem dualRowsEquiv_norm (e : NonzeroIdeal) (he : IsSquarefree e)
    (p : {p : NonzeroIdeal × SquarefreeIdeal //
      p.1.val ∣ e.val ∧ Coprime p.2.val.val e.val}) :
    q (dualRowsEquiv e he p).val.val = q p.val.1.val * q p.val.2.val.val :=
  norm_mul_ideals _ _

abbrev retainedRows := SieveStepExpansionSpec.retainedRows
abbrev retainedPairKernel := @SieveStepExpansionSpec.retainedPairKernel
abbrev offDiagonal := @SieveStepExpansionSpec.offDiagonal
abbrev idealDivisors := SieveStepExpansionSpec.idealDivisors
abbrev factoredDirect := SieveStepExpansionSpec.factoredDirect
abbrev factoredRetained := SieveStepExpansionSpec.factoredRetained
abbrev factoredTail := SieveStepExpansionSpec.factoredTail
abbrev columnsWithResidual := @SieveStepExpansionSpec.columnsWithResidual

end

end LocalUniformity.Eisenstein.ZSieveStepExpansion
