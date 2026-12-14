import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSecondPoissonExpand
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Pair
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFixed
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZRadial
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Eisenstein.SecondPoissonExpand

open CoeffSpec FixedSpec RowsSpec SecondPoissonSpec
open FirstPoissonSpec (BandlimitedMajorant dualScale quadraticFormValue)
open FirstPoissonGroupedSpec (columnFactorValue columnScale inclusionDivisors outerPairs poissonFactor)
open SecondPoissonExpandSpec (CommonColumns RemainderColumns LocalFrequency extractedFactor
  columnRow columnTerm expandedSum)
open scoped BigOperators
open UniqueFactorizationMonoid

noncomputable section

open private normCard_mul factor_pairs_card idealMul normCard exponentsEquiv from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
open private valuation_eq_count from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private generator_spec generator_embedding_ne_zero val_pos_prime val_pos_iff
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

private abbrev product (a b : NonzeroIdeal) : NonzeroIdeal :=
  SecondPoissonExpandSpec.idealProduct a b

private theorem q_pos (a : NonzeroIdeal) : 0 < q a := by
  exact_mod_cast ZCount.ideal_norm_pos a

private theorem q_one_le (a : NonzeroIdeal) : 1 ≤ q a := by
  exact_mod_cast ZCount.ideal_norm_pos a

private theorem q_mul {a b c : NonzeroIdeal} (hc : c.val = a.val * b.val) :
    q c = q a * q b := by
  have h := normCard_mul a.property b.property
  unfold normCard at h
  rw [← hc] at h
  exact_mod_cast h

private theorem qElement_mul (a b : Integer) : qElement (a * b) = qElement a * qElement b := by
  simp only [PairSpec.integralNorm, map_mul, normSquared, norm_mul, mul_pow]

private theorem norm_generator (a : NonzeroIdeal) : qElement (normalizedGenerator a) = q a := by
  have ha : normalizedGenerator a ≠ 0 := fun h => by
    have hg := generator_spec a
    rw [h, principal, Ideal.span_singleton_eq_bot.mpr rfl] at hg
    exact a.property hg.symm
  have h := Eis.norm_index _ ha
  rw [generator_spec] at h
  exact h.symm

private theorem sup_mul_iff (A B C : Ideal Integer) :
    A ⊔ B * C = ⊤ ↔ A ⊔ B = ⊤ ∧ A ⊔ C = ⊤ := by
  constructor
  · intro h
    exact ⟨top_unique (h ▸ sup_le_sup_left Ideal.mul_le_left A),
      top_unique (h ▸ sup_le_sup_left Ideal.mul_le_right A)⟩
  · rintro ⟨h₁, h₂⟩
    rwa [Ideal.sup_mul_eq_of_coprime_left h₁]

private theorem disjoint_product {A B C D : Ideal Integer}
    (hAC : A ⊔ C = ⊤) (hAD : A ⊔ D = ⊤)
    (hBC : B ⊔ C = ⊤) (hBD : B ⊔ D = ⊤) :
    A * B ⊔ (C * D) = ⊤ := by
  rw [sup_comm, sup_mul_iff, sup_comm (C * D) A, sup_comm (C * D) B,
    sup_mul_iff, sup_mul_iff]
  exact ⟨⟨hAC, hAD⟩, ⟨hBC, hBD⟩⟩

private theorem squarefree_mul {a b c : NonzeroIdeal}
    (hc : c.val = a.val * b.val) (ha : Squarefree a) (hb : Squarefree b)
    (hab : Coprime a b) : Squarefree c := by
  classical
  intro P
  have hv : idealValuation P c = idealValuation P a + idealValuation P b := by
    change Eis.idealValuation P c = Eis.idealValuation P a + Eis.idealValuation P b
    rw [valuation_eq_count, hc, normalizedFactors_mul a.property b.property, Multiset.count_add,
      ← valuation_eq_count, ← valuation_eq_count]
  have hzero : idealValuation P a = 0 ∨ idealValuation P b = 0 := by
    by_contra! hn
    have hp : P.IsPrime ∧ P ≠ ⊥ := by
      by_contra h
      exact hn.1 (if_neg h)
    let p : NonzeroIdeal := ⟨P, hp.2⟩
    have h₁ := (val_pos_iff p a hp.1).mp (Nat.pos_of_ne_zero hn.1)
    have h₂ := (val_pos_iff p b hp.1).mp (Nat.pos_of_ne_zero hn.2)
    have hle := sup_le h₁ h₂
    exact hp.1.ne_top (top_unique (hab ▸ hle))
  rw [hv]
  rcases hzero with h | h
  · simpa [h] using hb P
  · simpa [h] using ha P

private theorem good_mul {S : Set (Ideal Integer)} (hS : ∀ P ∈ S, P.IsPrime)
    {a b c : NonzeroIdeal} (hc : c.val = a.val * b.val)
    (ha : GoodSquarefree S a) (hb : GoodSquarefree S b) (hab : Coprime a b) :
    GoodSquarefree S c := by
  refine ⟨?_, squarefree_mul hc ha.2 hb.2 hab⟩
  intro P hP h
  rcases (hS P hP).mul_le.mp (hc ▸ h) with h | h
  · exact ha.1 P hP h
  · exact hb.1 P hP h

private theorem reverse_coprime {A B : Ideal Integer} (h : A ⊔ B = ⊤) : B ⊔ A = ⊤ :=
  (sup_comm B A).trans h

private theorem row_coprimality {S : Set (Ideal Integer)} {a : RowData} {v L : ℝ}
    (ha : a.admissible S v L) (hS : ∀ P ∈ S, P.IsPrime)
    {r f' : NonzeroIdeal} (hr : r.val = a.exclusion) (hf : f'.val = a.twist) :
    GoodSquarefree S r ∧ GoodSquarefree S f' ∧ Coprime r f' := by
  obtain ⟨hCt, _, he, hs, hw, hes, hg, hwg, _⟩ := ha
  obtain ⟨hC, ht, hCt, _⟩ := hCt
  change (a.e.val * a.s.val) ⊔ (a.C.val * a.t.val) = ⊤ at hg
  have hgC := (sup_mul_iff _ _ _).mp hg |>.1
  have hgt := (sup_mul_iff _ _ _).mp hg |>.2
  obtain ⟨hCe, hCs⟩ := (sup_mul_iff _ _ _).mp (reverse_coprime hgC)
  obtain ⟨hte, hts⟩ := (sup_mul_iff _ _ _).mp (reverse_coprime hgt)
  change a.w.val ⊔ ((a.e.val * a.s.val) * a.C.val * a.t.val) = ⊤ at hwg
  obtain ⟨hgCw, hwt⟩ := (sup_mul_iff _ _ _).mp hwg
  obtain ⟨hgw, hwC⟩ := (sup_mul_iff _ _ _).mp hgCw
  obtain ⟨hwe, hws⟩ := (sup_mul_iff _ _ _).mp hgw
  let Ce := product a.C a.e
  have hCew : Coprime Ce a.w := reverse_coprime ((sup_mul_iff _ _ _).mpr ⟨hwC, hwe⟩)
  have hCeGood : GoodSquarefree S Ce := good_mul hS (c := Ce) rfl hC he hCe
  have hrg : GoodSquarefree S r := good_mul hS (a := a.t) (b := a.s) (c := r) hr ht hs hts
  have hfg : GoodSquarefree S f' := good_mul hS (a := Ce) (b := a.w) (c := f') hf hCeGood hw hCew
  have hpart : (a.t.val * a.s.val) ⊔ (a.C.val * a.e.val) = ⊤ :=
    disjoint_product (reverse_coprime hCt) hte (reverse_coprime hCs) (reverse_coprime hes)
  have hpartw : (a.t.val * a.s.val) ⊔ a.w.val = ⊤ :=
    reverse_coprime ((sup_mul_iff a.w.val a.t.val a.s.val).mpr ⟨hwt, hws⟩)
  have hboth : a.exclusion ⊔ a.twist = ⊤ :=
    (sup_mul_iff (a.t.val * a.s.val) (a.C.val * a.e.val) a.w.val).mpr ⟨hpart, hpartw⟩
  exact ⟨hrg, hfg, (congrArg₂ (· ⊔ ·) hr hf).trans hboth⟩

private theorem qElement_pos {k : Integer} (hk : k ≠ 0) : 0 < qElement k := by
  have he : embedding k ≠ 0 := fun h =>
    hk (embedding_injective (h.trans (map_zero embedding).symm))
  exact pow_pos (norm_pos_iff.mpr he) _

theorem reindex : reindexStatement := by
  intro S a g r f' n₁ n₂ v H L F T cI hS ha hg hr hf hH hL hF hT hcI
  dsimp only [FirstPoissonSpec.columnScale, FirstPoissonSpec.poissonFactor]
  obtain ⟨hrgood, hfgood, hrf⟩ := row_coprimality ha hS hr hf
  have hgq := q_mul hg
  have hrq := q_mul hr
  have hfq : q f' = q a.C * q a.e * q a.w := by
    have he : q (product a.C a.e) = q a.C * q a.e := q_mul rfl
    rw [q_mul (a := product a.C a.e) (b := a.w) hf, he]
  have hkq : qElement a.frequency = q a.d * q a.e * qElement a.h := by
    simp only [RowData.frequency, qElement_mul, norm_generator]
  have hC := q_pos a.C
  have ht := q_pos a.t
  have hd := q_pos a.d
  have he := q_pos a.e
  have hs := q_pos a.s
  have hw := q_pos a.w
  let z₁ := q n₁ * q r * q f' / L
  let z₂ := q n₂ * q r * q f' / L
  have hz₁ : 0 < z₁ := by
    dsimp [z₁]
    exact div_pos (mul_pos (mul_pos (q_pos _) (q_pos _)) (q_pos _)) hL
  have hz₂ : 0 < z₂ := by
    dsimp [z₂]
    exact div_pos (mul_pos (mul_pos (q_pos _) (q_pos _)) (q_pos _)) hL
  refine ⟨hrgood, hfgood, hrf, ?_, ?_, ?_, ?_⟩
  · rw [columnScale, hgq, hrq, hfq, div_div]
    congr 1
    ring
  · rw [poissonFactor, dualScale, columnScale, hgq, hrq]
    field_simp
    <;> ring
  · change dualScale cI T H L F a.C a.d * qElement a.h * q g ^ 2 /
      (q a.e * columnScale L a.C a.t ^ 2 * z₁ * z₂) =
      cI * T * F * qElement a.frequency * q r ^ 2 / (H * L * z₁ * z₂)
    rw [dualScale, columnScale, hgq, hrq, hkq]
    field_simp
    <;> ring
  · intro Φ f CΦ hmajor hCΦ hz₁le hz₂le hnonzero
    change z₁ ≤ 2 * v at hz₁le
    change z₂ ≤ 2 * v at hz₂le
    have hqk : 0 < qElement a.frequency := by
      rw [hkq]
      exact mul_pos (mul_pos hd he) (qElement_pos ha.2.2.2.2.2.2.2.2)
    have hv : 0 ≤ 2 * v := hz₁.le.trans hz₁le
    refine ⟨?_, hqk, ?_⟩
    · have h₁ : q n₁ * (q r * q f') ≤ 2 * v * L := by
        have h := (div_le_iff₀ hL).mp hz₁le
        simpa only [mul_assoc] using h
      exact (le_mul_of_one_le_left (mul_nonneg (q_pos r).le (q_pos f').le)
        (q_one_le n₁)).trans h₁
    · let A := T * F * q r ^ 2
      let p := cI * T * F * qElement a.frequency * q r ^ 2 / (H * L * z₁ * z₂)
      change RadialSpec.profile (fourier f) p ≠ 0 at hnonzero
      have hA : 0 < A := mul_pos (mul_pos hT hF) (pow_pos (q_pos r) _)
      have hp : 0 ≤ p := by
        dsimp [p]
        exact (div_pos (mul_pos (mul_pos (mul_pos (mul_pos hcI hT) hF) hqk)
          (pow_pos (q_pos r) _)) (mul_pos (mul_pos (mul_pos hH hL) hz₁) hz₂)).le
      have hsupp : p ∈ Function.support (RadialSpec.profile (fourier f)) := hnonzero
      have hle := (hmajor.2.2.2.2.2
        ⟨hp, subset_closure hsupp⟩).2
      have hden := mul_pos (mul_pos (mul_pos hH hL) hz₁) hz₂
      have h₁ := (div_le_iff₀ hden).mp hle
      have h₂ : CΦ * (z₁ * z₂) ≤ cI := calc
        _ ≤ CΦ * ((2 * v) * (2 * v)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hz₁le hz₂le hz₂.le hv) hmajor.1.le
        _ = 4 * CΦ * v ^ 2 := by ring
        _ ≤ cI := hCΦ
      have h₃ : cI * (qElement a.frequency * A) ≤ cI * (H * L) := calc
        _ = cI * T * F * qElement a.frequency * q r ^ 2 := by dsimp [A]; ring
        _ ≤ CΦ * (H * L * z₁ * z₂) := h₁
        _ = CΦ * (z₁ * z₂) * (H * L) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (mul_pos hH hL).le
      exact (le_div_iff₀ hA).mpr (le_of_mul_le_mul_left h₃ hcI)

private abbrev Factors (I : NonzeroIdeal) :=
  {p : NonzeroIdeal × NonzeroIdeal // idealMul p = I}

private theorem finite_factors (I : NonzeroIdeal) : Finite (Factors I) := by
  let E := exponentsEquiv I
  exact Finite.of_injective E E.injective

private theorem exists_factor {a b : NonzeroIdeal} (h : b.val ≤ a.val) :
    ∃ c : NonzeroIdeal, product a c = b := by
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr h
  have hn : I ≠ ⊥ := by
    intro hz
    exact b.property (by simp [hI, hz])
  exact ⟨⟨I, hn⟩, Subtype.ext hI.symm⟩

private def divisorPair {a b : NonzeroIdeal} (h : b.val ≤ a.val) : Factors b :=
  ⟨(a, (exists_factor h).choose), (exists_factor h).choose_spec⟩

theorem fiberBound : fiberBoundStatement := by
  intro S v L r f' k
  let A := fiber S v L r f' k
  let B := Factors r × Factors f' × Factors f' × Factors f'
  have hdvd (a : A) : f'.val ≤ a.val.d.val := by
    rw [a.property.2.2.1]
    exact Ideal.mul_le_left.trans (Ideal.mul_le_left.trans a.property.1.2.1)
  let encode (a : A) : B :=
    (⟨(a.val.t, a.val.s), Subtype.ext a.property.2.1.symm⟩,
      ⟨(a.val.C, product a.val.e a.val.w), Subtype.ext (by
        change a.val.C.val * (a.val.e.val * a.val.w.val) = f'.val
        rw [a.property.2.2.1, RowData.twist, mul_assoc])⟩,
      ⟨(a.val.e, product a.val.C a.val.w), Subtype.ext (by
        change a.val.e.val * (a.val.C.val * a.val.w.val) = f'.val
        rw [a.property.2.2.1, RowData.twist, ← mul_assoc, mul_comm a.val.e.val])⟩,
      divisorPair (hdvd a))
  have hinj : Function.Injective encode := by
    intro a b hab
    have ht : a.val.t = b.val.t := congrArg (fun p : B => p.1.val.1) hab
    have hs : a.val.s = b.val.s := congrArg (fun p : B => p.1.val.2) hab
    have hC : a.val.C = b.val.C := congrArg (fun p : B => p.2.1.val.1) hab
    have he : a.val.e = b.val.e := congrArg (fun p : B => p.2.2.1.val.1) hab
    have hd : a.val.d = b.val.d := congrArg (fun p : B => p.2.2.2.val.1) hab
    have hw : a.val.w = b.val.w := by
      have h := congrArg (fun p : B => p.2.1.val.2.val) hab
      change a.val.e.val * a.val.w.val = b.val.e.val * b.val.w.val at h
      rw [he] at h
      exact Subtype.ext (mul_left_cancel₀ b.val.e.property h)
    have hh : a.val.h = b.val.h := by
      have h := a.property.2.2.2.symm.trans b.property.2.2.2
      dsimp [RowData.frequency] at h
      rw [hd, he] at h
      exact mul_left_cancel₀ (mul_ne_zero (fun h => by
        simpa [h] using generator_embedding_ne_zero b.val.d) (fun h => by
        simpa [h] using generator_embedding_ne_zero b.val.e)) h
    apply Subtype.ext
    rcases a with ⟨⟨C₁, t₁, d₁, e₁, s₁, w₁, h₁⟩, ha⟩
    rcases b with ⟨⟨C₂, t₂, d₂, e₂, s₂, w₂, h₂⟩, hb⟩
    exact RowData.mk.injEq .. |>.mpr ⟨hC, ht, hd, he, hs, hw, hh⟩
  letI : Finite (Factors r) := finite_factors r
  letI : Finite (Factors f') := finite_factors f'
  letI : Finite A := Finite.of_injective encode hinj
  refine ⟨Set.finite_coe_iff.mp inferInstance, ?_⟩
  have h := Nat.card_le_card_of_injective encode hinj
  simpa only [B, Nat.card_prod, factor_pairs_card, pow_succ, pow_zero, one_mul, mul_assoc] using h

open private sextic_power_mul sextic_pow_six sextic_one quotient_unit
  good_prime_six good_of_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff
open private group_finite from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFixed
open private not_unit_residue from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

private theorem canonical_residue {moduli : Finset (Ideal Integer)}
    {S : Set (Ideal Integer)} {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (hv : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    {a : NonzeroIdeal} (ha : IsGood S a.val) :
    Represents a (Classical.epsilon (Represents (h := hm) a)) :=
  Classical.epsilon_spec ((ZFixed.representatives moduli S M hm hv hM).2.1 a ha)

private theorem fixed_mul {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (hv : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (ξ : Character M hm) (a b c : NonzeroIdeal)
    (ha : IsGood S a.val) (hb : IsGood S b.val) (hc : IsGood S c.val)
    (hab : c.val = a.val * b.val) :
    fixedValue ξ c = fixedValue ξ a * fixedValue ξ b := by
  classical
  let va := Classical.epsilon (Represents (h := hm) a)
  let vb := Classical.epsilon (Represents (h := hm) b)
  let vc := Classical.epsilon (Represents (h := hm) c)
  have h₁ : Represents a va := canonical_residue hv hM ha
  have h₂ : Represents b vb := canonical_residue hv hM hb
  have h₃ : Represents c vc := canonical_residue hv hM hc
  have he : vc = va * vb := by
    apply Subtype.ext
    apply Units.ext
    change ((vc.val : (Integer ⧸ M.val)ˣ) : Integer ⧸ M.val) =
      ((va.val : (Integer ⧸ M.val)ˣ) : Integer ⧸ M.val) * vb.val
    rw [← h₃, ← h₁, ← h₂, Eis.normalized_generator_mul a b c hab, map_mul]
  change ξ (Additive.ofMul vc) = ξ (Additive.ofMul va) * ξ (Additive.ofMul vb)
  rw [he]
  exact ξ.map_add_eq_mul (Additive.ofMul va) (Additive.ofMul vb)

private theorem good_symbol_nonunit {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {I : NonzeroIdeal} (hI : Good moduli S I) (j : ℤ) (a : Integer) :
    residueSymbolPower 6 I j a = 0 ↔ ¬ IsUnit (Ideal.Quotient.mk I.val a) :=
  Symbols.symbol_nonunit 6 I j a (Or.inr (Or.inr rfl))
    (fun P hp hle => good_prime_six (good_of_le hI hle) hp)

private theorem norm_symbol_of_unit {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {I : NonzeroIdeal} (hI : Good moduli S I) (j : ℤ) (a : Integer)
    (ha : IsUnit (Ideal.Quotient.mk I.val a)) :
    ‖residueSymbolPower 6 I j a‖ = 1 := by
  rw [Symbols.symbol_power_of_unit 6 I j a ha, norm_zpow]
  change ‖sexticSymbol I a‖ ^ j = 1
  rw [Complex.norm_eq_one_of_pow_eq_one (sextic_pow_six hI a ha) (by decide), one_zpow]

private theorem norm_symbol_le_one {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {I : NonzeroIdeal} (hI : Good moduli S I) (j : ℤ) (a : Integer) :
    ‖residueSymbolPower 6 I j a‖ ≤ 1 := by
  by_cases h : IsUnit (Ideal.Quotient.mk I.val a)
  · rw [norm_symbol_of_unit hI j a h]
  · simp [(good_symbol_nonunit hI j a).mpr h]

private theorem symbol_zero_of_not_coprime {moduli : Finset (Ideal Integer)}
    {S : Set (Ideal Integer)} {n f' : NonzeroIdeal} (hn : Good moduli S n)
    (hf : ¬ Coprime n f') : sexticSymbol n (normalizedGenerator f') = 0 := by
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hf
  have hnP := le_sup_left.trans hle
  have hPbot : P ≠ ⊥ := fun hz => n.property (le_bot_iff.mp (hz ▸ hnP))
  have hmem : normalizedGenerator f' ∈ P :=
    (le_sup_right.trans hle : f'.val ≤ P)
      ((generator_spec f').symm ▸ Ideal.mem_span_singleton_self _)
  exact (good_symbol_nonunit hn 1 _).mpr
    ((not_unit_residue n _).mpr ⟨⟨P, hPbot⟩, hP.isPrime, hnP, hmem⟩)

private theorem sextic_mul {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {n : NonzeroIdeal} (hn : Good moduli S n) (a b : Integer) :
    sexticSymbol n (a * b) = sexticSymbol n a * sexticSymbol n b :=
  sextic_power_mul n hn 1 a b

private theorem sextic_pow {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {n : NonzeroIdeal} (hn : Good moduli S n) (a : Integer) (j : ℕ) :
    sexticSymbol n (a ^ j) = sexticSymbol n a ^ j := by
  induction j with
  | zero => simpa [sexticSymbol] using sextic_one n hn 1
  | succ j ih => rw [pow_succ, sextic_mul hn, ih, pow_succ]

private theorem negative_sextic {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {n e : NonzeroIdeal} (hn : Good moduli S n) (hne : Coprime n e) :
    residueSymbolPower 6 n (-1) (normalizedGenerator e) =
      sexticSymbol n (normalizedGenerator e) ^ 5 := by
  have hu := quotient_unit n (normalizedGenerator e) ((generator_spec e).symm ▸ hne)
  have h₆ := sextic_pow_six hn (normalizedGenerator e) hu
  have h₀ : sexticSymbol n (normalizedGenerator e) ≠ 0 :=
    fun hz => by simp [hz] at h₆
  rw [Symbols.symbol_power_of_unit 6 n (-1) (normalizedGenerator e) hu, zpow_neg_one]
  change (sexticSymbol n (normalizedGenerator e))⁻¹ = _
  apply (mul_left_cancel₀ h₀)
  rw [mul_inv_cancel₀ h₀, mul_comm, ← pow_succ]
  exact h₆.symm

private theorem product_coprime_iff {a : RowData} {g r f' n : NonzeroIdeal}
    (hg : g.val = a.common) (hr : r.val = a.exclusion) (hf : f'.val = a.twist) :
    (n.val ⊔ (a.C.val * a.t.val * g.val * a.w.val) = ⊤) ↔ Coprime n r ∧ Coprime n f' := by
  change _ ↔ n.val ⊔ r.val = ⊤ ∧ n.val ⊔ f'.val = ⊤
  rw [hg, hr, hf, RowData.common, RowData.exclusion, RowData.twist]
  simp only [sup_mul_iff]
  tauto

set_option maxHeartbeats 1400000 in
private theorem multiplier_eq : multiplierStatement := by
  classical
  intro moduli S M hm hv hM ξ a g r f' b n v L ha hg hr hf hb hn
  letI : Finite (PrimaryResidues M hm) := group_finite M hm
  dsimp only
  have hgoodn : Good moduli S n := ⟨hv, hn.1⟩
  have hgoodw : Good moduli S a.w := ⟨hv, ha.2.2.2.2.1.1⟩
  have hna := ZCoeff.a_norm moduli S a.w hgoodw ha.2.2.2.2.1.2
  have hχ : ‖fixedValue ξ a.w‖ = 1 := ξ.norm_apply _
  have hnorm (j : ℤ) (z : Integer) := norm_symbol_le_one hgoodw j z
  constructor
  · simp only [norm_mul, norm_pow, hna, hχ, one_mul]
    exact mul_le_one₀
      (mul_le_one₀ (mul_le_one₀
        (pow_le_one₀ (norm_nonneg _) (hnorm 1 _))
        (norm_nonneg _) (hnorm 1 _)) (norm_nonneg _) (hnorm (-1) _))
      (norm_nonneg _) (hnorm 1 _)
  have hex := product_coprime_iff (n := n) hg hr hf
  by_cases hnr : Coprime n r
  · by_cases hnf : Coprime n f'
    · have htest : n.val ⊔ (a.C.val * a.t.val * g.val * a.w.val) = ⊤ := hex.mpr ⟨hnr, hnf⟩
      have hnw : Coprime a.w n :=
        reverse_coprime ((sup_mul_iff _ _ _).mp htest).2
      have hne : Coprime n a.e := by
        change n.val ⊔ f'.val = ⊤ at hnf
        rw [hf, RowData.twist, sup_mul_iff, sup_mul_iff] at hnf
        exact hnf.1.2
      have hgoodb : IsGood S b.val := by
        intro P hP h
        rcases (hv.2.2.1 P hP).2.mul_le.mp (hb ▸ h) with h | h
        · exact hgoodw.2 P hP h
        · exact hgoodn.2 P hP h
      have hgen : normalizedGenerator f' =
          normalizedGenerator a.C * normalizedGenerator a.e * normalizedGenerator a.w := by
        rw [Eis.normalized_generator_mul (product a.C a.e) a.w f' hf,
          Eis.normalized_generator_mul a.C a.e (product a.C a.e) rfl]
      rw [ite_eq_left htest, multiplier, ite_eq_left hnr,
        ZCoeff.a_mul moduli S a.w n b hgoodw hgoodn ha.2.2.2.2.1.2 hn.2 hnw hb,
        fixed_mul hv hM ξ a.w n b hgoodw.2 hgoodn.2 hgoodb hb,
        hgen, RowData.frequency]
      simp only [sexticSymbol] at *
      rw [Symbols.symbol_mul_denominator 6 1 a.w n b _ hb,
        Symbols.symbol_mul_denominator 6 1 a.w n b _ hb,
        Symbols.symbol_mul_denominator 6 (-1) a.w n b _ hb,
        Symbols.symbol_mul_denominator 6 1 a.w n b _ hb]
      rw [negative_sextic hgoodn hne]
      simp only [show residueSymbolPower 6 n 1 = sexticSymbol n from rfl,
        show residueSymbolPower 6 a.w 1 = sexticSymbol a.w from rfl]
      rw [sextic_mul hgoodn, sextic_pow hgoodn]
      simp only [sextic_mul hgoodn, mul_pow]
      ring
    · rw [ite_eq_right (fun hx => hnf (hex.mp hx).2), multiplier, ite_eq_left hnr,
        sextic_mul hgoodn, sextic_pow hgoodn, symbol_zero_of_not_coprime hgoodn hnf]
      simp
  · rw [ite_eq_right (fun hx => hnr (hex.mp hx).1), multiplier, ite_eq_right hnr, mul_zero]

private def divisorEquiv (x : NonzeroIdeal) : inclusionDivisors x ≃ Factors x :=
  Equiv.ofBijective (fun d => divisorPair d.property) (by
    constructor
    · intro a b h
      exact Subtype.ext (congrArg (fun p : Factors x => p.val.1) h)
    · intro p
      have hp : x.val = p.val.1.val * p.val.2.val := (congrArg Subtype.val p.property).symm
      let d : inclusionDivisors x := ⟨p.val.1, by change x.val ≤ p.val.1.val; rw [hp]; exact Ideal.mul_le_left⟩
      refine ⟨d, Subtype.ext (Prod.ext rfl ?_)⟩
      apply Subtype.ext
      apply mul_left_cancel₀ p.val.1.property
      exact (congrArg Subtype.val (divisorPair d.property).property).trans hp)

private theorem count_divisors (x : NonzeroIdeal) :
    Nat.card (inclusionDivisors x) = idealDivisorCount x :=
  (Nat.card_congr (divisorEquiv x)).trans (factor_pairs_card x)

private theorem finite_divisors (x : NonzeroIdeal) : Finite (inclusionDivisors x) :=
  @Finite.of_injective _ _ (finite_factors x) _ (divisorEquiv x).injective

private theorem mobius_abs_le (x : NonzeroIdeal) : |(idealMobius x : ℝ)| ≤ 1 := by
  classical
  unfold idealMobius
  split
  · push_cast
    simp
  · simp

private theorem diagonal_divisor_bound (x : NonzeroIdeal) :
    |∑ᶠ e : inclusionDivisors x, (idealMobius e.val : ℝ) / q e.val|
      ≤ idealDivisorCount x := by
  classical
  letI : Finite (inclusionDivisors x) := finite_divisors x
  letI := Fintype.ofFinite (inclusionDivisors x)
  rw [finsum_eq_sum_of_fintype, ← count_divisors, Nat.card_eq_fintype_card]
  calc
    _ ≤ ∑ e : inclusionDivisors x, |(idealMobius e.val : ℝ) / q e.val| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : inclusionDivisors x, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro e _
      rw [abs_div, abs_of_pos (q_pos e.val)]
      exact (div_le_one (q_pos e.val)).2 ((mobius_abs_le e.val).trans (q_one_le e.val))
    _ = _ := by simp

open private idealFinset idealFinset_linear_bound from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

private theorem ideal_card_linear :
    ∃ K : ℝ, 0 < K ∧ ∀ Y : ℝ, (Nat.card (idealsUpTo Y) : ℝ) ≤ K * Y ⊔ 0 := by
  obtain ⟨K, hK, hcount⟩ := idealFinset_linear_bound
  refine ⟨K, hK, fun Y => ?_⟩
  by_cases hY : 1 ≤ Y
  · haveI := (ZCount.ideals_up_to_finite Y).fintype
    have he : (idealFinset Y).card = Nat.card (idealsUpTo Y) := by
      rw [Nat.card_eq_fintype_card]
      exact Set.Finite.card_toFinset (ZCount.ideals_up_to_finite Y)
    simpa only [he] using (hcount Y hY).trans le_sup_left
  · haveI : IsEmpty (idealsUpTo Y) := ⟨fun x => hY ((q_one_le x.val).trans x.property)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    exact le_sup_right

private theorem abs_finsum_le {A : Type*} [Finite A] (P : A → ℝ) :
    |∑ᶠ a, P a| ≤ ∑ᶠ a, |P a| := by
  classical
  letI := Fintype.ofFinite A
  simp only [finsum_eq_sum_of_fintype]
  exact Finset.abs_sum_le_sum_abs _ _

private theorem finsum_le_embedding {A B : Type*} [Finite B]
    (e : A ↪ B) (P : B → ℝ) (hP : ∀ b, 0 ≤ P b) (Q : A → ℝ)
    (h : ∀ a, Q a ≤ P (e a)) : (∑ᶠ a, Q a) ≤ ∑ᶠ b, P b := by
  classical
  letI : Finite A := Finite.of_injective e e.injective
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  simp only [finsum_eq_sum_of_fintype]
  calc
    _ ≤ ∑ a, P (e a) := Finset.sum_le_sum (fun a _ => h a)
    _ = ∑ b ∈ Finset.univ.map e, P b := (Finset.sum_map _ _ _).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => hP b)

private theorem abs_test_sum {S : Set (Ideal Integer)} {ex : NonzeroIdeal → Prop}
    {ℓ v B R Z : ℝ} {U : ℝ → ℂ} (hℓ : 0 < ℓ) (hv : 0 < v) (hB : 0 ≤ B)
    (hU : ∀ z, ‖U z‖ ≤ B) (hQ : 2 * v * ℓ ≤ Z) (hR : 0 ≤ R)
    (hτ : ∀ x : NonzeroIdeal, q x ≤ Z → (idealDivisorCount x : ℝ) ≤ R)
    (K : ℝ) (hK : ∀ Y : ℝ, (Nat.card (idealsUpTo Y) : ℝ) ≤ K * Y ⊔ 0) :
    |∑ᶠ x : columnIndices S (2 * v * ℓ) ex,
        ‖U (q x.val / ℓ)‖ ^ 2 *
          (∑ᶠ e : inclusionDivisors x.val, (idealMobius e.val : ℝ) / q e.val)|
      ≤ (K * (2 * v * ℓ) ⊔ 0) * (B ^ 2 * R) := by
  classical
  let Y := 2 * v * ℓ
  let cols := columnIndices S Y ex
  let e : cols ↪ idealsUpTo Y := ⟨fun x => ⟨x.val, x.property.2.1⟩,
    fun _ _ h => Subtype.ext (congrArg (fun y : idealsUpTo Y => y.val) h)⟩
  letI : Finite (idealsUpTo Y) := ZCount.ideals_up_to_finite Y
  letI : Finite cols := Finite.of_injective e e.injective
  refine (abs_finsum_le _).trans ?_
  have hsum := finsum_le_embedding e (fun _ => B ^ 2 * R)
    (fun _ => mul_nonneg (sq_nonneg B) hR)
    (fun x => |‖U (q x.val / ℓ)‖ ^ 2 *
      (∑ᶠ d : inclusionDivisors x.val, (idealMobius d.val : ℝ) / q d.val)|) (fun x => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hU _) 2)
        ((diagonal_divisor_bound x.val).trans (hτ x.val (x.property.2.1.trans hQ)))
        (abs_nonneg _) (sq_nonneg _))
  haveI := Fintype.ofFinite (idealsUpTo Y)
  rw [finsum_eq_sum_of_fintype (f := fun _ : idealsUpTo Y => B ^ 2 * R),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right (hK _) (mul_nonneg (sq_nonneg _) hR))

private theorem diagonal_scale {H L F T cI : ℝ} (C t d : NonzeroIdeal)
    (hH : 0 < H) (hL : 0 < L) (hF : 0 < F) :
    poissonFactor H L F C d * dualScale cI T H L F C d * columnScale L C t =
      cI * T / (q C ^ 2 * q t) := by
  have hC := q_pos C
  have ht := q_pos t
  have hd := q_pos d
  unfold poissonFactor dualScale columnScale
  field_simp

private theorem diagonal_term_bound {S : Set (Ideal Integer)} {C t d : NonzeroIdeal}
    {H L F T cI v B R Z K φ : ℝ} {U : ℝ → ℂ}
    (hH : 0 < H) (hL : 0 < L) (hF : 0 < F) (hT : 0 < T) (hcI : 0 < cI)
    (hv : 0 < v) (hB : 0 ≤ B) (hU : ∀ z, ‖U z‖ ≤ B)
    (hQ : 2 * v * L ≤ Z) (hR : 0 ≤ R)
    (hτ : ∀ x : NonzeroIdeal, q x ≤ Z → (idealDivisorCount x : ℝ) ≤ R)
    (hK : 0 < K) (hcount : ∀ Y : ℝ, (Nat.card (idealsUpTo Y) : ℝ) ≤ K * Y ⊔ 0) :
    let ℓ := columnScale L C t
    |poissonFactor H L F C d * dualScale cI T H L F C d * φ *
      (∑ᶠ x : columnIndices S (2 * v * ℓ) (fun n => Coprime n C ∧ Coprime n t),
        ‖U (q x.val / ℓ)‖ ^ 2 *
          (∑ᶠ e : inclusionDivisors x.val, (idealMobius e.val : ℝ) / q e.val))|
      ≤ (2 * v * K * cI * T * |φ| * (B ^ 2 * R)) *
        ((q C)⁻¹ * (q t)⁻¹) := by
  dsimp only
  let ℓ := columnScale L C t
  have hC := q_pos C
  have ht := q_pos t
  have hd := q_pos d
  have hℓ : 0 < ℓ := div_pos hL (mul_pos hC ht)
  have hℓL : ℓ ≤ L := div_le_self hL.le (one_le_mul_of_one_le_of_one_le (q_one_le C) (q_one_le t))
  have hA : 0 ≤ poissonFactor H L F C d := by unfold poissonFactor; positivity
  have hY : 0 ≤ dualScale cI T H L F C d := by unfold dualScale; positivity
  have h := abs_test_sum (S := S) (ex := fun n => Coprime n C ∧ Coprime n t)
    hℓ hv hB hU ((mul_le_mul_of_nonneg_left hℓL (by positivity)).trans hQ)
    hR hτ K hcount
  rw [sup_eq_left.mpr (by positivity : 0 ≤ K * (2 * v * ℓ))] at h
  simp only [abs_mul, abs_of_nonneg hA, abs_of_nonneg hY]
  calc
    _ ≤ poissonFactor H L F C d * dualScale cI T H L F C d * |φ| *
        (K * (2 * v * ℓ) * (B ^ 2 * R)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = (2 * v * K * |φ| * (B ^ 2 * R)) *
        (poissonFactor H L F C d * dualScale cI T H L F C d * ℓ) := by ring
    _ = (2 * v * K * cI * T * |φ| * (B ^ 2 * R)) *
        ((q C ^ 2)⁻¹ * (q t)⁻¹) := by
      rw [diagonal_scale C t d hH hL hF, ← mul_inv, ← div_eq_mul_inv]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact inv_anti₀ hC (by nlinarith [q_one_le C])

private theorem outer_norm_le {S : Set (Ideal Integer)} {v L Z : ℝ}
    (hZ : 2 * v * L ≤ Z) (Ct : outerPairs S v L) :
    q Ct.val.1 ≤ Z ∧ q Ct.val.2 ≤ Z := by
  have hprod := Ct.property.2.2.2.trans hZ
  exact ⟨(le_mul_of_one_le_right (q_pos _).le (q_one_le _)).trans hprod,
    (le_mul_of_one_le_left (q_pos _).le (q_one_le _)).trans hprod⟩

private def outerEmbedding {S : Set (Ideal Integer)} {v L Z : ℝ}
    (hZ : 2 * v * L ≤ Z) :
    outerPairs S v L ↪ idealsUpTo Z × idealsUpTo Z where
  toFun Ct := (⟨Ct.val.1, (outer_norm_le hZ Ct).1⟩,
    ⟨Ct.val.2, (outer_norm_le hZ Ct).2⟩)
  inj' a b h := Subtype.ext (Prod.ext
    (congrArg (fun p : idealsUpTo Z × idealsUpTo Z => p.1.val) h)
    (congrArg (fun p : idealsUpTo Z × idealsUpTo Z => p.2.val) h))

private theorem diagonal_bounded {S : Set (Ideal Integer)} {f : SchwartzMap ℂ ℂ}
    {U : ℝ → ℂ} {v cI T H L F B Z R K P : ℝ}
    (hH : 0 < H) (hL : 0 < L) (hF : 0 < F) (hT : 0 < T) (hcI : 0 < cI)
    (hv : 0 < v) (hB : 0 ≤ B) (hU : ∀ z, ‖U z‖ ≤ B)
    (hZ : 2 * v * L ≤ Z) (hR : 0 ≤ R)
    (hτ : ∀ x : NonzeroIdeal, q x ≤ Z → (idealDivisorCount x : ℝ) ≤ R)
    (hK : 0 < K) (hcount : ∀ Y : ℝ, (Nat.card (idealsUpTo Y) : ℝ) ≤ K * Y ⊔ 0)
    (hP : 0 ≤ P) (hrecip : (∑ᶠ x : idealsUpTo Z, (q x.val)⁻¹) ≤ P) :
    |diagonal S f U v cI T H L F| ≤
      2 * v * K * cI * T * |(RadialSpec.profile (fourier f) 0).re| * B ^ 2 * R ^ 2 * P ^ 2 := by
  classical
  letI : Finite (idealsUpTo Z) := ZCount.ideals_up_to_finite Z
  let E := outerEmbedding (S := S) hZ
  letI : Finite (outerPairs S v L) := Finite.of_injective E E.injective
  let φ := (RadialSpec.profile (fourier f) 0).re
  let A := 2 * v * K * cI * T * |φ| * (B ^ 2 * R)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  unfold diagonal
  refine (abs_finsum_le _).trans ?_
  calc
    _ ≤ ∑ᶠ p : idealsUpTo Z × idealsUpTo Z, (A * R) * ((q p.1.val)⁻¹ * (q p.2.val)⁻¹) := by
      apply finsum_le_embedding E _ (fun p => by positivity)
      intro Ct
      dsimp only
      letI : Finite (inclusionDivisors Ct.val.1) := finite_divisors Ct.val.1
      letI := Fintype.ofFinite (inclusionDivisors Ct.val.1)
      let b := A * ((q Ct.val.1)⁻¹ * (q Ct.val.2)⁻¹)
      have hb : 0 ≤ b := by dsimp [b]; positivity
      refine (abs_finsum_le _).trans ?_
      calc
        _ ≤ ∑ᶠ _ : inclusionDivisors Ct.val.1, b := by
          simp only [finsum_eq_sum_of_fintype]
          exact Finset.sum_le_sum fun d _ => diagonal_term_bound (S := S)
            (C := Ct.val.1) (t := Ct.val.2) (d := d.val) hH hL hF hT hcI hv hB hU hZ hR hτ hK hcount
        _ = (idealDivisorCount Ct.val.1 : ℝ) * b := by
          simp only [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, ← Nat.card_eq_fintype_card, count_divisors]
        _ ≤ R * b := mul_le_mul_of_nonneg_right (hτ _ (outer_norm_le hZ Ct).1) hb
        _ = _ := by
          change R * (A * ((q Ct.val.1)⁻¹ * (q Ct.val.2)⁻¹)) =
            (A * R) * ((q Ct.val.1)⁻¹ * (q Ct.val.2)⁻¹)
          ring
    _ = (A * R) * (∑ᶠ x : idealsUpTo Z, (q x.val)⁻¹) ^ 2 := by
      letI := Fintype.ofFinite (idealsUpTo Z)
      simp only [finsum_eq_sum_of_fintype, ← Finset.mul_sum, Fintype.sum_prod_type,
        ← Finset.sum_mul, pow_two]
    _ ≤ (A * R) * P ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hR)
      apply pow_le_pow_left₀ _ hrecip
      letI := Fintype.ofFinite (idealsUpTo Z)
      rw [finsum_eq_sum_of_fintype]
      exact Finset.sum_nonneg fun x _ => by positivity
    _ = _ := by dsimp [A, φ]; ring

theorem diagonalBound : diagonalBoundStatement := by
  intro I S f cI C₀ hcI hC₀ ε hε
  let v := I.upper
  have hv : 0 < v := I.lower_pos.trans_le I.lower_le_upper
  let δ := ε / (4 * C₀)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, hK, hcount⟩ := ideal_card_linear
  obtain ⟨Kτ, hKτ, hτ⟩ := ZCount.divisor_power_bound 1 δ zero_le_one hδ
  obtain ⟨Kp, hKp, hp⟩ := ZCount.reciprocal_sum_bound
  let Z₀ : ℝ := max 1 (2 * v)
  have hZ₀ : 1 ≤ Z₀ := le_max_left _ _
  have hZ₀p : 0 < Z₀ := zero_lt_one.trans_le hZ₀
  let R₀ := Kτ * Z₀ ^ δ
  let P₀ := Kp * (2 + Z₀) ^ δ / δ
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  have hP₀ : 0 < P₀ := by dsimp [P₀]; positivity
  let φ := (RadialSpec.profile (fourier f) 0).re
  refine ⟨2 * v * K * cI * (|φ| + 1) * R₀ ^ 2 * P₀ ^ 2, by positivity, ?_⟩
  intro D H L F T hD hH hL hF _ hLF hT U B hB hU
  have hD₀ : 0 ≤ D := by linarith
  have hDpow : 1 ≤ D ^ C₀ := Real.one_le_rpow (by linarith) (by linarith)
  have hLD : L ≤ D ^ C₀ :=
    (le_mul_of_one_le_right (zero_le_one.trans hL) hF).trans (hLF.trans hT)
  let Z := Z₀ * D ^ C₀
  let b := D ^ (C₀ * δ)
  have hb : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  have hZ : 2 * v * L ≤ Z :=
    mul_le_mul (le_max_right _ _) hLD (zero_le_one.trans hL) hZ₀p.le
  have hZ1 : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hZ₀ hDpow
  have hτ' (x : NonzeroIdeal) (hx : q x ≤ Z) :
      (idealDivisorCount x : ℝ) ≤ R₀ * b := by
    calc
      _ ≤ Kτ * q x ^ δ := by simpa only [Real.rpow_one] using hτ x
      _ ≤ Kτ * Z ^ δ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (q_pos x).le hx hδ.le) hKτ.le
      _ = _ := by dsimp [Z, R₀, b]; rw [Real.mul_rpow hZ₀p.le (by positivity),
        ← Real.rpow_mul hD₀, mul_assoc]
  have hp' : (∑ᶠ x : idealsUpTo Z, (q x.val)⁻¹) ≤ P₀ * b := by
    have hsum := hp Z hZ1
    have hlog := Real.log_le_rpow_div (x := 2 + Z) (by linarith) hδ
    have hcut : 2 + Z ≤ (2 + Z₀) * D ^ C₀ := by
      dsimp [Z]
      nlinarith
    calc
      _ ≤ Kp * Real.log (2 + Z) := hsum
      _ ≤ Kp * ((2 + Z) ^ δ / δ) := mul_le_mul_of_nonneg_left hlog hKp.le
      _ ≤ Kp * (((2 + Z₀) * D ^ C₀) ^ δ / δ) := by
        gcongr
      _ = _ := by
        dsimp [P₀, b]
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hD₀]
        ring
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one
    ((le_mul_of_one_le_right (zero_le_one.trans hL) hF).trans hLF |>.trans' hL)
  have hb4 : b ^ (4 : ℕ) = D ^ ε := by
    dsimp [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD₀]
    congr 1
    push_cast
    dsimp [δ]
    field_simp
  calc
    _ ≤ 2 * v * K * cI * T * |φ| * B ^ 2 * (R₀ * b) ^ 2 * (P₀ * b) ^ 2 :=
      diagonal_bounded (zero_lt_one.trans_le hH) (zero_lt_one.trans_le hL)
        (zero_lt_one.trans_le hF) hTpos (zero_lt_one.trans_le hcI)
        hv hB hU hZ (by positivity) hτ' hK hcount (by positivity) hp'
    _ = 2 * v * K * cI * |φ| * R₀ ^ 2 * P₀ ^ 2 * D ^ ε * T * B ^ 2 := by
      rw [← hb4]
      ring
    _ ≤ _ := by
      gcongr
      linarith

open private elementsInDisk elementsInDisk_finite from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

private theorem finite_frequency_range (X : ℝ) :
    ({k : Integer | qElement k ≤ X} : Set Integer).Finite := by
  apply (elementsInDisk_finite (Real.sqrt X)).subset
  intro k hk
  change ‖embedding k‖ ≤ Real.sqrt X
  change ‖embedding k‖ ^ 2 ≤ X at hk
  exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hk)).mpr hk

private theorem finite_transformed_rows (S : Set (Ideal Integer)) (v H L F T : ℝ)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hF : 0 < F) (hT : 0 < T) :
    Finite (transformedRows S v H L F T) := by
  classical
  let R := idealsUpTo (2 * v * L)
  let K : Set Integer := {k | qElement k ≤ H * L / (T * F)}
  letI : Finite R := ZCount.ideals_up_to_finite _
  letI : Finite K := finite_frequency_range _
  let index (a : transformedRows S v H L F T) : R × R × K :=
    (⟨a.val.2.1, (le_mul_of_one_le_right (q_pos _).le (q_one_le _)).trans a.property.2.1⟩,
     ⟨a.val.2.2, (le_mul_of_one_le_left (q_pos _).le (q_one_le _)).trans a.property.2.1⟩,
     ⟨a.val.1.frequency, a.property.2.2.2.trans
        (div_le_div_of_nonneg_left (mul_nonneg hH hL) (by positivity)
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (q_one_le _))))⟩)
  let B := fun i : R × R × K => fiber S v L i.1.val i.2.1.val i.2.2.val
  letI (i : R × R × K) : Finite (B i) :=
    (fiberBound S v L i.1.val i.2.1.val i.2.2.val).1
  let e : transformedRows S v H L F T → Σ i : R × R × K, B i :=
    fun a => ⟨index a, ⟨a.val.1, a.property.1⟩⟩
  apply Finite.of_injective e
  intro a b h
  have h₁ := congrArg (fun p : Σ i : R × R × K, B i => p.2.val) h
  have h₂ := congrArg (fun p : Σ i : R × R × K, B i => p.1.1.val) h
  have h₃ := congrArg (fun p : Σ i : R × R × K, B i => p.1.2.1.val) h
  exact Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃))

private theorem phase_expansion {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (hv : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (ξ₁ : Character M hm) :
    ∃ c : Character M hm → ℂ, (∀ ξ, ‖c ξ‖ ≤ 1) ∧
      ∀ (b c' : NonzeroIdeal) (v u : PrimaryResidues M hm),
        IsGood S b.val → IsGood S c'.val → Represents b v → Represents c' u →
        fixedValue ξ₁ b * star (fixedValue ξ₁ c') * PairSpec.phaseAt S (u / v) =
          ∑ᶠ ξ, c ξ * (fixedValue ξ b * star (fixedValue ξ c')) := by
  classical
  letI : Finite (PrimaryResidues M hm) := group_finite M hm
  letI : Finite (Additive (PrimaryResidues M hm)) := group_finite M hm
  obtain ⟨G, R, hG, _, _, hnorm, _⟩ := ZFixed.phases moduli S M hm hv hM
  let F : PrimaryResidues M hm → ℂ := fun v => ξ₁ (Additive.ofMul v) * G v⁻¹
  obtain ⟨a, ha, hex⟩ := ZFixed.expansion moduli S M hm hv hM F 1 (fun v => by
    simp only [F, norm_mul, hnorm, ξ₁.norm_apply, mul_one, le_refl])
  refine ⟨a, ha, ?_⟩
  intro b c v u hb hc hv' hu'
  have hr (n : NonzeroIdeal) (z : PrimaryResidues M hm)
      (hn : IsGood S n.val) (hz : Represents n z) (ξ : Character M hm) :
      fixedValue ξ n = ξ (Additive.ofMul z) := by
    unfold fixedValue
    have hcan := canonical_residue hv hM hn (hm := hm)
    have he : Classical.epsilon (Represents (h := hm) n) = z :=
      Subtype.ext (Units.ext (hcan.symm.trans hz))
    rw [he]
  have hp : PairSpec.phaseAt S (u / v) = G (u / v) := by
    unfold PairSpec.phaseAt
    exact (hG _ _ (Classical.epsilon_spec ((ZFixed.representatives moduli S M hm hv hM).2.2 _)).1
      (Classical.epsilon_spec ((ZFixed.representatives moduli S M hm hv hM).2.2 _)).2).symm
  have hchar (ξ : Character M hm) :
      ξ (Additive.ofMul (v / u)) = ξ (Additive.ofMul v) * star (ξ (Additive.ofMul u)) := by
    rw [div_eq_mul_inv]
    change ξ (Additive.ofMul v + -Additive.ofMul u) = _
    rw [ξ.map_add_eq_mul, ξ.map_neg_eq_inv]
    congr 1
    exact Complex.inv_eq_conj (ξ.norm_apply _)
  simpa only [F, hchar, inv_div, hr b v hb hv', hr c u hc hu', hp, mul_assoc] using (hex (v / u))

private theorem normalize_pair_test {ℓ : ℝ} (g b c : NonzeroIdeal) (hℓ : 0 < ℓ)
    (U : ℝ → ℂ) :
    ((Real.sqrt (q b * q c))⁻¹ : ℝ) *
      (U (q g * q b / ℓ) * star (U (q g * q c / ℓ))) =
    (q g / ℓ : ℝ) *
      (normalizedTest U (q g * q b / ℓ) * star (normalizedTest U (q g * q c / ℓ))) := by
  have hg := q_pos g
  have hb := q_pos b
  have hc := q_pos c
  have hz := Real.sqrt_pos.2 (div_pos hg hℓ)
  have hb' := Real.sqrt_pos.2 hb
  have hc' := Real.sqrt_pos.2 hc
  unfold normalizedTest
  rw [Real.sqrt_mul hb.le, mul_div_right_comm (q g) (q b) ℓ,
    mul_div_right_comm (q g) (q c) ℓ,
    Real.sqrt_mul (div_nonneg hg.le hℓ.le), Real.sqrt_mul (div_nonneg hg.le hℓ.le)]
  have hs : (Real.sqrt (q b) * Real.sqrt (q c))⁻¹ =
      (q g / ℓ) * ((Real.sqrt (q g / ℓ) * Real.sqrt (q b))⁻¹ *
        (Real.sqrt (q g / ℓ) * Real.sqrt (q c))⁻¹) := by
    let x := Real.sqrt (q g / ℓ)
    change (Real.sqrt (q b) * Real.sqrt (q c))⁻¹ =
      (q g / ℓ) * ((x * Real.sqrt (q b))⁻¹ * (x * Real.sqrt (q c))⁻¹)
    have hx : q g / ℓ = x ^ 2 := (Real.sq_sqrt (div_nonneg hg.le hℓ.le)).symm
    rw [hx]
    have hx' : x ≠ 0 := hz.ne'
    field_simp
  have hsreal (z : ℝ) : star (z : ℂ) = (z : ℂ) := RCLike.conj_ofReal z
  simp only [star_mul, hsreal]
  rw [hs]
  push_cast
  ring

private theorem squarefree_factor {g b x : NonzeroIdeal}
    (hx : x.val = g.val * b.val) (hs : Squarefree x) :
    Squarefree g ∧ Squarefree b ∧ Coprime g b := by
  classical
  have hval (P : Ideal Integer) :
      idealValuation P x = idealValuation P g + idealValuation P b := by
    change Eis.idealValuation P x = Eis.idealValuation P g + Eis.idealValuation P b
    rw [valuation_eq_count, hx, normalizedFactors_mul g.property b.property,
      Multiset.count_add, ← valuation_eq_count, ← valuation_eq_count]
  refine ⟨fun P => (Nat.le_add_right _ _).trans ((hval P) ▸ hs P),
    fun P => (Nat.le_add_left _ _).trans ((hval P) ▸ hs P), ?_⟩
  change g.val ⊔ b.val = ⊤
  by_contra h
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ h
  have hgbot : g.val ≤ P := le_sup_left.trans hle
  have hbbot : b.val ≤ P := le_sup_right.trans hle
  let p : NonzeroIdeal := ⟨P, fun he => g.property (le_bot_iff.mp (he ▸ hgbot))⟩
  have hgp := (val_pos_iff p g hP.isPrime).mpr hgbot
  have hbp := (val_pos_iff p b hP.isPrime).mpr hbbot
  change 0 < idealValuation P g at hgp
  change 0 < idealValuation P b at hbp
  have hS := hs P
  rw [hval] at hS
  omega

private theorem good_factor {S : Set (Ideal Integer)} {g b x : NonzeroIdeal}
    (hx : x.val = g.val * b.val) (hs : GoodSquarefree S x) :
    GoodSquarefree S g ∧ GoodSquarefree S b ∧ Coprime g b := by
  obtain ⟨hg, hb, hcop⟩ := squarefree_factor hx hs.2
  exact ⟨⟨fun P hP h => hs.1 P hP ((hx.le.trans Ideal.mul_le_left).trans h), hg⟩,
    ⟨fun P hP h => hs.1 P hP ((hx.le.trans Ideal.mul_le_right).trans h), hb⟩, hcop⟩

private def commonDivisor (b c : NonzeroIdeal) : NonzeroIdeal :=
  ⟨b.val ⊔ c.val, fun h => b.property (le_bot_iff.mp
    ((show b.val ≤ b.val ⊔ c.val from le_sup_left).trans h.le))⟩

private theorem common_remainders (x y : NonzeroIdeal) :
    ∃ b c : NonzeroIdeal, x.val = (commonDivisor x y).val * b.val ∧
      y.val = (commonDivisor x y).val * c.val ∧ Coprime b c := by
  let g := commonDivisor x y
  obtain ⟨b, hb⟩ := exists_factor (a := g) (b := x) le_sup_left
  obtain ⟨c, hc⟩ := exists_factor (a := g) (b := y) le_sup_right
  have hx : x.val = g.val * b.val := (congrArg Subtype.val hb).symm
  have hy : y.val = g.val * c.val := (congrArg Subtype.val hc).symm
  refine ⟨b, c, hx, hy, ?_⟩
  change b.val ⊔ c.val = ⊤
  apply mul_left_cancel₀ g.property
  rw [Ideal.mul_sup, ← hx, ← hy, Ideal.mul_top]
  rfl

private theorem coprime_indicator (b c : NonzeroIdeal) :
    (if Coprime b c then (1 : ℂ) else 0) =
      ∑ᶠ w : inclusionDivisors (commonDivisor b c), (idealMobius w.val : ℂ) := by
  classical
  let g := commonDivisor b c
  letI : Finite (inclusionDivisors g) := finite_divisors g
  have he : (∑ᶠ w : inclusionDivisors g, idealMobius w.val) =
      if g.val = ⊤ then 1 else 0 := by
    refine (finsum_set_coe_eq_finsum_mem (f := idealMobius) (inclusionDivisors g)).trans ?_
    rw [finsum_mem_def]
    simpa only [Set.indicator_apply, inclusionDivisors, Set.mem_setOf_eq] using Eis.mobius_divisor_sum g
  letI := Fintype.ofFinite (inclusionDivisors g)
  simp only [finsum_eq_sum_of_fintype] at he ⊢
  rw [← Int.cast_sum, he]
  change (if g.val = ⊤ then (1 : ℂ) else 0) = _
  split <;> simp_all

open private mobius_eq_factors from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

private theorem mobius_mul_squarefree {g b x : NonzeroIdeal}
    (hx : x.val = g.val * b.val) (hs : Squarefree x) :
    idealMobius x = idealMobius g * idealMobius b := by
  classical
  have hn (I : NonzeroIdeal) (h : Squarefree I) : (normalizedFactors I.val).Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro P
    rw [← valuation_eq_count]
    exact h P
  obtain ⟨hg, hb, _⟩ := squarefree_factor hx hs
  rw [mobius_eq_factors, mobius_eq_factors g, mobius_eq_factors b,
    ite_eq_left (hn x hs), ite_eq_left (hn g hg), ite_eq_left (hn b hb), hx,
    normalizedFactors_mul g.property b.property, Multiset.card_add, pow_add]

private theorem mobius_norm_one {g : NonzeroIdeal} (hg : Squarefree g) :
    ‖(idealMobius g : ℂ)‖ = 1 := by
  classical
  have hn : (normalizedFactors g.val).Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro P
    rw [← valuation_eq_count]
    exact hg P
  rw [mobius_eq_factors, ite_eq_left hn]
  push_cast
  simp

private theorem mul_star_of_norm_one {a : ℂ} (ha : ‖a‖ = 1) :
    a * star a = 1 := by
  have hne : a ≠ 0 := by
    intro hz
    simp [hz] at ha
  change a * (starRingEnd ℂ) a = 1
  rw [← Complex.inv_eq_conj ha, mul_inv_cancel₀ hne]

private theorem common_symbol_square {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {g : NonzeroIdeal} (hg : Good moduli S g) (k : Integer) :
    star (sexticSymbol g k) * sexticSymbol g k =
      if principal k ⊔ g.val = ⊤ then 1 else 0 := by
  classical
  by_cases h : principal k ⊔ g.val = ⊤
  · rw [ite_eq_left h, mul_comm]
    exact mul_star_of_norm_one (norm_symbol_of_unit hg 1 k
      (quotient_unit g k (reverse_coprime h)))
  · rw [ite_eq_right h]
    have hu := good_symbol_nonunit hg 1 k
    change star (residueSymbolPower 6 g 1 k) * residueSymbolPower 6 g 1 k = 0
    have hzero := hu.mpr (by
      rw [not_unit_residue]
      obtain ⟨P, hp, hle⟩ := Ideal.exists_le_maximal _ h
      have hgP : g.val ≤ P := le_sup_right.trans hle
      refine ⟨⟨P, fun hP => g.property (le_bot_iff.mp (hgP.trans hP.le))⟩,
        hp.isPrime, hgP, ?_⟩
      have hh : principal k ≤ P := le_sup_left.trans hle
      rwa [principal, Ideal.span_singleton_le_iff_mem] at hh)
    rw [hzero, mul_zero]

private theorem columnFactor_norm_le_one {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3} (ξ : Character M hm)
    {C t d x : NonzeroIdeal} (hx : Good moduli S x) (y : Integer) :
    ‖columnFactorValue ξ C t d y x‖ ≤ 1 := by
  classical
  letI : Finite (PrimaryResidues M hm) := group_finite M hm
  by_cases h : Coprime x t
  · rw [columnFactorValue, ite_eq_left h]
    have hμ : ‖(idealMobius x : ℂ)‖ ≤ 1 := by
      change ‖((idealMobius x : ℝ) : ℂ)‖ ≤ 1
      simpa only [Complex.norm_real, Real.norm_eq_abs] using mobius_abs_le x
    have hχ : ‖fixedValue ξ x‖ = 1 := ξ.norm_apply _
    simp only [norm_mul, norm_pow, norm_star, hχ, mul_one]
    exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ hμ (norm_nonneg _) (norm_symbol_le_one hx 1 _))
      (by positivity) (pow_le_one₀ (norm_nonneg _) (norm_symbol_le_one hx 1 _)))
      (norm_nonneg _) (norm_symbol_le_one hx 1 _)
  · simp [columnFactorValue, h]

private theorem original_radial_summable {Φ : ℝ → ℝ} {f : SchwartzMap ℂ ℂ} {CΦ Y : ℝ}
    (hf : BandlimitedMajorant Φ f CΦ) (hY : 0 < Y) :
    Summable fun y : Integer => |Φ (qElement y / Y)| := by
  let r := Real.sqrt Y⁻¹
  have hr : 0 < r := Real.sqrt_pos.2 (inv_pos.2 hY)
  have hs := (Poisson.dilatedClass 1 one_ne_zero f 0 r hr).1
  have harg (y : Integer) :
      normSquared (r • (0 + (1 : ℂ) * embedding y)) = qElement y / Y := by
    simp only [one_mul, zero_add, normSquared, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      mul_pow, r, Real.sq_sqrt (inv_nonneg.mpr hY.le), qElement, PairSpec.integralNorm]
    ring
  simpa only [hf.2.2.2.2.1, harg, Complex.norm_real, Real.norm_eq_abs] using hs

private theorem finite_columns (S : Set (Ideal Integer)) (X : ℝ) (P : NonzeroIdeal → Prop) :
    Finite (columnIndices S X P) := by
  letI : Finite (idealsUpTo X) := ZCount.ideals_up_to_finite X
  exact Finite.of_injective
    (fun a : columnIndices S X P => (⟨a.val, a.property.2.1⟩ : idealsUpTo X))
    (fun _ _ h => Subtype.ext (congrArg (fun a : idealsUpTo X => a.val) h))

private theorem expanded_row_pair {A Φ : Type*} [Fintype A]
    (w : Φ → ℝ) (P : A → Φ → ℂ) (B : A → ℝ) (hB : ∀ a, 0 ≤ B a)
    (hP : ∀ a y, ‖P a y‖ ≤ B a) (hw : Summable fun y => |w y|) :
    (∑' y, w y * ‖∑ a, P a y‖ ^ 2) =
      (∑ a : A, ∑ b : A, ∑' y, (w y : ℂ) * (P a y * star (P b y))).re := by
  have hs (a b : A) : Summable (fun y => (w y : ℂ) * (P a y * star (P b y))) := by
    apply Summable.of_norm_bounded (g := fun y => (B a * B b) * |w y|) (hw.mul_left _)
    intro y
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
    rw [mul_comm (B a * B b)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hP a y) (hP b y) (norm_nonneg _) (hB a)) (abs_nonneg _)
  have hinner (a : A) :
      (∑ b : A, ∑' y, (w y : ℂ) * (P a y * star (P b y))) =
        ∑' y, ∑ b : A, (w y : ℂ) * (P a y * star (P b y)) :=
    (Summable.tsum_finsetSum (s := Finset.univ) (fun b _ => hs a b)).symm
  have hs' (a : A) : Summable fun y => ∑ b : A, (w y : ℂ) * (P a y * star (P b y)) :=
    summable_sum (s := Finset.univ) (fun b _ => hs a b)
  simp_rw [hinner]
  rw [← Summable.tsum_finsetSum (s := Finset.univ) (fun a _ => hs' a)]
  let J (y : Φ) : ℂ := ∑ a : A, ∑ b : A, (w y : ℂ) * (P a y * star (P b y))
  have hJ : Summable J := summable_sum (s := Finset.univ) (fun a _ => hs' a)
  change _ = (∑' y, J y).re
  calc
    _ = ∑' y, (J y).re := by
      apply tsum_congr
      intro y
      have he : J y = (w y : ℂ) * ((∑ a : A, P a y) * star (∑ b : A, P b y)) := by
        dsimp only [J]
        simp only [mul_assoc, ← Finset.mul_sum, ← star_sum]
        rw [← Finset.sum_mul]
      rw [he]
      have hnorm := Complex.mul_conj' (∑ a : A, P a y)
      change (∑ a : A, P a y) * star (∑ a : A, P a y) = _ at hnorm
      rw [hnorm, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    _ = _ := (Complex.re_tsum hJ).symm

open private sextic_inv from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Pair

private def columnTwist (C d b : NonzeroIdeal) : ℂ :=
  sexticSymbol b (normalizedGenerator C) ^ 4 * sexticSymbol b (normalizedGenerator d)

private theorem columnFactor_extract {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (hv : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (ξ : Character M hm) {C t d g b x : NonzeroIdeal}
    (hg : GoodSquarefree S g) (hb : GoodSquarefree S b) (hx : GoodSquarefree S x)
    (hprod : x.val = g.val * b.val) (ht : Coprime x t) (y : Integer) :
    columnFactorValue ξ C t d y x =
      ((idealMobius g : ℂ) * fixedValue ξ g * columnTwist C d g) *
      ((idealMobius b : ℂ) * fixedValue ξ b * columnTwist C d b) *
      star (sexticSymbol g y) * star (sexticSymbol b y) := by
  rw [columnFactorValue, ite_eq_left ht, mobius_mul_squarefree hprod hx.2,
    fixed_mul hv hM ξ g b x hg.1 hb.1 hx.1 hprod]
  simp only [columnTwist, sexticSymbol, Symbols.symbol_mul_denominator 6 1 g b x _ hprod,
    Int.cast_mul, star_mul, mul_pow]
  ring

private theorem column_pair_extract {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (hv : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (ξ : Character M hm) {C t d g b c x₁ x₂ : NonzeroIdeal}
    (hg : GoodSquarefree S g) (hb : GoodSquarefree S b) (hc : GoodSquarefree S c)
    (hx₁ : GoodSquarefree S x₁) (hx₂ : GoodSquarefree S x₂)
    (h₁ : x₁.val = g.val * b.val) (h₂ : x₂.val = g.val * c.val)
    (ht₁ : Coprime x₁ t) (ht₂ : Coprime x₂ t)
    (hgC : Coprime g C) (hCd : C.val ≤ d.val) (y : Integer) :
    columnFactorValue ξ C t d y x₁ * star (columnFactorValue ξ C t d y x₂) =
      (fixedValue ξ b * columnTwist C d b) *
      star (fixedValue ξ c * columnTwist C d c) *
      (PairSpec.coefficient false b * star (PairSpec.coefficient false c)) *
      (if principal y ⊔ g.val = ⊤ then PairSpec.pairing b c (-1) y else 0) := by
  classical
  letI : Finite (PrimaryResidues M hm) := group_finite M hm
  let A := (idealMobius g : ℂ) * fixedValue ξ g * columnTwist C d g
  have hgoodg : Good moduli S g := ⟨hv, hg.1⟩
  have hd : Coprime g d := top_unique (hgC ▸ sup_le_sup_left hCd _)
  have hA : A * star A = 1 := by
    apply mul_star_of_norm_one
    have hC := norm_symbol_of_unit hgoodg 1 (normalizedGenerator C)
      (quotient_unit g _ (by rwa [generator_spec]))
    have hd' := norm_symbol_of_unit hgoodg 1 (normalizedGenerator d)
      (quotient_unit g _ (by rwa [generator_spec]))
    change ‖sexticSymbol g (normalizedGenerator C)‖ = 1 at hC
    change ‖sexticSymbol g (normalizedGenerator d)‖ = 1 at hd'
    have hξ : ‖fixedValue ξ g‖ = 1 := ξ.norm_apply _
    simp only [A, columnTwist, norm_mul, norm_pow, mobius_norm_one hg.2, hξ,
      hC, hd', one_pow, mul_one]
  have hs := common_symbol_square hgoodg y
  rw [columnFactor_extract hv hM ξ hg hb hx₁ h₁ ht₁,
    columnFactor_extract hv hM ξ hg hc hx₂ h₂ ht₂]
  change A * _ * _ * _ * star (A * _ * _ * _) = _
  rw [show (if principal y ⊔ g.val = ⊤ then PairSpec.pairing b c (-1) y else 0) =
      (if principal y ⊔ g.val = ⊤ then (1 : ℂ) else 0) * PairSpec.pairing b c (-1) y by
    split <;> simp]
  rw [← hs]
  simp only [PairSpec.pairing, PairSpec.coefficient, Bool.false_eq_true, ite_false,
    sextic_inv b ⟨hv, hb.1⟩ y, sextic_inv c ⟨hv, hc.1⟩ y, star_mul, star_star]
  calc
    _ = (A * star A) * ((fixedValue ξ b * columnTwist C d b) *
        star (fixedValue ξ c * columnTwist C d c) *
        ((idealMobius b : ℂ) * star (idealMobius c : ℂ)) *
        (star (sexticSymbol g y) * sexticSymbol g y *
          (star (sexticSymbol b y) * sexticSymbol c y))) := by simp only [star_mul]; ring
    _ = _ := by simp only [hA, one_mul, star_mul]

open Classical in
private theorem apply_pair_to_columns {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (hv : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (ξ : Character M hm) {C t d g b c x₁ x₂ : NonzeroIdeal}
    (hg : GoodSquarefree S g) (hb : GoodSquarefree S b) (hc : GoodSquarefree S c)
    (hx₁ : GoodSquarefree S x₁) (hx₂ : GoodSquarefree S x₂)
    (h₁ : x₁.val = g.val * b.val) (h₂ : x₂.val = g.val * c.val)
    (ht₁ : Coprime x₁ t) (ht₂ : Coprime x₂ t)
    (hgC : Coprime g C) (hCd : C.val ≤ d.val)
    (hbc : Coprime b c) (hbg : Coprime b g) (hcg : Coprime c g)
    {Φ : ℝ → ℝ} {f : SchwartzMap ℂ ℂ} {CΦ Y : ℝ}
    (hf : BandlimitedMajorant Φ f CΦ) (hY : 0 < Y)
    (v u : PrimaryResidues M hm) (hv' : Represents b v) (hu' : Represents c u) :
    (∑' y : Integer, (Φ (qElement y / Y) : ℂ) *
      (columnFactorValue ξ C t d y x₁ * star (columnFactorValue ξ C t d y x₂))) =
      ((Y / Real.sqrt (q b * q c) : ℝ) : ℂ) *
      (fixedValue ξ b * star (fixedValue ξ c) * PairSpec.phaseAt S (u / v)) *
      (aValue b * star (aValue c) * (columnTwist C d b * star (columnTwist C d c))) *
      ∑ᶠ e : NonzeroIdeal, if g.val ≤ e.val then
        ((idealMobius e : ℂ) / (idealNorm e : ℂ)) *
          PairSpec.pairing b c (-1) (normalizedGenerator e) *
          (∑' h : Integer, PairSpec.pairing b c 1 h *
            RadialSpec.profile (fourier f) (Y * qElement h / (q b * q c * q e)))
        else 0 := by
  classical
  let T := (fixedValue ξ b * columnTwist C d b) * star (fixedValue ξ c * columnTwist C d c)
  let A := PairSpec.coefficient false b * star (PairSpec.coefficient false c)
  let P (y : Integer) := if principal y ⊔ g.val = ⊤ then
    PairSpec.pairing b c (-1) y * (Φ (qElement y / Y) : ℂ) else 0
  have he : (∑' y : Integer, (Φ (qElement y / Y) : ℂ) *
      (columnFactorValue ξ C t d y x₁ * star (columnFactorValue ξ C t d y x₂))) =
      T * (A * ∑' y : Integer, P y) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    apply tsum_congr
    intro y
    rw [column_pair_extract hv hM ξ hg hb hc hx₁ hx₂ h₁ h₂ ht₁ ht₂ hgC hCd]
    change _ = T * (A * P y)
    by_cases hy : principal y ⊔ g.val = ⊤ <;> simp [P, T, A, hy, star_mul] <;> ring
  rw [he]
  have hp := Pair.interchange moduli S b c g ⟨hv, hb.1⟩ ⟨hv, hc.1⟩ ⟨hv, hg.1⟩
    hb.2 hc.2 hbc hbg hcg M hm hM v u hv' hu' false Y hY (fun z => (Φ z : ℂ)) f hf.2.2.2.2.1
  dsimp only [PairSpec.exponent, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at hp
  change A * (∑' y, P y) = _ at hp
  rw [hp]
  simp [T, PairSpec.coefficient, PairSpec.exponent, qElement, star_mul, Complex.ofReal_div]
  ring

private theorem row_weight_bound {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (hv : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (ξ : Character M hm) {a : RowData} {v L : ℝ} (ha : a.admissible S v L)
    (c : ℂ) (hc : ‖c‖ ≤ 1) :
    ‖c * (idealMobius a.e : ℂ) * (idealMobius a.w : ℂ) *
      (extractedFactor ξ a a.w * star (extractedFactor ξ a a.w))‖ ≤ 1 := by
  letI : Finite (PrimaryResidues M hm) := group_finite M hm
  have hgood : Good moduli S a.w := ⟨hv, ha.2.2.2.2.1.1⟩
  have hξ : ‖fixedValue ξ a.w‖ = 1 := ξ.norm_apply _
  have hnorm : ‖extractedFactor ξ a a.w‖ ≤ 1 := by
    simp only [extractedFactor, norm_mul, norm_pow, hξ, mul_one,
      ZCoeff.a_norm moduli S a.w hgood ha.2.2.2.2.1.2, one_mul]
    exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀
      (pow_le_one₀ (norm_nonneg _) (norm_symbol_le_one hgood 1 _))
      (norm_nonneg _) (norm_symbol_le_one hgood 1 _))
      (norm_nonneg _) (norm_symbol_le_one hgood (-1) _))
      (norm_nonneg _) (norm_symbol_le_one hgood 1 _)
  have hμ (i : NonzeroIdeal) : ‖(idealMobius i : ℂ)‖ ≤ 1 := by
    change ‖((idealMobius i : ℝ) : ℂ)‖ ≤ 1
    simpa only [Complex.norm_real, Real.norm_eq_abs] using mobius_abs_le i
  simp only [norm_mul, norm_star]
  exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ hc (norm_nonneg _) (hμ _)) (norm_nonneg _) (hμ _))
    (by positivity) (mul_le_one₀ hnorm (norm_nonneg _) hnorm)

open Classical in
private theorem multiplier_pair_extract {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (hv : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (ξ : Character M hm) {a : RowData} {v L : ℝ} (ha : a.admissible S v L)
    {g r f' b₁ b₂ n₁ n₂ : NonzeroIdeal}
    (hg : g.val = a.common) (hr : r.val = a.exclusion) (hf : f'.val = a.twist)
    (hb₁ : b₁.val = a.w.val * n₁.val) (hb₂ : b₂.val = a.w.val * n₂.val)
    (hn₁ : GoodSquarefree S n₁) (hn₂ : GoodSquarefree S n₂) :
    ((if n₁.val ⊔ (a.C.val * a.t.val * g.val * a.w.val) = ⊤ then extractedFactor ξ a b₁ else 0) *
      star (if n₂.val ⊔ (a.C.val * a.t.val * g.val * a.w.val) = ⊤ then extractedFactor ξ a b₂ else 0)) =
    (extractedFactor ξ a a.w * star (extractedFactor ξ a a.w)) *
      (multiplier ξ r f' a.frequency n₁ * star (multiplier ξ r f' a.frequency n₂)) := by
  classical
  have h₁ := (multiplier_eq moduli S M hm hv hM ξ a g r f' b₁ n₁ v L
    ha hg hr hf hb₁ hn₁).2
  have h₂ := (multiplier_eq moduli S M hm hv hM ξ a g r f' b₂ n₂ v L
    ha hg hr hf hb₂ hn₂).2
  change (if _ then extractedFactor ξ a b₁ else 0) =
    extractedFactor ξ a a.w * multiplier ξ r f' a.frequency n₁ at h₁
  change (if _ then extractedFactor ξ a b₂ else 0) =
    extractedFactor ξ a a.w * multiplier ξ r f' a.frequency n₂ at h₂
  rw [h₁, h₂, star_mul]
  ring

open private unitIdeal generator_unitIdeal normalizedGaussUnit from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff
open private unitIdeal_rep from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFixed

open Classical in
private theorem zero_pair_term {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (hv : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (ξ : Character M hm) {C d b c e : NonzeroIdeal}
    (hb : Good moduli S b) (hc : Good moduli S c) (v u : PrimaryResidues M hm)
    (hv' : Represents b v) (hu' : Represents c u) (Y : ℝ) (f : SchwartzMap ℂ ℂ) :
    ((Y / Real.sqrt (q b * q c) : ℝ) : ℂ) *
      (fixedValue ξ b * star (fixedValue ξ c) * PairSpec.phaseAt S (u / v)) *
      (aValue b * star (aValue c) * (columnTwist C d b * star (columnTwist C d c))) *
      ((idealMobius e : ℂ) / (q e : ℂ)) *
      PairSpec.pairing b c (-1) (normalizedGenerator e) *
      (PairSpec.pairing b c 1 0 *
        RadialSpec.profile (fourier f) (Y * qElement 0 / (q b * q c * q e))) =
      if b.val = ⊤ ∧ c.val = ⊤ then
        (Y : ℂ) * ((idealMobius e : ℂ) / (q e : ℂ)) * RadialSpec.profile (fourier f) 0
      else 0 := by
  have hzero := Pair.zero_frequency moduli S b c hb hc true
  change PairSpec.pairing b c 1 0 = _ at hzero
  rw [hzero]
  by_cases ht : b.val = ⊤ ∧ c.val = ⊤
  · rw [ite_eq_left ht, ite_eq_left ht]
    obtain ⟨hb₁, hc₁⟩ := ht
    have hb' : b = unitIdeal := Subtype.ext hb₁
    have hc' : c = unitIdeal := Subtype.ext hc₁
    subst b c
    have hrep (v : PrimaryResidues M hm) (h : Represents unitIdeal v) : v = 1 :=
      Subtype.ext (Units.ext (h.symm.trans unitIdeal_rep))
    have hv1 := hrep _ hv'
    have hu1 := hrep _ hu'
    subst v u
    obtain ⟨G, R, hG, _, hG1, _⟩ := ZFixed.phases moduli S M hm hv hM
    have hp : PairSpec.phaseAt (M := M) (hm := hm) S 1 = 1 := by
      unfold PairSpec.phaseAt
      have hspec := Classical.epsilon_spec ((ZFixed.representatives moduli S M hm hv hM).2.2 1)
      exact (hG _ _ hspec.1 hspec.2).symm.trans hG1
    have hχ : fixedValue ξ unitIdeal = 1 := by
      unfold fixedValue
      rw [hrep _ (canonical_residue hv hM hb.2)]
      exact ξ.map_zero_eq_one
    have ha : aValue unitIdeal = 1 := by
      simp [aValue, generator_unitIdeal, normalizedGaussUnit unitIdeal rfl, angular]
    have hq : q unitIdeal = 1 := by
      rw [← norm_generator, generator_unitIdeal]
      simp [qElement, PairSpec.integralNorm, normSquared]
    simp [hχ, ha, hq, hp, columnTwist, PairSpec.pairing, sexticSymbol, qElement,
      PairSpec.integralNorm, normSquared, Symbols.symbol_unit_denominator 6 unitIdeal _ _ rfl]
  · simp [ht]

private theorem dual_summand_support {Φ : ℝ → ℝ} {f : SchwartzMap ℂ ℂ} {CΦ Y : ℝ}
    (hf : BandlimitedMajorant Φ f CΦ) (hY : 0 < Y) (b c e : NonzeroIdeal) :
    (Function.support fun h : Integer =>
      PairSpec.pairing b c 1 h *
        RadialSpec.profile (fourier f) (Y * qElement h / (q b * q c * q e))).Finite := by
  apply (finite_frequency_range (CΦ * (q b * q c * q e) / Y)).subset
  intro h hh
  have hn : RadialSpec.profile (fourier f)
      (Y * qElement h / (q b * q c * q e)) ≠ 0 := fun hz => hh (by dsimp only; rw [hz, mul_zero])
  have hnonneg : 0 ≤ qElement h := sq_nonneg _
  have hden : 0 < q b * q c * q e := mul_pos (mul_pos (q_pos b) (q_pos c)) (q_pos e)
  have hfreq := (hf.2.2.2.2.2
    ⟨div_nonneg (mul_nonneg hY.le hnonneg) hden.le, subset_closure hn⟩).2
  exact (le_div_iff₀ hY).mpr (by
    rw [mul_comm _ Y]
    exact (div_le_iff₀ hden).mp hfreq)

private theorem columnFactor_vanish {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3} (ξ : Character M hm)
    {C t d x : NonzeroIdeal} (hx : Good moduli S x) (y : Integer)
    (h : ¬ (Coprime x C ∧ Coprime x t)) : columnFactorValue ξ C t d y x = 0 := by
  classical
  by_cases ht : Coprime x t
  · have hC : ¬ Coprime x C := fun hC => h ⟨hC, ht⟩
    simp [columnFactorValue, ht, symbol_zero_of_not_coprime hx hC]
  · simp [columnFactorValue, ht]

private theorem restrict_original_columns {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3} (hv : ValidExclusions moduli S)
    (ξ : Character M hm) (C t d : NonzeroIdeal) (y : Integer) (X ℓ : ℝ) (U : ℝ → ℂ) :
    (∑ᶠ x : columnIndices S X (fun _ => True),
      columnFactorValue ξ C t d y x.val * U (q x.val / ℓ)) =
    ∑ᶠ x : columnIndices S X (fun n => Coprime n C ∧ Coprime n t),
      columnFactorValue ξ C t d y x.val * U (q x.val / ℓ) := by
  classical
  let P : NonzeroIdeal → ℂ := fun x => columnFactorValue ξ C t d y x * U (q x / ℓ)
  change (∑ᶠ x : columnIndices S X (fun _ => True), P x.val) =
    ∑ᶠ x : columnIndices S X (fun n => Coprime n C ∧ Coprime n t), P x.val
  rw [finsum_set_coe_eq_finsum_mem (f := P), finsum_set_coe_eq_finsum_mem (f := P)]
  apply finsum_mem_inter_support_eq'
  intro x hx
  refine ⟨fun h => ⟨h.1, h.2.1, ?_⟩, fun h => ⟨h.1, h.2.1, trivial⟩⟩
  by_contra hn
  exact hx (by simp [P, columnFactor_vanish ξ ⟨hv, h.1.1⟩ y hn])

private theorem expand_original_row {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3} (hv : ValidExclusions moduli S)
    (ξ : Character M hm) (C t d : NonzeroIdeal) (X ℓ Y : ℝ) (U : ℝ → ℂ)
    {Φ : ℝ → ℝ} {f : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hf : BandlimitedMajorant Φ f CΦ) (hY : 0 < Y) :
    let cols := columnIndices S X (fun n => Coprime n C ∧ Coprime n t)
    (∑' y : Integer, Φ (qElement y / Y) *
      ‖∑ᶠ x : columnIndices S X (fun _ => True),
        columnFactorValue ξ C t d y x.val * U (q x.val / ℓ)‖ ^ 2) =
    (∑ᶠ x₁ : cols, ∑ᶠ x₂ : cols,
      (U (q x₁.val / ℓ) * star (U (q x₂.val / ℓ))) *
      ∑' y : Integer, (Φ (qElement y / Y) : ℂ) *
        (columnFactorValue ξ C t d y x₁.val * star (columnFactorValue ξ C t d y x₂.val))).re := by
  classical
  dsimp only
  simp_rw [restrict_original_columns hv]
  let cols := columnIndices S X (fun n => Coprime n C ∧ Coprime n t)
  letI : Finite cols := finite_columns _ _ _
  letI := Fintype.ofFinite cols
  let P (x : cols) (y : Integer) := columnFactorValue ξ C t d y x.val * U (q x.val / ℓ)
  simp only [finsum_eq_sum_of_fintype]
  rw [expanded_row_pair (fun y : Integer => Φ (qElement y / Y)) P (fun x => ‖U (q x.val / ℓ)‖)
    (fun _ => norm_nonneg _) (fun x y => by
      change ‖columnFactorValue ξ C t d y x.val * U (q x.val / ℓ)‖ ≤ _
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (columnFactor_norm_le_one ξ ⟨hv, x.property.1.1⟩ y))
    (original_radial_summable hf hY)]
  congr 1
  apply Finset.sum_congr rfl
  intro x₁ _
  apply Finset.sum_congr rfl
  intro x₂ _
  rw [← tsum_mul_left]
  apply tsum_congr
  intro y
  simp only [P, star_mul]
  ring

private theorem common_zero_iff_equal {x₁ x₂ b c : NonzeroIdeal}
    (h₁ : x₁.val = (commonDivisor x₁ x₂).val * b.val)
    (h₂ : x₂.val = (commonDivisor x₁ x₂).val * c.val) :
    b.val = ⊤ ∧ c.val = ⊤ ↔ x₁ = x₂ := by
  constructor
  · rintro ⟨hb, hc⟩
    rw [hb, Ideal.mul_top] at h₁
    rw [hc, Ideal.mul_top] at h₂
    exact Subtype.ext (h₁.trans h₂.symm)
  · intro hx
    have hg : (commonDivisor x₁ x₂).val = x₁.val := by
      subst x₂
      change x₁.val ⊔ x₁.val = x₁.val
      simp
    exact ⟨mul_left_cancel₀ (commonDivisor x₁ x₂).property
      (h₁.symm.trans (hg.symm.trans (Ideal.mul_top _).symm)),
      mul_left_cancel₀ (commonDivisor x₁ x₂).property
      (h₂.symm.trans ((congrArg Subtype.val hx).symm.trans
        (hg.symm.trans (Ideal.mul_top _).symm)))⟩

private theorem split_dual_frequency {Φ : ℝ → ℝ} {f : SchwartzMap ℂ ℂ} {CΦ Y : ℝ}
    (hf : BandlimitedMajorant Φ f CΦ) (hY : 0 < Y) (b c e : NonzeroIdeal) :
    let P := fun h : Integer => PairSpec.pairing b c 1 h *
      RadialSpec.profile (fourier f) (Y * qElement h / (q b * q c * q e))
    (∑' h : Integer, P h) =
      PairSpec.pairing b c 1 0 * RadialSpec.profile (fourier f) 0 +
      ∑' h : {h : Integer // h ≠ 0}, P h.val := by
  dsimp only
  let P := fun h : Integer => PairSpec.pairing b c 1 h *
    RadialSpec.profile (fourier f) (Y * qElement h / (q b * q c * q e))
  have hsum : Summable P := summable_of_hasFiniteSupport (dual_summand_support hf hY b c e)
  have he := hsum.sum_add_tsum_compl (s := {0})
  rw [Finset.sum_singleton, Finset.coe_singleton] at he
  change P 0 + (∑' h : {h : Integer // h ≠ 0}, P h.val) = ∑' h, P h at he
  rw [← he]
  simp [P, qElement, PairSpec.integralNorm, normSquared]

private theorem common_product (g b c : NonzeroIdeal) (hbc : Coprime b c) :
    commonDivisor (product g b) (product g c) = g := by
  apply Subtype.ext
  change g.val * b.val ⊔ g.val * c.val = g.val
  rw [← Ideal.mul_sup, hbc, Ideal.mul_top]

/-- The original pair of ideals is recovered by multiplying the coprime
remainders by the common ideal. -/
private def commonPairsEquiv :
    {p : NonzeroIdeal × NonzeroIdeal × NonzeroIdeal // Coprime p.2.1 p.2.2} ≃
      NonzeroIdeal × NonzeroIdeal :=
  Equiv.ofBijective (fun p => (product p.val.1 p.val.2.1, product p.val.1 p.val.2.2)) (by
    constructor
    · intro p q h
      have hg : p.val.1 = q.val.1 := by
        have he := congrArg (fun x : NonzeroIdeal × NonzeroIdeal => commonDivisor x.1 x.2) h
        rwa [common_product _ _ _ p.property, common_product _ _ _ q.property] at he
      have hb := congrArg (fun z : NonzeroIdeal × NonzeroIdeal => z.1.val) h
      have hc := congrArg (fun z : NonzeroIdeal × NonzeroIdeal => z.2.val) h
      change p.val.1.val * p.val.2.1.val = q.val.1.val * q.val.2.1.val at hb
      change p.val.1.val * p.val.2.2.val = q.val.1.val * q.val.2.2.val at hc
      rw [← hg] at hb hc
      exact Subtype.ext (Prod.ext hg (Prod.ext
        (Subtype.ext (mul_left_cancel₀ p.val.1.property hb))
        (Subtype.ext (mul_left_cancel₀ p.val.1.property hc))))
    · rintro ⟨x, y⟩
      obtain ⟨b, c, hb, hc, hbc⟩ := common_remainders x y
      exact ⟨⟨(commonDivisor x y, b, c), hbc⟩, Prod.ext (Subtype.ext hb.symm) (Subtype.ext hc.symm)⟩)

/-- Selecting a common divisor after Möbius inclusion is equivalent to
selecting that divisor and the two unrestricted quotients. -/
private def commonInclusionEquiv :
    (NonzeroIdeal × NonzeroIdeal × NonzeroIdeal) ≃
      {p : NonzeroIdeal × NonzeroIdeal × NonzeroIdeal // p.1.val ⊔ p.2.1.val ≤ p.2.2.val} :=
  Equiv.ofBijective (fun p =>
    ⟨(product p.1 p.2.1, product p.1 p.2.2, p.1), sup_le Ideal.mul_le_left Ideal.mul_le_left⟩) (by
    constructor
    · intro p q h
      have hg := congrArg (fun z : {p : NonzeroIdeal × NonzeroIdeal × NonzeroIdeal //
        p.1.val ⊔ p.2.1.val ≤ p.2.2.val} => z.val.2.2) h
      have hb := congrArg (fun z : {p : NonzeroIdeal × NonzeroIdeal × NonzeroIdeal //
        p.1.val ⊔ p.2.1.val ≤ p.2.2.val} => z.val.1.val) h
      have hc := congrArg (fun z : {p : NonzeroIdeal × NonzeroIdeal × NonzeroIdeal //
        p.1.val ⊔ p.2.1.val ≤ p.2.2.val} => z.val.2.1.val) h
      change p.1 = q.1 at hg
      change p.1.val * p.2.1.val = q.1.val * q.2.1.val at hb
      change p.1.val * p.2.2.val = q.1.val * q.2.2.val at hc
      rw [← hg] at hb hc
      exact Prod.ext hg (Prod.ext (Subtype.ext (mul_left_cancel₀ p.1.property hb))
        (Subtype.ext (mul_left_cancel₀ p.1.property hc)))
    · intro p
      obtain ⟨b, hb⟩ := exists_factor (le_sup_left.trans p.property)
      obtain ⟨c, hc⟩ := exists_factor (le_sup_right.trans p.property)
      exact ⟨(p.val.2.2, b, c), Subtype.ext (Prod.ext hb (Prod.ext hc rfl))⟩)

open Classical in
private def paired_columns {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (ξ : Character M hm) (C d x₁ x₂ : NonzeroIdeal)
    (Y : ℝ) (f : SchwartzMap ℂ ℂ) : ℂ :=
  let p := commonPairsEquiv.symm (x₁, x₂)
  let g := p.val.1
  let b := p.val.2.1
  let c := p.val.2.2
  let phase := PairSpec.phaseAt S
    (Classical.epsilon (Represents (h := hm) c) / Classical.epsilon (Represents (h := hm) b))
  ((Y / Real.sqrt (q b * q c) : ℝ) : ℂ) *
    (fixedValue ξ b * star (fixedValue ξ c) * phase) *
    (aValue b * star (aValue c) * (columnTwist C d b * star (columnTwist C d c))) *
    ∑ᶠ e : NonzeroIdeal, if g.val ≤ e.val then
      ((idealMobius e : ℂ) / (idealNorm e : ℂ)) *
        PairSpec.pairing b c (-1) (normalizedGenerator e) *
        (∑' h : Integer, PairSpec.pairing b c 1 h *
          RadialSpec.profile (fourier f) (Y * qElement h / (q b * q c * q e)))
      else 0

private theorem paired_row_identity {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (hv : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (ξ : Character M hm) {C t d : NonzeroIdeal} (hCd : C.val ≤ d.val)
    (X ℓ Y : ℝ) (U : ℝ → ℂ) {Φ : ℝ → ℝ} {f : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hf : BandlimitedMajorant Φ f CΦ) (hY : 0 < Y) :
    let cols := columnIndices S X (fun n => Coprime n C ∧ Coprime n t)
    (∑' y : Integer, Φ (qElement y / Y) *
      ‖∑ᶠ x : columnIndices S X (fun _ => True),
        columnFactorValue ξ C t d y x.val * U (q x.val / ℓ)‖ ^ 2) =
    (∑ᶠ x₁ : cols, ∑ᶠ x₂ : cols,
      (U (q x₁.val / ℓ) * star (U (q x₂.val / ℓ))) *
      paired_columns S ξ C d x₁.val x₂.val Y f).re := by
  classical
  dsimp only
  rw [expand_original_row hv ξ C t d X ℓ Y U hf hY]
  congr 1
  apply finsum_congr
  intro x₁
  apply finsum_congr
  intro x₂
  congr 1
  let p := commonPairsEquiv.symm (x₁.val, x₂.val)
  let g := p.val.1
  let b := p.val.2.1
  let c := p.val.2.2
  have hpair := commonPairsEquiv.apply_symm_apply (x₁.val, x₂.val)
  have h₁ : x₁.val.val = g.val * b.val :=
    (congrArg (fun z : NonzeroIdeal × NonzeroIdeal => z.1.val) hpair).symm
  have h₂ : x₂.val.val = g.val * c.val :=
    (congrArg (fun z : NonzeroIdeal × NonzeroIdeal => z.2.val) hpair).symm
  obtain ⟨hg, hb, hgb⟩ := good_factor h₁ x₁.property.1
  obtain ⟨_, hc, hgc⟩ := good_factor h₂ x₂.property.1
  have hgt : Coprime g C := by
    have h := reverse_coprime x₁.property.2.2.1
    rw [h₁, sup_mul_iff] at h
    exact reverse_coprime h.1
  have hbc : Coprime b c := p.property
  simpa only [paired_columns, p, g, b, c] using
    apply_pair_to_columns hv hM ξ hg hb hc x₁.property.1 x₂.property.1 h₁ h₂
      x₁.property.2.2.2 x₂.property.2.2.2 hgt hCd hbc (reverse_coprime hgb)
      (reverse_coprime hgc) hf hY _ _ (canonical_residue hv hM hb.1) (canonical_residue hv hM hc.1)

private def nonzeroPairColumns {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (ξ : Character M hm) (C d x₁ x₂ : NonzeroIdeal)
    (Y : ℝ) (f : SchwartzMap ℂ ℂ) : ℂ :=
  let p := commonPairsEquiv.symm (x₁, x₂)
  let g := p.val.1
  let b := p.val.2.1
  let c := p.val.2.2
  let phase := PairSpec.phaseAt S
    (Classical.epsilon (Represents (h := hm) c) / Classical.epsilon (Represents (h := hm) b))
  ((Y / Real.sqrt (q b * q c) : ℝ) : ℂ) *
    (fixedValue ξ b * star (fixedValue ξ c) * phase) *
    (aValue b * star (aValue c) * (columnTwist C d b * star (columnTwist C d c))) *
    ∑ᶠ e : inclusionDivisors g,
      ((idealMobius e.val : ℂ) / (idealNorm e.val : ℂ)) *
        PairSpec.pairing b c (-1) (normalizedGenerator e.val) *
        (∑' h : {h : Integer // h ≠ 0}, PairSpec.pairing b c 1 h.val *
          RadialSpec.profile (fourier f) (Y * qElement h.val / (q b * q c * q e.val)))

private theorem split_paired_columns {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (hv : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (ξ : Character M hm) {C d x₁ x₂ : NonzeroIdeal}
    (hx₁ : GoodSquarefree S x₁) (hx₂ : GoodSquarefree S x₂)
    {Y Φ CΦ f} (hf : BandlimitedMajorant Φ f CΦ) (hY : 0 < Y) :
    paired_columns S ξ C d x₁ x₂ Y f =
      (if x₁ = x₂ then
        ∑ᶠ e : inclusionDivisors x₁, (Y : ℂ) * ((idealMobius e.val : ℂ) / (q e.val : ℂ)) *
          RadialSpec.profile (fourier f) 0
      else 0) + nonzeroPairColumns S ξ C d x₁ x₂ Y f := by
  classical
  let p := commonPairsEquiv.symm (x₁, x₂)
  let g := p.val.1
  let b := p.val.2.1
  let c := p.val.2.2
  have hpair := commonPairsEquiv.apply_symm_apply (x₁, x₂)
  have h₁ : x₁.val = g.val * b.val :=
    (congrArg (fun z : NonzeroIdeal × NonzeroIdeal => z.1.val) hpair).symm
  have h₂ : x₂.val = g.val * c.val :=
    (congrArg (fun z : NonzeroIdeal × NonzeroIdeal => z.2.val) hpair).symm
  have hg : commonDivisor x₁ x₂ = g := by
    have he := congrArg (fun z : NonzeroIdeal × NonzeroIdeal => commonDivisor z.1 z.2) hpair
    rw [show commonDivisor (commonPairsEquiv p).1 (commonPairsEquiv p).2 = g from
      common_product g b c p.property] at he
    exact he.symm
  obtain ⟨_, hb, _⟩ := good_factor h₁ hx₁
  obtain ⟨_, hc, _⟩ := good_factor h₂ hx₂
  have hsame : b.val = ⊤ ∧ c.val = ⊤ ↔ x₁ = x₂ :=
    common_zero_iff_equal (hg.symm ▸ h₁) (hg.symm ▸ h₂)
  let v := Classical.epsilon (Represents (h := hm) b)
  let u := Classical.epsilon (Represents (h := hm) c)
  let K : ℂ := ((Y / Real.sqrt (q b * q c) : ℝ) : ℂ) *
    (fixedValue ξ b * star (fixedValue ξ c) * PairSpec.phaseAt S (u / v)) *
    (aValue b * star (aValue c) * (columnTwist C d b * star (columnTwist C d c)))
  let W (e : NonzeroIdeal) : ℂ :=
    ((idealMobius e : ℂ) / (idealNorm e : ℂ)) * PairSpec.pairing b c (-1) (normalizedGenerator e)
  let P (e : NonzeroIdeal) (h : Integer) : ℂ := PairSpec.pairing b c 1 h *
    RadialSpec.profile (fourier f) (Y * qElement h / (q b * q c * q e))
  let Z := fun e : NonzeroIdeal => (Y : ℂ) * ((idealMobius e : ℂ) / (q e : ℂ)) *
    RadialSpec.profile (fourier f) 0
  let V := fun e : NonzeroIdeal => W e * (∑' h : {h : Integer // h ≠ 0}, P e h.val)
  have hs (e : NonzeroIdeal) : K * W e * P e 0 = if x₁ = x₂ then Z e else 0 := by
    have he := zero_pair_term hv hM ξ (C := C) (d := d) (e := e)
      ⟨hv, hb.1⟩ ⟨hv, hc.1⟩ v u (canonical_residue hv hM hb.1)
      (canonical_residue hv hM hc.1) Y f
    calc
      _ = if b.val = ⊤ ∧ c.val = ⊤ then Z e else 0 := by
        convert he using 1
        dsimp only [K, W, P]
        simp only [q, Complex.ofReal_natCast]
        ring
      _ = _ := if_congr hsame rfl rfl
  have hsplit (e : NonzeroIdeal) : (∑' h, P e h) = P e 0 + ∑' h : {h : Integer // h ≠ 0}, P e h.val := by
    simpa [P, qElement, PairSpec.integralNorm, normSquared] using split_dual_frequency hf hY b c e
  change K * (∑ᶠ e : NonzeroIdeal, if g.val ≤ e.val then W e * (∑' h, P e h) else 0) =
    (if x₁ = x₂ then ∑ᶠ e : inclusionDivisors x₁, Z e.val else 0) +
      K * (∑ᶠ e : inclusionDivisors g, V e.val)
  have hdom : (∑ᶠ e : NonzeroIdeal, if g.val ≤ e.val then W e * (∑' h, P e h) else 0) =
      ∑ᶠ e : inclusionDivisors g, W e.val * (∑' h, P e.val h) := by
    refine ((finsum_set_coe_eq_finsum_mem (f := fun e => W e * (∑' h, P e h))
      (inclusionDivisors g)).trans ?_).symm
    change (∑ᶠ e ∈ inclusionDivisors g, W e * (∑' h, P e h)) = _
    rw [finsum_mem_def]
    simp only [Set.indicator_apply, inclusionDivisors, Set.mem_setOf_eq]
  rw [hdom]
  letI : Finite (inclusionDivisors g) := finite_divisors g
  letI := Fintype.ofFinite (inclusionDivisors g)
  simp only [finsum_eq_sum_of_fintype, Finset.mul_sum]
  calc
    _ = ∑ e : inclusionDivisors g, ((if x₁ = x₂ then Z e.val else 0) + K * V e.val) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [hsplit]
      calc
        _ = K * W e.val * P e.val 0 + K * V e.val := by dsimp only [V]; ring
        _ = _ := by rw [hs]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      by_cases h : x₁ = x₂
      · have hg' : x₁ = g := by
          rw [← hg, ← h]
          exact Subtype.ext (show x₁.val = x₁.val ⊔ x₁.val by simp)
        simp only [h, ite_true]
        congr 1
        rw [← finsum_eq_sum_of_fintype]
        exact congrArg (fun i => ∑ᶠ e : inclusionDivisors i, Z e.val) hg'.symm
      · simp [h]

private theorem paired_row_split {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (hv : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (ξ : Character M hm) {C t d : NonzeroIdeal} (hCd : C.val ≤ d.val)
    (X ℓ Y : ℝ) (U : ℝ → ℂ) {Φ : ℝ → ℝ} {f : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hf : BandlimitedMajorant Φ f CΦ) (hY : 0 < Y) :
    let cols := columnIndices S X (fun n => Coprime n C ∧ Coprime n t)
    (∑' y : Integer, Φ (qElement y / Y) *
      ‖∑ᶠ x : columnIndices S X (fun _ => True),
        columnFactorValue ξ C t d y x.val * U (q x.val / ℓ)‖ ^ 2) =
    Y * (RadialSpec.profile (fourier f) 0).re *
      (∑ᶠ x : cols, ‖U (q x.val / ℓ)‖ ^ 2 *
        ∑ᶠ e : inclusionDivisors x.val, (idealMobius e.val : ℝ) / q e.val) +
    (∑ᶠ x₁ : cols, ∑ᶠ x₂ : cols,
      (U (q x₁.val / ℓ) * star (U (q x₂.val / ℓ))) *
      nonzeroPairColumns S ξ C d x₁.val x₂.val Y f).re := by
  classical
  dsimp only
  rw [paired_row_identity hv hM ξ hCd X ℓ Y U hf hY]
  let cols := columnIndices S X (fun n => Coprime n C ∧ Coprime n t)
  letI : Finite cols := finite_columns _ _ _
  letI := Fintype.ofFinite cols
  let D (x : cols) : ℂ := ∑ᶠ e : inclusionDivisors x.val,
    (Y : ℂ) * ((idealMobius e.val : ℂ) / (q e.val : ℂ)) * RadialSpec.profile (fourier f) 0
  let T (x : cols) : ℂ := U (q x.val / ℓ)
  let N (x₁ x₂ : cols) : ℂ := nonzeroPairColumns S ξ C d x₁.val x₂.val Y f
  simp only [finsum_eq_sum_of_fintype]
  have hs (x₁ x₂ : cols) :
      paired_columns S ξ C d x₁.val x₂.val Y f =
        (if x₁ = x₂ then D x₁ else 0) + N x₁ x₂ := by
    rw [split_paired_columns hv hM ξ x₁.property.1 x₂.property.1 hf hY]
    have he : x₁.val = x₂.val ↔ x₁ = x₂ := Subtype.val_injective.eq_iff
    exact congrArg (fun z => z + N x₁ x₂) (if_congr he rfl rfl)
  simp_rw [hs, mul_add, Finset.sum_add_distrib, Complex.add_re]
  congr 1
  have hdiag (x : cols) :
      (∑ y : cols, (T x * star (T y)) * (if x = y then D x else 0)) =
        (T x * star (T x)) * D x := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  change (∑ x : cols, ∑ y : cols, (T x * star (T y)) * (if x = y then D x else 0)).re = _
  simp_rw [hdiag]
  rw [Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have ht : T x * star (T x) = (‖T x‖ ^ 2 : ℝ) := by
    push_cast
    exact Complex.mul_conj' _
  rw [ht]
  letI : Finite (inclusionDivisors x.val) := finite_divisors x.val
  letI := Fintype.ofFinite (inclusionDivisors x.val)
  dsimp only [D, T]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum, Complex.re_sum]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [← mul_assoc]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_intCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, ← Complex.ofReal_mul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem quadraticForm_split {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (hv : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (ξ : Character M hm) (U : ℝ → ℂ) {Φ : ℝ → ℝ} {f : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hf : BandlimitedMajorant Φ f CΦ)
    {v cI H L F totalScale : ℝ} (hcI : 0 < cI) (hH : 0 < H) (hL : 0 < L)
    (hF : 0 < F) (hT : 0 < totalScale) :
    quadraticFormValue S ξ Φ U v cI totalScale H L F =
      diagonal S f U v cI totalScale H L F +
      ∑ᶠ Ct : outerPairs S v L, ∑ᶠ d : inclusionDivisors Ct.val.1,
        let C := Ct.val.1
        let t := Ct.val.2
        let ℓ := columnScale L C t
        let Y := dualScale cI totalScale H L F C d.val
        let cols := columnIndices S (2 * v * ℓ) (fun n => Coprime n C ∧ Coprime n t)
        poissonFactor H L F C d.val *
          (∑ᶠ x₁ : cols, ∑ᶠ x₂ : cols,
            (U (q x₁.val / ℓ) * star (U (q x₂.val / ℓ))) *
            nonzeroPairColumns S ξ C d.val x₁.val x₂.val Y f).re := by
  classical
  letI : Finite (idealsUpTo (2 * v * L)) := ZCount.ideals_up_to_finite _
  let E := outerEmbedding (S := S) (v := v) (L := L) le_rfl
  letI : Finite (outerPairs S v L) := Finite.of_injective E E.injective
  letI := Fintype.ofFinite (outerPairs S v L)
  letI (Ct : outerPairs S v L) : Finite (inclusionDivisors Ct.val.1) := finite_divisors _
  letI (Ct : outerPairs S v L) := Fintype.ofFinite (inclusionDivisors Ct.val.1)
  unfold quadraticFormValue diagonal
  simp only [finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro Ct _
  apply Finset.sum_congr rfl
  intro d _
  have hY : 0 < dualScale cI totalScale H L F Ct.val.1 d.val := by
    have hc := q_pos Ct.val.1
    have hd := q_pos d.val
    unfold dualScale
    positivity
  rw [paired_row_split hv hM ξ d.property _ _ _ U hf hY]
  ring

private theorem normalize_substituted_columns {S : Set (Ideal Integer)} {a : RowData}
    {g r f' b c x₁ x₂ n₁ n₂ : NonzeroIdeal} {v H L F T cI : ℝ}
    (hS : ∀ P ∈ S, P.IsPrime) (ha : a.admissible S v L)
    (hg : g.val = a.common) (hr : r.val = a.exclusion) (hf : f'.val = a.twist)
    (hx₁ : x₁.val = g.val * b.val) (hx₂ : x₂.val = g.val * c.val)
    (hb : b.val = a.w.val * n₁.val) (hc : c.val = a.w.val * n₂.val)
    (hH : 0 < H) (hL : 0 < L) (hF : 0 < F) (hT : 0 < T) (hI : 0 < cI)
    (U : ℝ → ℂ) (f : SchwartzMap ℂ ℂ) :
    let ℓ := columnScale L a.C a.t
    let Y := dualScale cI T H L F a.C a.d
    let A := poissonFactor H L F a.C a.d
    let X₀ := L / (q r * q f')
    ((A * (Y / (q a.e * Real.sqrt (q b * q c))) : ℝ) : ℂ) *
      (U (q x₁ / ℓ) * star (U (q x₂ / ℓ))) *
      RadialSpec.profile (fourier f) (Y * qElement a.h / (q b * q c * q a.e)) =
    ((cI * T * q r / L ^ 2 : ℝ) : ℂ) * kernel f U cI T F H L r a.frequency
      (q n₁ / X₀) (q n₂ / X₀) := by
  dsimp only
  let ℓ := columnScale L a.C a.t
  let Y := dualScale cI T H L F a.C a.d
  let A := poissonFactor H L F a.C a.d
  let X₀ := L / (q r * q f')
  have hℓ : 0 < ℓ := div_pos hL (mul_pos (q_pos a.C) (q_pos a.t))
  have hX₀ : 0 < X₀ := div_pos hL (mul_pos (q_pos r) (q_pos f'))
  have hx₁' : q x₁ = q g * q b := q_mul hx₁
  have hx₂' : q x₂ = q g * q c := q_mul hx₂
  have h := reindex S a g r f' n₁ n₂ v H L F T cI hS ha hg hr hf hH hL hF hT hI
  dsimp only at h
  obtain ⟨_, _, _, hX, hA, hfreq, _⟩ := h
  change ℓ / (q g * q a.w) = X₀ at hX
  change A * (Y * q g / (q a.e * ℓ)) = _ at hA
  have hz (n : NonzeroIdeal) : q n / X₀ = q n * q r * q f' / L := by
    dsimp only [X₀]
    rw [div_div_eq_mul_div]
    ring
  have hz₁ : q g * q b / ℓ = q n₁ / X₀ := by
    rw [← hX, q_mul hb, div_div_eq_mul_div]
    ring
  have hz₂ : q g * q c / ℓ = q n₂ / X₀ := by
    rw [← hX, q_mul hc, div_div_eq_mul_div]
    ring
  have harg : Y * qElement a.h / (q b * q c * q a.e) =
      cI * T * F * qElement a.frequency * q r ^ 2 / (H * L * (q n₁ / X₀) * (q n₂ / X₀)) := by
    rw [hz, hz]
    refine Eq.trans ?_ hfreq
    rw [← hz n₁, ← hz n₂, ← hz₁, ← hz₂]
    have hg' := (q_pos g).ne'
    have hb' := (q_pos b).ne'
    have hc' := (q_pos c).ne'
    have he' := (q_pos a.e).ne'
    change _ = Y * qElement a.h * q g ^ 2 /
      (q a.e * ℓ ^ 2 * (q g * q b / ℓ) * (q g * q c / ℓ))
    field_simp
  have htest := normalize_pair_test g b c hℓ U
  change ((A * (Y / (q a.e * Real.sqrt (q b * q c))) : ℝ) : ℂ) *
    (U (q x₁ / ℓ) * star (U (q x₂ / ℓ))) *
    RadialSpec.profile (fourier f) (Y * qElement a.h / (q b * q c * q a.e)) = _
  rw [hx₁', hx₂', harg]
  calc
    _ = ((A * (Y / q a.e) : ℝ) : ℂ) *
        (((Real.sqrt (q b * q c))⁻¹ : ℝ) : ℂ) *
        (U (q g * q b / ℓ) * star (U (q g * q c / ℓ))) *
        RadialSpec.profile (fourier f)
          (cI * T * F * qElement a.frequency * q r ^ 2 / (H * L * (q n₁ / X₀) * (q n₂ / X₀))) := by
      push_cast
      ring
    _ = _ := by
      rw [mul_assoc (((A * (Y / q a.e)) : ℝ) : ℂ), htest]
      unfold kernel
      rw [hz₁, hz₂]
      rw [← mul_assoc (((A * (Y / q a.e)) : ℝ) : ℂ), ← Complex.ofReal_mul]
      have he : A * (Y / q a.e) * (q g / ℓ) = A * (Y * q g / (q a.e * ℓ)) := by ring
      rw [he, hA]
      ring

private theorem finsum_sigma_finite {A : Type*} {B : A → Type*}
    [Finite A] [∀ a, Finite (B a)] (P : (Σ a, B a) → ℂ) :
    (∑ᶠ ab : Σ a, B a, P ab) = ∑ᶠ a, ∑ᶠ b, P ⟨a, b⟩ := by
  classical
  letI := Fintype.ofFinite A
  letI (a : A) := Fintype.ofFinite (B a)
  simpa only [finsum_eq_sum_of_fintype] using (Fintype.sum_sigma P)

private theorem finsum_pair_finite {A B : Type*} [Finite A] [Finite B] (P : A × B → ℂ) :
    (∑ᶠ ab : A × B, P ab) = ∑ᶠ a, ∑ᶠ b, P (a, b) := by
  classical
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  simpa only [finsum_eq_sum_of_fintype] using (Fintype.sum_prod_type P)

private theorem finsum_filter_finite {A : Type*} [Finite A] (P : A → Prop)
    [DecidablePred P] (W : A → ℂ) :
    (∑ᶠ a : {a // P a}, W a.val) = ∑ᶠ a : A, if P a then W a else 0 := by
  classical
  letI := Fintype.ofFinite A
  refine (finsum_set_coe_eq_finsum_mem (f := W) {a | P a}).trans ?_
  change (∑ᶠ a ∈ {a | P a}, W a) = _
  rw [finsum_mem_def]
  exact finsum_congr fun a => by simp [Set.indicator_apply]

private abbrev OriginalColumns (S : Set (Ideal Integer)) (C t : NonzeroIdeal) (X : ℝ) :=
  columnIndices S X (fun x => Coprime x C ∧ Coprime x t)

private abbrev CoprimePairs (A : Set NonzeroIdeal) :=
  {p : A × A // Coprime p.1.val p.2.val}

private theorem product_column_iff {S : Set (Ideal Integer)}
    (hS : ∀ P ∈ S, P.IsPrime) {g b Q : NonzeroIdeal} {X : ℝ} :
    product g b ∈ CommonColumns S Q X ↔
      g ∈ CommonColumns S Q X ∧ b ∈ RemainderColumns S Q g X := by
  have hnorm : q (product g b) = q g * q b := q_mul rfl
  constructor
  · intro h
    obtain ⟨hg, hb, hgb⟩ := good_factor rfl h.1
    have hcop := reverse_coprime h.2.2
    change Q.val ⊔ g.val * b.val = ⊤ at hcop
    obtain ⟨hQg, hQb⟩ := (sup_mul_iff _ _ _).mp hcop
    have hbound := h.2.1
    change q (product g b) ≤ X at hbound
    rw [hnorm] at hbound
    exact ⟨⟨hg, (le_mul_of_one_le_right (q_pos g).le (q_one_le b)).trans hbound,
      reverse_coprime hQg⟩, ⟨hb, (le_div_iff₀ (q_pos g)).mpr
      (by simpa only [mul_comm] using hbound), (sup_mul_iff _ _ _).mpr
        ⟨reverse_coprime hgb, reverse_coprime hQb⟩⟩⟩
  · rintro ⟨hg, hb⟩
    obtain ⟨hbg, hbQ⟩ := (sup_mul_iff _ _ _).mp hb.2.2
    refine ⟨good_mul hS rfl hg.1 hb.1 (reverse_coprime hbg), ?_, ?_⟩
    · change q (product g b) ≤ X
      rw [hnorm, mul_comm]
      exact (le_div_iff₀ (q_pos g)).mp hb.2.1
    · exact reverse_coprime ((sup_mul_iff _ _ _).mpr
        ⟨reverse_coprime hg.2.2, reverse_coprime hbQ⟩)

private def commonColumnPairsEquiv {S : Set (Ideal Integer)}
    (hS : ∀ P ∈ S, P.IsPrime) (C t : NonzeroIdeal) (X : ℝ) :
    (Σ g : CommonColumns S (product C t) X,
      CoprimePairs (RemainderColumns S (product C t) g.val X)) ≃
      OriginalColumns S C t X × OriginalColumns S C t X := by
  let Q := product C t
  let E := commonPairsEquiv
  have pred (x : NonzeroIdeal) : x ∈ OriginalColumns S C t X ↔ x ∈ CommonColumns S Q X :=
    and_congr_right fun _ => and_congr_right fun _ => (sup_mul_iff _ _ _).symm
  let toOld : (Σ g : CommonColumns S Q X, CoprimePairs (RemainderColumns S Q g.val X)) →
      OriginalColumns S C t X × OriginalColumns S C t X := fun z =>
    (⟨product z.1.val z.2.val.1.val, (pred _).mpr
      ((product_column_iff hS).mpr ⟨z.1.property, z.2.val.1.property⟩)⟩,
    ⟨product z.1.val z.2.val.2.val, (pred _).mpr
      ((product_column_iff hS).mpr ⟨z.1.property, z.2.val.2.property⟩)⟩)
  let encode (z : Σ g : CommonColumns S Q X, CoprimePairs (RemainderColumns S Q g.val X)) :
      {p : NonzeroIdeal × NonzeroIdeal × NonzeroIdeal // Coprime p.2.1 p.2.2} :=
    ⟨(z.1.val, z.2.val.1.val, z.2.val.2.val), z.2.property⟩
  refine Equiv.ofBijective toOld ⟨?_, ?_⟩
  · intro a b h
    have he : encode a = encode b := E.injective
      (congrArg (fun p : OriginalColumns S C t X × OriginalColumns S C t X =>
        (p.1.val, p.2.val)) h)
    obtain ⟨ga, pa⟩ := a
    obtain ⟨gb, pb⟩ := b
    have hg : ga = gb := Subtype.ext (congrArg (fun p => p.val.1) he)
    subst gb
    congr 1
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun p => p.val.2.1) he))
      (Subtype.ext (congrArg (fun p => p.val.2.2) he)))
  · rintro ⟨x, y⟩
    let p := E.symm (x.val, y.val)
    have hp := E.apply_symm_apply (x.val, y.val)
    have hx : product p.val.1 p.val.2.1 = x.val := congrArg Prod.fst hp
    have hy : product p.val.1 p.val.2.2 = y.val := congrArg Prod.snd hp
    have hx' := (product_column_iff hS).mp (hx.symm ▸ (pred _).mp x.property)
    have hy' := (product_column_iff hS).mp (hy.symm ▸ (pred _).mp y.property)
    exact ⟨⟨⟨p.val.1, hx'.1⟩, ⟨(⟨p.val.2.1, hx'.2⟩, ⟨p.val.2.2, hy'.2⟩), p.property⟩⟩,
      Prod.ext (Subtype.ext hx) (Subtype.ext hy)⟩


private def includedColumnPairsEquiv {S : Set (Ideal Integer)}
    (hS : ∀ P ∈ S, P.IsPrime) (Q : NonzeroIdeal) (X : ℝ) :
    (Σ w : CommonColumns S Q X,
      RemainderColumns S Q w.val X × RemainderColumns S Q w.val X) ≃
    (Σ p : CommonColumns S Q X × CommonColumns S Q X,
      inclusionDivisors (commonDivisor p.1.val p.2.val)) := by
  let toOld : (Σ w : CommonColumns S Q X,
      RemainderColumns S Q w.val X × RemainderColumns S Q w.val X) →
      (Σ p : CommonColumns S Q X × CommonColumns S Q X,
        inclusionDivisors (commonDivisor p.1.val p.2.val)) := fun z =>
    ⟨(⟨product z.1.val z.2.1.val, (product_column_iff hS).mpr ⟨z.1.property,z.2.1.property⟩⟩,
      ⟨product z.1.val z.2.2.val, (product_column_iff hS).mpr ⟨z.1.property,z.2.2.property⟩⟩),
      ⟨z.1.val, by
        change z.1.val.val * z.2.1.val.val ⊔ z.1.val.val * z.2.2.val.val ≤ z.1.val.val
        exact sup_le Ideal.mul_le_left Ideal.mul_le_left⟩⟩
  refine Equiv.ofBijective toOld ⟨?_, ?_⟩
  · intro a b h
    have root := congrArg (fun p : Σ q : CommonColumns S Q X × CommonColumns S Q X,
      inclusionDivisors (commonDivisor q.1.val q.2.val) => p.2.val) h
    obtain ⟨wa, pa⟩ := a
    obtain ⟨wb, pb⟩ := b
    have hw : wa = wb := Subtype.ext root
    subst wb
    have h₁ := congrArg (fun p : Σ q : CommonColumns S Q X × CommonColumns S Q X,
      inclusionDivisors (commonDivisor q.1.val q.2.val) => p.1.1.val.val) h
    have h₂ := congrArg (fun p : Σ q : CommonColumns S Q X × CommonColumns S Q X,
      inclusionDivisors (commonDivisor q.1.val q.2.val) => p.1.2.val.val) h
    change wa.val.val * pa.1.val.val = wa.val.val * pb.1.val.val at h₁
    change wa.val.val * pa.2.val.val = wa.val.val * pb.2.val.val at h₂
    exact congrArg (fun q => Sigma.mk wa q)
      (Prod.ext (Subtype.ext (Subtype.ext (mul_left_cancel₀ wa.val.property h₁)))
        (Subtype.ext (Subtype.ext (mul_left_cancel₀ wa.val.property h₂))))
  · rintro ⟨⟨x,y⟩, w⟩
    have hw : x.val.val ⊔ y.val.val ≤ w.val.val := w.property
    obtain ⟨b, hb⟩ := exists_factor (le_sup_left.trans hw)
    obtain ⟨c, hc⟩ := exists_factor (le_sup_right.trans hw)
    have hx := (product_column_iff hS).mp (hb.symm ▸ x.property)
    have hy := (product_column_iff hS).mp (hc.symm ▸ y.property)
    refine ⟨⟨⟨w.val, hx.1⟩, ⟨⟨b,hx.2⟩, ⟨c,hy.2⟩⟩⟩, ?_⟩
    have hxy : (toOld ⟨⟨w.val, hx.1⟩, ⟨⟨b,hx.2⟩, ⟨c,hy.2⟩⟩⟩).1 = (x,y) :=
      Prod.ext (Subtype.ext hb) (Subtype.ext hc)
    apply Sigma.ext hxy
    apply (Subtype.heq_iff_coe_eq (fun z => ?_)).mpr
    · exact rfl
    · change z ∈ inclusionDivisors (commonDivisor
        (toOld ⟨⟨w.val, hx.1⟩, ⟨⟨b,hx.2⟩, ⟨c,hy.2⟩⟩⟩).1.1.val
        (toOld ⟨⟨w.val, hx.1⟩, ⟨⟨b,hx.2⟩, ⟨c,hy.2⟩⟩⟩).1.2.val) ↔ _
      rw [hxy]

private theorem mobius_column_sum {S : Set (Ideal Integer)}
    (hS : ∀ P ∈ S, P.IsPrime) (Q : NonzeroIdeal) (X : ℝ) (W : NonzeroIdeal → NonzeroIdeal → ℂ) :
    (∑ᶠ p : CoprimePairs (CommonColumns S Q X), W p.val.1.val p.val.2.val) =
      ∑ᶠ w : CommonColumns S Q X,
        ∑ᶠ b : RemainderColumns S Q w.val X, ∑ᶠ c : RemainderColumns S Q w.val X,
          (idealMobius w.val : ℂ) * W (product w.val b.val) (product w.val c.val) := by
  classical
  let A := CommonColumns S Q X
  letI : Finite A := finite_columns _ _ _
  letI (p : A × A) : Finite (inclusionDivisors (commonDivisor p.1.val p.2.val)) :=
    finite_divisors _
  letI (w : A) : Finite (RemainderColumns S Q w.val X) := finite_columns _ _ _
  let E := includedColumnPairsEquiv hS Q X
  calc
    _ = ∑ᶠ p : A × A, ∑ᶠ w : inclusionDivisors (commonDivisor p.1.val p.2.val),
          (idealMobius w.val : ℂ) * W p.1.val p.2.val := by
      rw [finsum_filter_finite (fun p : A × A => Coprime p.1.val p.2.val)
        (fun p => W p.1.val p.2.val)]
      apply finsum_congr
      intro p
      letI := Fintype.ofFinite (inclusionDivisors (commonDivisor p.1.val p.2.val))
      simp only [finsum_eq_sum_of_fintype, ← Finset.sum_mul]
      rw [← finsum_eq_sum_of_fintype, ← coprime_indicator]
      split <;> simp_all
    _ = ∑ᶠ z : Σ p : A × A, inclusionDivisors (commonDivisor p.1.val p.2.val),
          (idealMobius z.2.val : ℂ) * W z.1.1.val z.1.2.val :=
      (finsum_sigma_finite (fun z : Σ p : A × A, inclusionDivisors (commonDivisor p.1.val p.2.val) =>
        (idealMobius z.2.val : ℂ) * W z.1.1.val z.1.2.val)).symm
    _ = ∑ᶠ z : Σ w : A, RemainderColumns S Q w.val X × RemainderColumns S Q w.val X,
          (idealMobius z.1.val : ℂ) * W (product z.1.val z.2.1.val) (product z.1.val z.2.2.val) :=
      (finsum_comp_equiv E (f := fun z => (idealMobius z.2.val : ℂ) * W z.1.1.val z.1.2.val)).symm
    _ = _ := by
      rw [finsum_sigma_finite]
      exact finsum_congr fun _ => finsum_pair_finite _


private theorem finite_local_frequency (K : ℝ) : Finite (LocalFrequency K) := by
  letI : Finite {h : Integer | qElement h ≤ K} := finite_frequency_range _
  exact Finite.of_injective (fun h : LocalFrequency K =>
    (⟨h.val.val, h.property⟩ : {h : Integer | qElement h ≤ K}))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg
      (fun h : {h : Integer | qElement h ≤ K} => h.val) h)))

private theorem radial_cutoff {Φ : ℝ → ℝ} {f : SchwartzMap ℂ ℂ} {CΦ X Y : ℝ}
    (hf : BandlimitedMajorant Φ f CΦ) (hY : 0 < Y) (b c e : NonzeroIdeal) (h : Integer)
    (hb : q b ≤ X) (hc : q c ≤ X) (he : q e ≤ X) :
    RadialSpec.profile (fourier f) (Y * qElement h / (q b * q c * q e)) ≠ 0 →
      qElement h ≤ CΦ * X ^ 3 / Y := by
  intro hz
  have hp : 0 < q b * q c * q e := by have := q_pos b; have := q_pos c; have := q_pos e; positivity
  have hq : 0 ≤ qElement h := sq_nonneg _
  have hle := (hf.2.2.2.2.2 ⟨div_nonneg (mul_nonneg hY.le hq) hp.le, subset_closure hz⟩).2
  have hh := (div_le_iff₀ hp).mp hle
  rw [mul_comm Y] at hh
  refine (le_div_iff₀ hY).mpr (hh.trans (mul_le_mul_of_nonneg_left ?_ hf.1.le))
  have hX := (q_pos b).le.trans hb
  rw [pow_succ, pow_two]
  gcongr

private theorem finite_dual_sum {Φ : ℝ → ℝ} {f : SchwartzMap ℂ ℂ} {CΦ X Y K : ℝ}
    (hf : BandlimitedMajorant Φ f CΦ) (hY : 0 < Y) (hK : CΦ * X ^ 3 / Y ≤ K)
    (b c e : NonzeroIdeal) (hb : q b ≤ X) (hc : q c ≤ X) (he : q e ≤ X) :
    (∑' h : {h : Integer // h ≠ 0}, PairSpec.pairing b c 1 h.val *
        RadialSpec.profile (fourier f) (Y * qElement h.val / (q b * q c * q e))) =
    ∑ᶠ h : LocalFrequency K, PairSpec.pairing b c 1 h.val.val *
        RadialSpec.profile (fourier f) (Y * qElement h.val.val / (q b * q c * q e)) := by
  classical
  letI : Finite (LocalFrequency K) := finite_local_frequency _
  letI := Fintype.ofFinite (LocalFrequency K)
  let w (h : {h : Integer // h ≠ 0}) := PairSpec.pairing b c 1 h.val *
    RadialSpec.profile (fourier f) (Y * qElement h.val / (q b * q c * q e))
  have hs : Function.support w ⊆ {h | qElement h.val ≤ K} := by
    intro h hh
    exact (radial_cutoff hf hY b c e h.val hb hc he (fun hz => hh (mul_eq_zero_of_right _ hz))).trans hK
  change (∑' h, w h) = ∑ᶠ h : LocalFrequency K, w h.val
  rw [finsum_eq_sum_of_fintype]
  letI : Fintype {h : {h : Integer // h ≠ 0} | qElement h.val ≤ K} := Fintype.ofFinite (LocalFrequency K)
  exact (tsum_subtype_eq_of_support_subset hs).symm.trans (tsum_fintype _)

private theorem divisor_norm_le {g e : NonzeroIdeal} (he : g.val ≤ e.val) : q e ≤ q g := by
  obtain ⟨s, hs⟩ := exists_factor he
  rw [q_mul ((congrArg Subtype.val hs).symm)]
  exact le_mul_of_one_le_right (q_pos _).le (q_one_le _)

private theorem expand_nonzero_pair {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (hv : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (ξ₁ : Character M hm) (cξ : Character M hm → ℂ)
    (hphase : ∀ (b c : NonzeroIdeal) (v u : PrimaryResidues M hm),
      IsGood S b.val → IsGood S c.val → Represents b v → Represents c u →
      fixedValue ξ₁ b * star (fixedValue ξ₁ c) * PairSpec.phaseAt S (u / v) =
        ∑ᶠ ξ, cξ ξ * (fixedValue ξ b * star (fixedValue ξ c)))
    {C t d g b c : NonzeroIdeal} (hb : IsGood S b.val) (hc : IsGood S c.val)
    (hbc : Coprime b c) {Φ : ℝ → ℝ} {f : SchwartzMap ℂ ℂ} {CΦ X Y K : ℝ}
    (hf : BandlimitedMajorant Φ f CΦ) (hY : 0 < Y) (hK : CΦ * X ^ 3 / Y ≤ K)
    (hbX : q b ≤ X) (hcX : q c ≤ X) (hgX : q g ≤ X) (A ℓ : ℝ) (U : ℝ → ℂ) :
    (A : ℂ) * (U (q (product g b) / ℓ) * star (U (q (product g c) / ℓ))) *
      nonzeroPairColumns S ξ₁ C d (product g b) (product g c) Y f =
    ∑ᶠ e : inclusionDivisors g, ∑ᶠ h : LocalFrequency K, ∑ᶠ ξ : Character M hm,
      columnTerm cξ ξ (columnRow C t d e.val h.val.val) g b c A ℓ Y f U := by
  classical
  letI : Finite (inclusionDivisors g) := finite_divisors g
  letI : Finite (LocalFrequency K) := finite_local_frequency _
  letI : Finite (Additive (PrimaryResidues M hm)) := group_finite M hm
  letI : Fintype (Additive (PrimaryResidues M hm)) := Fintype.ofFinite _
  letI : Fintype (Character M hm) := AddChar.instFintype (Additive (PrimaryResidues M hm)) ℂ
  letI := Fintype.ofFinite (inclusionDivisors g)
  letI := Fintype.ofFinite (LocalFrequency K)
  let p : {p : NonzeroIdeal × NonzeroIdeal × NonzeroIdeal // Coprime p.2.1 p.2.2} := ⟨(g,b,c),hbc⟩
  have hpair : commonPairsEquiv.symm (product g b, product g c) = p :=
    commonPairsEquiv.symm_apply_apply p
  unfold nonzeroPairColumns
  rw [hpair]
  dsimp only [p]
  rw [hphase b c _ _ hb hc (canonical_residue hv hM hb) (canonical_residue hv hM hc)]
  simp only [finsum_eq_sum_of_fintype]
  have he (e : inclusionDivisors g) :=
    finite_dual_sum hf hY hK b c e.val hbX hcX ((divisor_norm_le e.property).trans hgX)
  simp_rw [he]
  simp only [finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro ξ _
  simp only [columnTerm, columnRow, columnTwist, PairSpec.pairing, extractedFactor,
    star_mul, q, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_mul, sexticSymbol]
  change _ = _
  ring


private theorem finsum_swap {A B : Type*} [Finite A] [Finite B] (W : A → B → ℂ) :
    (∑ᶠ a, ∑ᶠ b, W a b) = ∑ᶠ b, ∑ᶠ a, W a b := by
  classical
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  simpa only [finsum_eq_sum_of_fintype] using (Finset.sum_comm
    (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset B)) (f := W))

private theorem fixed_outer_inclusion {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (hv : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (ξ₁ : Character M hm) (cξ : Character M hm → ℂ)
    (hphase : ∀ (b c : NonzeroIdeal) (v u : PrimaryResidues M hm),
      IsGood S b.val → IsGood S c.val → Represents b v → Represents c u →
      fixedValue ξ₁ b * star (fixedValue ξ₁ c) * PairSpec.phaseAt S (u / v) =
        ∑ᶠ ξ, cξ ξ * (fixedValue ξ b * star (fixedValue ξ c)))
    (C t d : NonzeroIdeal) {Φ : ℝ → ℝ} {f : SchwartzMap ℂ ℂ} {CΦ X Y K : ℝ}
    (hf : BandlimitedMajorant Φ f CΦ) (hY : 0 < Y) (hK : CΦ * X ^ 3 / Y ≤ K)
    (A ℓ : ℝ) (U : ℝ → ℂ) :
    (A : ℂ) *
      (∑ᶠ x₁ : OriginalColumns S C t X, ∑ᶠ x₂ : OriginalColumns S C t X,
        (U (q x₁.val / ℓ) * star (U (q x₂.val / ℓ))) *
          nonzeroPairColumns S ξ₁ C d x₁.val x₂.val Y f) =
    ∑ᶠ g : CommonColumns S (product C t) X,
      ∑ᶠ e : inclusionDivisors g.val, ∑ᶠ h : LocalFrequency K, ∑ᶠ ξ : Character M hm,
        ∑ᶠ w : RemainderColumns S (product C t) g.val X,
          ∑ᶠ n₁ : RemainderColumns S (product g.val (product C t)) w.val (X / q g.val),
          ∑ᶠ n₂ : RemainderColumns S (product g.val (product C t)) w.val (X / q g.val),
            (idealMobius w.val : ℂ) *
              columnTerm cξ ξ (columnRow C t d e.val h.val.val) g.val
                (product w.val n₁.val) (product w.val n₂.val) A ℓ Y f U := by
  classical
  let Q := product C t
  let hS : ∀ P ∈ S, P.IsPrime := fun P hP => (hv.2.2.1 P hP).2
  let V := OriginalColumns S C t X
  let G := CommonColumns S Q X
  let B (g : G) := CoprimePairs (RemainderColumns S Q g.val X)
  letI : Finite V := finite_columns _ _ _
  letI : Finite G := finite_columns _ _ _
  letI (g : G) : Finite (RemainderColumns S Q g.val X) := finite_columns _ _ _
  letI (g : G) : Finite (inclusionDivisors g.val) := finite_divisors _
  letI : Finite (LocalFrequency K) := finite_local_frequency _
  letI : Finite (Additive (PrimaryResidues M hm)) := group_finite M hm
  letI : Fintype (Additive (PrimaryResidues M hm)) := Fintype.ofFinite _
  letI : Fintype (Character M hm) := AddChar.instFintype (Additive (PrimaryResidues M hm)) ℂ
  let E := commonColumnPairsEquiv hS C t X
  let F (x : V × V) : ℂ :=
    (U (q x.1.val / ℓ) * star (U (q x.2.val / ℓ))) *
      nonzeroPairColumns S ξ₁ C d x.1.val x.2.val Y f
  change (A : ℂ) * (∑ᶠ x : V, ∑ᶠ y : V, F (x,y)) = _
  rw [← finsum_pair_finite F, ← finsum_comp_equiv E, finsum_sigma_finite,
    mul_finsum]
  apply finsum_congr
  intro g
  rw [mul_finsum]
  have hExpand (p : B g) : (A : ℂ) * F (E ⟨g,p⟩) =
      ∑ᶠ e : inclusionDivisors g.val, ∑ᶠ h : LocalFrequency K, ∑ᶠ ξ : Character M hm,
        columnTerm cξ ξ (columnRow C t d e.val h.val.val) g.val p.val.1.val p.val.2.val A ℓ Y f U := by
    dsimp only [F]
    rw [← mul_assoc]
    apply expand_nonzero_pair hv hM ξ₁ cξ hphase p.val.1.property.1.1 p.val.2.property.1.1
      p.property hf hY hK _ _ g.property.2.1
    · exact p.val.1.property.2.1.trans (div_le_self (by linarith [q_pos g.val, g.property.2.1]) (q_one_le _))
    · exact p.val.2.property.2.1.trans (div_le_self (by linarith [q_pos g.val, g.property.2.1]) (q_one_le _))
  simp_rw [hExpand]
  rw [finsum_swap]
  apply finsum_congr
  intro e
  rw [finsum_swap]
  apply finsum_congr
  intro h
  rw [finsum_swap]
  exact finsum_congr fun ξ => mobius_column_sum hS (product g.val Q) (X / q g.val)
    (fun b c => columnTerm cξ ξ (columnRow C t d e.val h.val.val) g.val b c A ℓ Y f U)

theorem expansion : SecondPoissonExpandSpec.expansionStatement := by
  classical
  intro I moduli S M hm hv hM Φ f CΦ cI hf hcI H L F totalScale hH hL hF _ hLF ξ₁
  obtain ⟨cξ, hcξ, hphase⟩ := phase_expansion hv hM ξ₁
  refine ⟨cξ, hcξ, ?_⟩
  intro U
  have hcI' : 0 < cI := zero_lt_one.trans_le ((le_max_left _ _).trans hcI)
  have hH' : 0 < H := zero_lt_one.trans_le hH
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hF' : 0 < F := zero_lt_one.trans_le hF
  have hT' : 0 < totalScale := (mul_pos hL' hF').trans_le hLF
  rw [quadraticForm_split hv hM ξ₁ U hf hcI' hH' hL' hF' hT']
  congr 1
  letI : Finite (idealsUpTo (2 * I.upper * L)) := ZCount.ideals_up_to_finite _
  let E := outerEmbedding (S := S) (v := I.upper) (L := L) le_rfl
  letI : Finite (outerPairs S I.upper L) := Finite.of_injective E E.injective
  letI := Fintype.ofFinite (outerPairs S I.upper L)
  letI (Ct : outerPairs S I.upper L) : Finite (inclusionDivisors Ct.val.1) := finite_divisors _
  letI (Ct : outerPairs S I.upper L) := Fintype.ofFinite (inclusionDivisors Ct.val.1)
  unfold expandedSum
  simp only [finsum_eq_sum_of_fintype, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro Ct _
  apply Finset.sum_congr rfl
  intro d _
  have hY : 0 < dualScale cI totalScale H L F Ct.val.1 d.val := by
    have hC := q_pos Ct.val.1
    have hd := q_pos d.val
    unfold dualScale
    positivity
  have hex := fixed_outer_inclusion hv hM ξ₁ cξ hphase Ct.val.1 Ct.val.2 d.val hf hY
    (le_max_left (CΦ * (2 * I.upper * columnScale L Ct.val.1 Ct.val.2) ^ 3 /
      dualScale cI totalScale H L F Ct.val.1 d.val) (H * L / (totalScale * F)))
    (poissonFactor H L F Ct.val.1 d.val) (columnScale L Ct.val.1 Ct.val.2) U
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    using congrArg Complex.re hex

theorem multiplier : multiplierStatement := multiplier_eq

abbrev CommonColumns : SecondPoissonExpandSpec.CommonColumnsType :=
  @SecondPoissonExpandSpec.CommonColumns

abbrev RemainderColumns : SecondPoissonExpandSpec.RemainderColumnsType :=
  @SecondPoissonExpandSpec.RemainderColumns

abbrev LocalFrequency : SecondPoissonExpandSpec.LocalFrequencyType :=
  @SecondPoissonExpandSpec.LocalFrequency

def extractedFactor : SecondPoissonExpandSpec.extractedFactorType :=
  @SecondPoissonExpandSpec.extractedFactor

def columnRow : SecondPoissonExpandSpec.columnRowType :=
  @SecondPoissonExpandSpec.columnRow

def columnTerm : SecondPoissonExpandSpec.columnTermType :=
  @SecondPoissonExpandSpec.columnTerm

def expandedSum : SecondPoissonExpandSpec.expandedSumType :=
  @SecondPoissonExpandSpec.expandedSum

end
end LocalUniformity.Eisenstein.SecondPoissonExpand
