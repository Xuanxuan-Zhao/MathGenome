import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZLocalReflection
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Kub
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.Coprime.Lemmas

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZMask
open scoped BigOperators

namespace LocalUniformity.Eisenstein.ZLocalReflection

open Classical ZLocalReflectionSpec
open KubSpec (Group level reduce W)
open ZMaskSpec (localFourier localWeight)

noncomputable section

noncomputable def local_factor_conditional : localFactorType := localFactor

theorem transport_conditional : transportStatement := by
  intro θ hθ g g₀ hg b d hd A p hp
  rw [hθ g g₀ hg p hp, hd p hp, mul_add, ← tsum_mul_left, mul_assoc]
  congr 1
  apply tsum_congr
  intro h
  exact (mul_assoc A (d h.val) (ZTranslatesSpec.mode h.val p)).symm

private theorem gen_spec (P : NonzeroIdeal) :
    principal (normalizedGenerator P) = P.val :=
  (Eis.normalized_generator_spec P).1.1

private theorem gen_ne_zero (P : NonzeroIdeal) : normalizedGenerator P ≠ 0 := by
  intro h
  exact P.property (by rw [← gen_spec, h, principal, Ideal.span_singleton_eq_bot.mpr rfl])

private theorem gen_mem {P : NonzeroIdeal} {a : Integer} :
    a ∈ P.val ↔ normalizedGenerator P ∣ a := by
  rw [← gen_spec P, principal, Ideal.mem_span_singleton]

private theorem gen_prime {P : NonzeroIdeal} (hP : P.val.IsPrime) :
    Prime (normalizedGenerator P) := by
  apply (Ideal.span_singleton_prime (gen_ne_zero P)).mp
  change (principal (normalizedGenerator P)).IsPrime
  rw [gen_spec P]
  exact hP

private theorem quotient_congr {m x y : Integer} :
    Ideal.Quotient.mk (principal m) x = Ideal.Quotient.mk (principal m) y ↔ m ∣ x - y := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, principal, Ideal.mem_span_singleton]

private theorem embed_ne_zero {x : Integer} (hx : x ≠ 0) : embedding x ≠ 0 := by
  intro h
  exact hx (embedding_injective (h.trans (map_zero embedding).symm))

theorem reduce_fraction_conditional : reduceFractionStatement := by
  intro L ℓ hL
  let d := EuclideanDomain.gcd ℓ L
  obtain ⟨a, ha⟩ := EuclideanDomain.gcd_dvd_left ℓ L
  obtain ⟨c, hc⟩ := EuclideanDomain.gcd_dvd_right ℓ L
  change ℓ = d * a at ha
  change L = d * c at hc
  have hd : d ≠ 0 := by
    intro h
    simp [hc, h] at hL
  have hbez : d = ℓ * EuclideanDomain.gcdA ℓ L + L * EuclideanDomain.gcdB ℓ L :=
    EuclideanDomain.gcd_eq_gcd_ab ℓ L
  have hc' : c ≠ 0 := by
    intro h
    simp [hc, h] at hL
  refine ⟨a, c, d, hc', hd, ⟨EuclideanDomain.gcdA ℓ L, EuclideanDomain.gcdB ℓ L, ?_⟩,
    by rw [hc, mul_comm], by rw [ha, mul_comm]⟩
  apply mul_left_cancel₀ hd
  calc
    d * (EuclideanDomain.gcdA ℓ L * a + EuclideanDomain.gcdB ℓ L * c) =
      ℓ * EuclideanDomain.gcdA ℓ L + L * EuclideanDomain.gcdB ℓ L := by rw [ha, hc]; ring
    _ = d * 1 := by rw [← hbez, mul_one]

private theorem activeProduct_ne_zero (s : Finset NonzeroIdeal) : activeProduct s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun P _ => gen_ne_zero P

private theorem activeProduct_erase {s : Finset NonzeroIdeal} {P : NonzeroIdeal} (hP : P ∈ s) :
    normalizedGenerator P * complementaryProduct s P = activeProduct s :=
  Finset.mul_prod_erase _ _ hP

private theorem active_coprime_of_fixed {S : Set (Ideal Integer)} {w x : Integer}
    {s : Finset NonzeroIdeal} {ℓ : NonzeroIdeal → Integer} (hs : ActiveFamily S w s ℓ)
    (hx : FixedSpec.Supported S x) :
    IsCoprime (activeProduct s) x := by
  apply IsCoprime.prod_left
  intro P hP
  exact (gen_prime (hs P hP).1).coprime_iff_not_dvd.mpr
    fun hd => (hs P hP).2.1 (hx.2 P.val (hs P hP).1 (gen_mem.mpr hd))

private theorem active_excludes {S : Set (Ideal Integer)} {w x : Integer}
    {s : Finset NonzeroIdeal} {ℓ : NonzeroIdeal → Integer} (hs : ActiveFamily S w s ℓ)
    {P : NonzeroIdeal} (hP : P ∈ s) (hx : FixedSpec.Supported S x) : x ∉ P.val :=
  fun h => (hs P hP).2.1 (hx.2 P.val (hs P hP).1 h)

private theorem supported_dvd {S : Set (Ideal Integer)} {L c : Integer}
    (hL : FixedSpec.Supported S L) (hc : c ∣ L) :
    FixedSpec.Supported S c := by
  refine ⟨ne_zero_of_dvd_ne_zero hL.1 hc, ?_⟩
  rintro P hP hmem
  obtain ⟨t, ht⟩ := hc
  exact hL.2 P hP (ht ▸ P.mul_mem_right t hmem)

private theorem fixedModulus_dvd_sq {L : Integer} :
    level * L ∣ fixedModulus L ^ 2 := by
  refine dvd_trans ?_ (dvd_pow_self _ (by decide))
  exact ⟨L, by unfold fixedModulus; ring⟩

private theorem fixed_modulus_supported {S : Set (Ideal Integer)} {L : Integer}
    (hL : FixedSpec.Supported S L) (hRL : level ∣ L) :
    FixedSpec.Supported S (fixedModulus L ^ 2) := by
  have hR := supported_dvd hL hRL
  refine ⟨pow_ne_zero _ (mul_ne_zero hR.1 (pow_ne_zero _ hL.1)), ?_⟩
  intro P hP hm
  rcases hP.mem_or_mem (hP.mem_of_pow_mem _ hm) with hm | hm
  · exact hR.2 P hP hm
  · exact hL.2 P hP (hP.mem_of_pow_mem _ hm)

theorem lift_active_conditional : liftStatement := by
  intro S w L hL hRL s ℓ hs
  have step (P : NonzeroIdeal) (hP : P ∈ s) :
      ∃ y : Integer, Ideal.Quotient.mk P.val y = Ideal.Quotient.mk P.val (ℓ P) ∧
        fixedModulus L ^ 2 ∣ y := by
    obtain ⟨u, v, huv⟩ := (gen_prime (hs P hP).1).coprime_iff_not_dvd.mpr
      (fun hx => active_excludes hs hP (fixed_modulus_supported hL hRL) (gen_mem.mpr hx))
    refine ⟨v * fixedModulus L ^ 2 * ℓ P, ?_, ⟨v * ℓ P, by ring⟩⟩
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    apply gen_mem.mpr
    refine ⟨-u * ℓ P, ?_⟩
    calc
      v * fixedModulus L ^ 2 * ℓ P - ℓ P =
          (u * normalizedGenerator P + v * fixedModulus L ^ 2 - 1) * ℓ P -
            u * normalizedGenerator P * ℓ P := by ring
      _ = _ := by rw [huv]; ring
  exact ⟨fun P => if hP : P ∈ s then choose (step P hP) else 0,
    fun P hP => by simpa only [dite_eq_left hP] using choose_spec (step P hP)⟩

private theorem complementary_clean {s : Finset NonzeroIdeal} {S : Set (Ideal Integer)}
    {w : Integer} {ℓ : NonzeroIdeal → Integer} (hs : ActiveFamily S w s ℓ)
    {P : NonzeroIdeal} (hP : P ∈ s) :
    complementaryProduct s P ∉ P.val := by
  refine (gen_prime (hs P hP).1).coprime_iff_not_dvd.mp
    (IsCoprime.prod_right ?_) ∘ gen_mem.mp
  intro Q hQ
  have hPQ : P ≠ Q := Ne.symm (Finset.ne_of_mem_erase hQ)
  apply (gen_prime (hs P hP).1).coprime_iff_not_dvd.mpr
  intro hd
  have hle : Q.val ≤ P.val := by
    rw [← gen_spec Q, principal, Ideal.span_singleton_le_iff_mem]
    exact gen_mem.mpr hd
  have he := ((Residue.prime_residue Q (hs Q (Finset.mem_of_mem_erase hQ)).1).1.eq_of_le
    (hs P hP).1.ne_top hle)
  exact hPQ (Subtype.ext he.symm)

private theorem numerator_mod_prime {s : Finset NonzeroIdeal} {P : NonzeroIdeal}
    (hP : P ∈ s) (aF cF : Integer) (ℓ : NonzeroIdeal → Integer) :
    Ideal.Quotient.mk P.val (numerator aF cF s ℓ) =
      Ideal.Quotient.mk P.val (cF * complementaryProduct s P * ℓ P) := by
  have hz : Ideal.Quotient.mk P.val (normalizedGenerator P) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (gen_mem.mpr dvd_rfl)
  have hr : Ideal.Quotient.mk P.val (activeProduct s) = 0 := by
    rw [← activeProduct_erase hP, map_mul, hz, zero_mul]
  have hs :
      (∑ Q ∈ s, Ideal.Quotient.mk P.val (complementaryProduct s Q * ℓ Q)) =
        Ideal.Quotient.mk P.val (complementaryProduct s P * ℓ P) := by
    apply Finset.sum_eq_single_of_mem P hP
    intro Q hQ hQP
    have hPe : P ∈ s.erase Q := Finset.mem_erase.mpr ⟨Ne.symm hQP, hP⟩
    have he : normalizedGenerator P ∣ complementaryProduct s Q :=
      Finset.dvd_prod_of_mem normalizedGenerator hPe
    rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (gen_mem.mpr he), zero_mul]
  simp only [map_mul] at hs
  simp only [numerator, map_add, map_mul, hr, mul_zero, zero_add, map_sum, hs, mul_assoc]

theorem reduced_shift_conditional : reducedShiftStatement := by
  intro moduli S hS w L aF cF hL hcF hcop s ℓ hs
  dsimp only
  have hCF := supported_dvd hL hcF
  have hr := activeProduct_ne_zero s
  have hc := mul_ne_zero hCF.1 hr
  refine ⟨hc, ?_, ?_⟩
  · apply IsCoprime.mul_right
    · unfold numerator
      apply IsCoprime.add_mul_left_left
      exact hcop.mul_left (active_coprime_of_fixed hs hCF)
    · apply IsCoprime.prod_right
      intro P hP
      apply ((gen_prime (hs P hP).1).coprime_iff_not_dvd.mpr ?_).symm
      intro hd
      have hz : Ideal.Quotient.mk P.val (numerator aF cF s ℓ) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (gen_mem.mpr hd)
      rw [numerator_mod_prime hP, Ideal.Quotient.eq_zero_iff_mem] at hz
      rcases (hs P hP).1.mem_or_mem hz with h | h
      · rcases (hs P hP).1.mem_or_mem h with h | h
        · exact active_excludes hs hP hCF h
        · exact complementary_clean hs hP h
      · exact (hs P hP).2.2.2 h
  · unfold denominator
    rw [div_eq_iff (embed_ne_zero hc)]
    simp only [numerator, map_add, map_mul, map_sum, add_mul, Finset.sum_mul]
    congr 1
    · field_simp [embed_ne_zero hCF.1]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro P hP
      have hprod := congrArg embedding (activeProduct_erase hP)
      rw [map_mul] at hprod
      rw [← hprod]
      field_simp [embed_ne_zero (gen_ne_zero P)]

private def makeMatrix (a b c δ : Integer) (hd : a * δ - b * c = 1) : Group :=
  ⟨!![a, b; c, δ], by simpa [Matrix.det_fin_two_of] using hd⟩

private theorem congr_residue {m x y : Integer} (h : m ∣ x - y) :
    Ideal.Quotient.mk (principal m) x = Ideal.Quotient.mk (principal m) y :=
  quotient_congr.mpr h

theorem matrix_choice_conditional : matrixChoiceStatement := by
  intro moduli S hS L aF cF hL hRL hcF hcop ρ
  let m := level * cF
  have hm : m ∣ fixedModulus L ^ 2 :=
    (mul_dvd_mul_left level hcF).trans fixedModulus_dvd_sq
  have hRm : level ∣ m := dvd_mul_right _ _
  by_cases hex : ∃ (w : Integer) (s : Finset NonzeroIdeal) (ℓ : NonzeroIdeal → Integer),
      ActiveFamily S w s ℓ ∧ (∀ P ∈ s, fixedModulus L ^ 2 ∣ ℓ P) ∧
        Ideal.Quotient.mk (principal (fixedModulus L ^ 2)) (activeProduct s) = ρ
  · obtain ⟨w₀, s₀, ℓ₀, hs₀, hl₀, hr₀⟩ := hex
    let a₀ := numerator aF cF s₀ ℓ₀
    let c₀ := denominator cF s₀
    obtain ⟨δ₀, β₀, hdet₀⟩ := (reduced_shift_conditional moduli S hS w₀ L aF cF
      hL hcF hcop s₀ ℓ₀ hs₀).2.1
    let g₀ := makeMatrix a₀ (-β₀) c₀ δ₀ (by linear_combination hdet₀)
    have hf := (active_coprime_of_fixed hs₀ (supported_dvd hL hcF)).mul_right
      (active_coprime_of_fixed hs₀ (supported_dvd hL hRL))
    obtain ⟨x, y, hxy⟩ := hf
    let t := Ideal.Quotient.mk (principal m) (x * δ₀)
    have ht : m ∣ activeProduct s₀ * Quotient.out t - δ₀ := by
      apply quotient_congr.mp
      rw [map_mul, Ideal.Quotient.mk_out, ← map_mul]
      apply congr_residue
      refine ⟨-y * δ₀, ?_⟩
      unfold m
      linear_combination δ₀ * hxy
    refine ⟨g₀, t, ?_⟩
    intro w s ℓ hs hℓ hr
    let a := numerator aF cF s ℓ
    let c := denominator cF s
    change ∃ g : Group, g.val 0 0 = a ∧ g.val 1 0 = c ∧
      Matrix.SpecialLinearGroup.map reduce g = Matrix.SpecialLinearGroup.map reduce g₀ ∧
      Ideal.Quotient.mk (principal m) (activeProduct s * Quotient.out t) =
        Ideal.Quotient.mk (principal m) (g.val 1 1)
    have hrm := hm.trans (quotient_congr.mp (hr.trans hr₀.symm))
    have hsum (s' : Finset NonzeroIdeal) (ℓ' : NonzeroIdeal → Integer)
        (hh : ∀ P ∈ s', fixedModulus L ^ 2 ∣ ℓ' P) :
        m ∣ ∑ P ∈ s', complementaryProduct s' P * ℓ' P :=
      Finset.dvd_sum fun P hp => dvd_mul_of_dvd_right (hm.trans (hh P hp)) _
    have ha : m ∣ a - a₀ := by
      unfold a a₀ numerator
      convert dvd_sub
        (dvd_add (dvd_mul_of_dvd_right hrm aF)
          (dvd_mul_of_dvd_right (hsum s ℓ hℓ) cF))
        (dvd_mul_of_dvd_right (hsum s₀ ℓ₀ hl₀) cF) using 1
      ring
    have hc : m ∣ c - c₀ := by
      unfold c c₀ denominator
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right hrm _
    obtain ⟨k, hk⟩ : m ∣ 1 - (a * δ₀ + β₀ * c) := by
      convert dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left ha δ₀)
        (dvd_mul_of_dvd_right hc β₀)) using 1
      change _ = _ at hdet₀
      linear_combination -hdet₀
    obtain ⟨u, v, huv⟩ := (reduced_shift_conditional moduli S hS w L aF cF
      hL hcF hcop s ℓ hs).2.1
    let δ := δ₀ + m * k * u
    let b := -β₀ - m * k * v
    let g := makeMatrix a b c δ (by
      dsimp [δ, b]
      change u * a + v * c = 1 at huv
      linear_combination (m*k) * huv - hk)
    have hδ : m ∣ δ - δ₀ := ⟨k * u, by dsimp [δ]; ring⟩
    have hb : m ∣ b - (-β₀) := ⟨-(k * v), by dsimp [b]; ring⟩
    refine ⟨g, rfl, rfl, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j
      · exact congr_residue (hRm.trans ha)
      · exact congr_residue (hRm.trans hb)
      · exact congr_residue (hRm.trans hc)
      · exact congr_residue (hRm.trans hδ)
    · apply congr_residue
      change m ∣ activeProduct s * Quotient.out t - δ
      convert dvd_sub (dvd_add (dvd_mul_of_dvd_left hrm (Quotient.out t)) ht) hδ using 1
      ring
  · exact ⟨1, 0, fun w s ℓ hs hℓ hr => (hex ⟨w, s, ℓ, hs, hℓ, hr⟩).elim⟩

theorem finite_references_conditional : finiteReferencesStatement := by
  intro moduli S hS L hL hRL
  let Q := Integer ⧸ principal L
  let V := Integer ⧸ principal (fixedModulus L ^ 2)
  let : Finite Q := Symbols.finite_residue (ZMaskSpec.elementIdeal L hL.1)
  let : Finite V := Symbols.finite_residue
    (ZMaskSpec.elementIdeal _ (fixed_modulus_supported hL hRL).1)
  let := Fintype.ofFinite (Q × V)
  have hFrac (z : Q) := reduce_fraction_conditional L (Quotient.out z) hL.1
  choose a c d hc hd hac hLcd hzd using hFrac
  have hmatrix (z : Q) (ρ : V) :=
    matrix_choice_conditional moduli S hS L (a z) (c z) hL hRL ⟨d z, hLcd z⟩ (hac z) ρ
  choose g₀ t ht using hmatrix
  refine ⟨Finset.univ.image (fun z : Q × V => g₀ z.1 z.2),
    Finset.univ.image (fun z : Q × V => fixedAdditiveFactor (c z.1) (Quotient.out (t z.1 z.2))),
    fun z => ⟨a z, c z, d z, hc z, hd z, hac z, hLcd z, hzd z, fun ρ => ?_⟩⟩
  exact ⟨g₀ z ρ, Finset.mem_image.mpr ⟨(z, ρ), Finset.mem_univ _, rfl⟩, t z ρ,
    Finset.mem_image.mpr ⟨(z, ρ), Finset.mem_univ _, rfl⟩, ht z ρ⟩


attribute [local instance] Ideal.Quotient.field

private theorem local_fourier_units (P : NonzeroIdeal) [P.val.IsMaximal]
    [Finite (Integer ⧸ P.val)] (j : Fin 6) (x : Integer ⧸ P.val) :
    (idealNorm P : ℂ) * localFourier P j x =
      ∑ᶠ v : (Integer ⧸ P.val)ˣ, localWeight P j (v : Integer ⧸ P.val) *
        residuePhase P (-(x * v)) := by
  let F := Integer ⧸ P.val
  let := Fintype.ofFinite F
  have hn : (idealNorm P : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := F)).ne'
  unfold localFourier ZMaskSpec.fourier
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  let f : F → ℂ := fun v => localWeight P j v * residuePhase P (-(x * v))
  change (∑ᶠ v, f v) = ∑ᶠ u : Fˣ, f ↑u
  let e : Fˣ ≃ {v : F // v ≠ 0} :=
    ⟨fun u => ⟨u, Units.ne_zero u⟩, fun v => Units.mk0 v.val v.property,
      fun u => Units.ext rfl, fun v => Subtype.ext rfl⟩
  rw [← finsum_comp_equiv e.symm]
  change (∑ᶠ v : F, f v) = ∑ᶠ v : {v : F // v ≠ 0}, f v.val
  symm
  calc
    _ = ∑ᶠ v ∈ {v : F | v ≠ 0}, f v :=
      finsum_subtype_eq_finsum_cond (fun v : F => v ≠ 0)
    _ = ∑ᶠ v : F, f v := by
      rw [finsum_mem_def]
      apply finsum_congr
      intro v
      by_cases hv : v = 0
      · subst v
        simp [f, localWeight]
      · exact Set.indicator_of_mem hv _

theorem local_sums_conditional (hFourier : ZMaskSpec.localFourierStatement) :
    localSumsStatement := by
  intro P hP h6 j
  let F := Integer ⧸ P.val
  let hres := Residue.prime_residue P hP
  let : P.val.IsMaximal := hres.1
  let : Finite F := hres.2.1
  let q : ℝ := idealNorm P
  let r : ℝ := Real.sqrt q
  have nonzeroCard : idealNorm P ≠ 0 := (Nat.card_pos (α := F)).ne'
  have hq : 0 < q := by
    dsimp [q]
    exact_mod_cast Nat.pos_of_ne_zero nonzeroCard
  have hq1 : 1 ≤ q := by
    dsimp [q]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr nonzeroCard
  have hr : 0 < r := Real.sqrt_pos.2 hq
  have hrr : r ^ 2 = q := Real.sq_sqrt hq.le
  have hrrC : (r : ℂ) ^ 2 = (idealNorm P : ℂ) := by exact_mod_cast hrr
  have hqC : (idealNorm P : ℂ) ≠ 0 := by exact_mod_cast nonzeroCard
  have hrDef : Real.sqrt (idealNorm P : ℝ) = r := rfl
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hnq : ‖(idealNorm P : ℂ)‖ = q := by simp [q]
  have hnr : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr]
  obtain ⟨χ, hχ, horder⟩ := Symbols.residue_symbol_order 6 P (Or.inr (Or.inr rfl)) hP (by simpa using h6)
  have hW (i : Fin 6) (v : F) : localWeight P i v = (χ ^ i.val) v := by
    by_cases hv : v = 0
    · rw [hv, (χ ^ i.val).map_zero]
      simp [localWeight]
    · rw [localWeight, ite_eq_right hv, ← hχ]
      exact (MulChar.pow_apply_coe χ i.val (Units.mk0 v hv)).symm
  have hmul (i : Fin 6) (x y : F) :
      localWeight P i (x * y) = localWeight P i x * localWeight P i y := by
    simp only [hW, map_mul]
  have hnorm (i : Fin 6) (v : Fˣ) : ‖localWeight P i (v : F)‖ = 1 := by
    have he : (χ (v : F)) ^ 6 = 1 := by
      have he := congrArg (fun A : MulChar F ℂ => A (v : F)) (pow_orderOf_eq_one χ)
      simpa only [horder, MulChar.pow_apply_coe, MulChar.one_apply_coe] using he
    have hn : ‖χ (v : F)‖ = 1 := by
      apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : (6 : ℕ) ≠ 0)).mp
      rw [← norm_pow, he, norm_one]
    rw [hW, MulChar.pow_apply_coe, norm_pow, hn, one_pow]
  have hinv (i : Fin 6) (v : Fˣ) :
      (localWeight P i (v : F))⁻¹ = localWeight P i (↑v⁻¹ : F) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← hmul, ← Units.val_mul, mul_inv_cancel, Units.val_one, hW, map_one]
  have hadd (v : Fˣ) : localWeight P (j + 2) (v : F) =
      localWeight P j (v : F) * localWeight P 2 (v : F) := by
    simp only [hW]
    have e : (j + 2 : Fin 6).val = (j.val + 2) % 6 := rfl
    rw [e, show χ ^ ((j.val + 2) % 6) = χ ^ (j.val + 2) by
      simpa only [horder] using pow_mod_orderOf χ (j.val + 2), pow_add, MulChar.mul_apply]
    rfl
  have hoff (i : Fin 6) (hi : i = 0) (x : F) := (hFourier P hP h6 i).1 hi x
  have hon (i : Fin 6) (hi : i ≠ 0) := (hFourier P hP h6 i).2 hi
  have inactive : (localFourier P j 0 ≠ 0 → j = 0) ∧ ‖localFourier P j 0‖ ≤ 1 := by
    by_cases hj : j = 0
    · refine ⟨fun _ => hj, ?_⟩
      rw [hoff j hj, ite_eq_left rfl]
      have he : ‖(1 : ℂ) - (idealNorm P : ℂ)⁻¹‖ = |1 - q⁻¹| := by
        simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv,
          q, Complex.ofReal_natCast, Real.norm_eq_abs] using Complex.norm_real (1 - q⁻¹)
      rw [he, abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hq1))]
      exact sub_le_self _ (inv_nonneg.mpr hq.le)
    · rw [(hon j hj).1]
      exact ⟨fun h => (h rfl).elim, by simp⟩
  obtain ⟨pref, hpref, hnormpref⟩ :
      ∃ pref : ℂ, (∀ v : Fˣ, localFourier P j (v : F) = pref * (localWeight P j (v : F))⁻¹) ∧
        ‖pref‖ = if j = 0 then q⁻¹ else r⁻¹ := by
    by_cases hj : j = 0
    · refine ⟨-(idealNorm P : ℂ)⁻¹, ?_, by simp [hj, norm_inv, q]⟩
      intro v
      rw [hoff j hj, ite_eq_right (Units.ne_zero v), hj, hW, Fin.val_zero, pow_zero,
        MulChar.one_apply_coe, inv_one, mul_one]
    · obtain ⟨ε, he, hex⟩ := (hon j hj).2
      exact ⟨ε * (r : ℂ)⁻¹, fun v => hex v (Units.ne_zero v),
        by rw [ite_eq_right hj, norm_mul, he, norm_inv, hnr, one_mul]⟩
  refine ⟨inactive.1, inactive.2, fun u R => ?_⟩
  let k : Fˣ := R⁻¹ * (u⁻¹)^2
  let D := pref * (localWeight P 2 (u : F))⁻¹ * (idealNorm P : ℂ)
  have hD : ‖D‖ = (if j = 0 then q⁻¹ else r⁻¹) * q := by
    simp only [D, norm_mul, norm_inv, hnorm, inv_one, mul_one, hnq, hnormpref]
  have hsum (h : F) : activeSum P j u R h = D * localFourier P (j + 2) ((k : F) * h) := by
    unfold activeSum D
    rw [mul_assoc, local_fourier_units P, mul_finsum]
    apply finsum_eq_of_bijective (fun v : Fˣ => v⁻¹) inv_involutive.bijective
    intro v
    rw [hpref, hmul, mul_inv_rev, hadd, hinv, hinv 2 v]
    simp only [k, Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  by_cases h4 : j = 4
  · have hj : j ≠ 0 := by simp [h4]
    have hz : j + 2 = 0 := by rw [h4]; decide
    refine ⟨D * (r : ℂ) * (idealNorm P : ℂ)⁻¹, ?_, fun h => ?_⟩
    · rw [norm_mul, norm_mul, hD, hnr, norm_inv, hnq, ite_eq_right hj]
      field_simp
      rfl
    rw [hsum, hoff _ hz, localFactor, ite_eq_left h4, hrDef]
    have hk (h : F) : (k : F) * h = 0 ↔ h = 0 := mul_eq_zero.trans (or_iff_right (Units.ne_zero k))
    rw [show ((k : F) * h = 0) = (h = 0) from propext (hk h)]
    by_cases hh : h = 0 <;> simp only [hh, ite_true, ite_false] <;> field_simp <;> ring
  · have hz : j + 2 ≠ 0 := by
      revert h4
      fin_cases j <;> decide
    obtain ⟨ε, he, hex⟩ := (hon _ hz).2
    let E := D * ε * (r : ℂ)⁻¹ * (localWeight P (j + 2) (k : F))⁻¹
    have hscale : ∀ h : F, activeSum P j u R h = E * (localWeight P (j + 2) h)⁻¹ := by
      intro h
      by_cases hh : h = 0
      · simp [hh, hsum, (hon _ hz).1, localWeight]
      · rw [hsum, hex _ (mul_ne_zero (Units.ne_zero k) hh), hmul, mul_inv_rev]
        unfold E
        ring
    have hEn : ‖E‖ = (if j = 0 then r⁻¹ else 1) := by
      simp only [E, norm_mul, norm_inv, hD, hnorm, he, mul_one, inv_one, hnr]
      by_cases hj : j = 0
      · simp only [hj, ite_true]
        field_simp
      · simp only [hj, ite_false, ← hrr]
        field_simp
    by_cases hj : j = 0
    · refine ⟨E * (r : ℂ), ?_, fun h => ?_⟩
      · rw [norm_mul, hEn, ite_eq_left hj, hnr, inv_mul_cancel₀ hr.ne']
      · rw [hscale, localFactor, ite_eq_right h4, ite_eq_left hj, hrDef]
        field_simp
    · refine ⟨E, by rw [hEn, ite_eq_right hj], fun h => ?_⟩
      simp [localFactor, h4, hj, hscale]


open private phase_add phase_integral from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

private theorem phase_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [phase, trace, additivePhase]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, phase_add, ih]

theorem additive_crt_conditional : additiveCRTStatement := by
  intro moduli S hS w L aF cF hL hRL hcF hcop s ℓ hs δ t hδ ht u v R huv h
  let m := level * cF
  let r := activeProduct s
  let D := m * r
  let d (P : NonzeroIdeal) := m * complementaryProduct s P
  let z (P : NonzeroIdeal) : Integer ⧸ P.val :=
    -((↑((R P)⁻¹) : Integer ⧸ P.val) * ↑((u P)⁻¹) ^ 2 *
      ↑((v P)⁻¹) * Ideal.Quotient.mk P.val h)
  let y (P : NonzeroIdeal) := Quotient.out (z P)
  let n := -(h * δ)
  let N := r * (-(h * t)) + ∑ P ∈ s, d P * y P
  have hL2 : FixedSpec.Supported S (L ^ 2) :=
    ⟨pow_ne_zero _ hL.1, fun P hp hmem => hL.2 P hp (hp.mem_of_pow_mem _ hmem)⟩
  have hm : FixedSpec.Supported S m :=
    supported_dvd hL2 (by simpa [m, pow_two] using mul_dvd_mul hRL hcF)
  have hD : D ≠ 0 := mul_ne_zero hm.1 (activeProduct_ne_zero s)
  have hdp (P : NonzeroIdeal) (hP : P ∈ s) :
      normalizedGenerator P * d P = D := by
    dsimp [D, d, r]
    rw [← activeProduct_erase hP]
    ring
  have hcrt : D ∣ n - N := by
    refine (active_coprime_of_fixed hs hm).symm.mul_dvd ?_ ?_
    · have hsum : m ∣ ∑ P ∈ s, d P * y P :=
        Finset.dvd_sum fun P _ => ⟨complementaryProduct s P * y P, by dsimp [d]; ring⟩
      convert dvd_sub (dvd_mul_of_dvd_right ht h) hsum using 1
      dsimp [n, N, r]
      ring
    · apply Finset.prod_dvd_of_coprime
      · intro P hp Q hQ hPQ
        apply (gen_prime (hs P hp).1).coprime_iff_not_dvd.mpr
        intro hd
        have hdiv : complementaryProduct s P ∈ P.val := gen_mem.mpr
          (hd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hPQ, hQ⟩)))
        exact complementary_clean hs hp hdiv
      · intro P hP
        apply gen_mem.mp
        apply (Ideal.Quotient.eq_zero_iff_mem).mp
        let f := Ideal.Quotient.mk P.val
        have hzero : f (normalizedGenerator P) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (gen_mem.mpr dvd_rfl)
        have hzr : f r = 0 := by
          dsimp [r]
          rw [← activeProduct_erase hP, map_mul, hzero, zero_mul]
        have hterm :
            ∑ Q ∈ s, f (d Q * y Q) = f (d P * y P) := by
          apply Finset.sum_eq_single_of_mem P hP
          intro Q hQ hQP
          have hdiv := Finset.dvd_prod_of_mem normalizedGenerator
            (show P ∈ s.erase Q from Finset.mem_erase.mpr ⟨Ne.symm hQP, hP⟩)
          have hzQ : f (complementaryProduct s Q) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (gen_mem.mpr hdiv)
          dsimp [d]
          rw [map_mul, map_mul, hzQ, mul_zero, zero_mul]
        have hi : f (numerator aF cF s ℓ) * f δ = 1 := by
          have hpδ : normalizedGenerator P ∣ numerator aF cF s ℓ * δ - 1 :=
            (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem normalizedGenerator hP) cF).trans hδ
          have hpδ' := Ideal.Quotient.eq_zero_iff_mem.mpr (gen_mem.mpr hpδ)
          simp only [map_sub, map_mul, map_one, sub_eq_zero] at hpδ'
          exact hpδ'
        rw [numerator_mod_prime hP] at hi
        change f (_ * _ * _) * f δ = 1 at hi
        have ha : f δ = (↑((u P)⁻¹) : Integer ⧸ P.val) * ↑((v P)⁻¹) := by
          rw [map_mul, ← (huv P hP).1, ← (huv P hP).2.1] at hi
          calc
            f δ = (↑((u P)⁻¹) * ↑((v P)⁻¹)) *
                (((u P : (Integer ⧸ P.val)ˣ) : Integer ⧸ P.val) * ↑(v P) * f δ) := by
              rw [show (↑((u P)⁻¹) * ↑((v P)⁻¹)) *
                  ((↑(u P) : Integer ⧸ P.val) * ↑(v P) * f δ) =
                  (↑((u P)⁻¹) * ↑(u P)) * (↑((v P)⁻¹) * ↑(v P)) * f δ by ring]
              simp [← Units.val_mul]
            _ = _ := by rw [hi, mul_one]
        have hd : f (d P) = (R P : Integer ⧸ P.val) * (u P : Integer ⧸ P.val) := by
          dsimp [d, m]
          rw [mul_assoc, map_mul, (huv P hP).1, (huv P hP).2.2]
        have hy : f (y P) = z P := Ideal.Quotient.mk_out _
        rw [map_sub]
        apply sub_eq_zero.mpr
        change f (-(h * δ)) = f (r * (-(h * t)) + ∑ P ∈ s, d P * y P)
        rw [map_neg, map_mul, map_add, map_mul, hzr, zero_mul, zero_add, map_sum,
          hterm, map_mul, hd, hy, ha]
        dsimp [z]
        rw [show (↑(R P) * ↑(u P)) *
            -(↑((R P)⁻¹) * ↑((u P)⁻¹) ^ 2 * ↑((v P)⁻¹) * f h) =
            -( (↑(R P) * ↑((R P)⁻¹)) * (↑(u P) * ↑((u P)⁻¹)) *
              ↑((u P)⁻¹) * ↑((v P)⁻¹) * f h) by ring]
        simp [← Units.val_mul]
        ring
  obtain ⟨b, hb⟩ := hcrt
  have hfactor : embedding n / embedding D =
      embedding (-(h * t)) / embedding m +
        ∑ P ∈ s, embedding (y P) / embedding (normalizedGenerator P) + embedding b := by
    apply (div_eq_iff (embed_ne_zero hD)).2
    have hNb : n = N + D * b := by linear_combination hb
    rw [hNb]
    simp only [N, map_add, map_sum, map_mul, add_mul, Finset.sum_mul]
    have hmD : embedding D = embedding m * embedding r := map_mul _ _ _
    have hfirst : embedding (-(h * t)) / embedding m * embedding D =
        embedding r * embedding (-(h * t)) := by
      rw [hmD]
      field_simp [embed_ne_zero hm.1]
    have hsum :
        (∑ P ∈ s, embedding (y P) / embedding (normalizedGenerator P) * embedding D) =
        ∑ P ∈ s, embedding (d P) * embedding (y P) := by
      apply Finset.sum_congr rfl
      intro P hP
      rw [← hdp P hP, map_mul]
      field_simp [embed_ne_zero (gen_ne_zero P)]
    rw [hfirst, hsum]
    ring
  have hEqD : level * denominator cF s = D := by unfold D m r denominator; ring
  rw [hEqD]
  change phase (embedding n / embedding D) =
    phase (embedding (-(h * t)) / embedding m) * ∏ P ∈ s, residuePhase P (z P)
  rw [hfactor, phase_add, phase_integral, mul_one, phase_add, phase_sum]
  rfl


open private primary_factor primaryIdeal_eq cubic_mul cubic_pow cubic_pow_three cubic_neg
  cubic_recip cubic_congr_dvd coprime_unit_left W_unramified W_ramified unramified_pair
  unramified_factor three_dvd_level level_dvd_pow unit_eq_of_mod_three sub_eq_mul_sub
  unit_period lambda_period coprime_subst_right from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Kub
open private primary_mul primary_not_lambda lambda_prime from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

private theorem cubic_norm (I : NonzeroIdeal) {a c : Integer} (hc : IsPrimary c)
    (he : principal c = I.val) (h : IsCoprime a c) : ‖cubicSymbol I a‖ = 1 := by
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : (3 : ℕ) ≠ 0)).mp
  rw [← norm_pow, cubic_pow_three I hc he h, norm_one]

private theorem prime_outside_six {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hS : ValidExclusions moduli S) {P : NonzeroIdeal} (hp : P.val.IsPrime)
    (hnot : P.val ∉ S) : (6 : Integer) ∉ P.val := by
  intro hm
  rw [show (6 : Integer) = 2 * 3 by decide] at hm
  exact hnot (hS.2.2.2 _ P.property hp ((hp.mem_or_mem hm).imp_right Or.inl))

private theorem active_primary {moduli S w s ℓ} (hS : ValidExclusions moduli S)
    (hs : ActiveFamily S w s ℓ) : IsPrimary (activeProduct s) := by
  unfold activeProduct
  apply Finset.prod_induction _ (fun x => IsPrimary x) (fun _ _ => primary_mul)
    (by simp [IsPrimary])
  intro P hP
  have hp := (hs P hP).1
  apply Eis.normalized_generator_primary
  have h₃ : (3 : Integer) ∉ P.val :=
    fun hm => (hs P hP).2.1 (hS.2.2.2 _ P.property hp (Or.inr (Or.inl hm)))
  rw [← gen_spec P]
  exact ((Ideal.isCoprime_span_singleton_iff _ _).mpr
    ((gen_prime hp).coprime_iff_not_dvd.mpr (fun he => h₃ (gen_mem.mpr he)))).sup_eq

private theorem active_cubic_product {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hS : ValidExclusions moduli S) {w : Integer} {s : Finset NonzeroIdeal}
    {ℓ : NonzeroIdeal → Integer} (hs : ActiveFamily S w s ℓ) (a : Integer) :
    cubicSymbol (ZMaskSpec.elementIdeal _ (activeProduct_ne_zero s)) a =
      ∏ P ∈ s, localWeight P 2 (Ideal.Quotient.mk P.val a) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact Symbols.symbol_unit_denominator 3 _ 1 _
      (by change principal (activeProduct ∅) = ⊤; simp [activeProduct, principal])
  | insert P s hP ih =>
    have hs' : ActiveFamily S w s ℓ := fun Q hQ => hs Q (Finset.mem_insert_of_mem hQ)
    have hp := (hs P (Finset.mem_insert_self _ _)).1
    have hnot := (hs P (Finset.mem_insert_self _ _)).2.1
    have hmax := (Residue.prime_residue P hp).1
    have hgood : IsGood S P.val := by
      intro Q hQ hpq
      exact hnot ((hmax.eq_of_le (hS.2.2.1 Q hQ).2.ne_top hpq).symm ▸ hQ)
    have he := (Symbols.symbol_good_powers moduli S P hS hgood a).1
    rw [Symbols.symbol_prime_power 6 2 P P 1 a hp (pow_one _).symm, pow_one] at he
    have hlocal : localWeight P 2 (Ideal.Quotient.mk P.val a) = localSymbolPower 6 P 2 a := by
      by_cases ha : a ∈ P.val
      · simp [localWeight, localSymbolPower, ha, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      · have hn : Ideal.Quotient.mk P.val a ≠ 0 :=
          fun h => ha (Ideal.Quotient.eq_zero_iff_mem.mp h)
        simp [localWeight, localSymbolPower, ha, hn]
    rw [cubicSymbol, Symbols.symbol_mul_denominator 3 1 P
      (ZMaskSpec.elementIdeal _ (activeProduct_ne_zero s)) _ a (by
        change principal (activeProduct (insert P s)) = P.val * principal (activeProduct s)
        rw [activeProduct, Finset.prod_insert hP, principal, ← Ideal.span_singleton_mul_span_singleton]
        change principal (normalizedGenerator P) * principal (activeProduct s) = _
        rw [gen_spec]), ← cubicSymbol, ← cubicSymbol, ← he, ← hlocal,
      ih hs', Finset.prod_insert hP]

private theorem fixed_cubic_congr {x d e : Integer} {I J : NonzeroIdeal}
    (hd : IsPrimary d) (he : IsPrimary e) (hI : principal d = I.val)
    (hJ : principal e = J.val) (hx : x ≠ 0) (hxd : IsCoprime x d) (hxe : IsCoprime x e)
    (hde : level * x ∣ d - e) : cubicSymbol I x = cubicSymbol J x := by
  obtain ⟨u, k, c, hc, hC, hx'⟩ := primary_factor x hx
  have hcd : IsCoprime c d := hxd.of_isCoprime_of_dvd_left
    ((dvd_mul_left _ _).trans (dvd_of_eq hx'.symm))
  have hce : IsCoprime c e := hxe.of_isCoprime_of_dvd_left
    ((dvd_mul_left _ _).trans (dvd_of_eq hx'.symm))
  have hlevel := (dvd_mul_right level x).trans hde
  have hcx : c ∣ x := (dvd_mul_left _ _).trans (dvd_of_eq hx'.symm)
  have hunit := unit_period Recip.cubic_omega_supplement I J hd he hI hJ
    ((level_dvd_pow (m := 3) (by decide)).trans hlevel) u
  have hram := lambda_period Recip.cubic_lambda_supplement I J hd hI hJ hlevel
  have hrec : cubicSymbol I c = cubicSymbol J c := by
    rw [cubic_recip Recip.cubic_reciprocity _ _ hc hd hC hI hcd,
      cubic_recip Recip.cubic_reciprocity _ _ hc he hC hJ hce]
    exact cubic_congr_dvd _ hC (hcx.trans ((dvd_mul_left x level).trans hde))
  conv_lhs => rw [hx']
  conv_rhs => rw [hx']
  rw [cubic_mul I hd hI, cubic_mul I hd hI, cubic_mul J he hJ, cubic_mul J he hJ,
    cubic_pow I hd hI, cubic_pow J he hJ, hunit, hram, hrec]

theorem kubota_factor_conditional : kubotaFactorStatement := by
  intro moduli S hS L aF cF hL hRL hcF hcop ρ
  have hM : level * cF ∣ fixedModulus L ^ 2 :=
    (mul_dvd_mul_left level hcF).trans fixedModulus_dvd_sq
  have hRM : level ∣ fixedModulus L ^ 2 := (dvd_mul_right level cF).trans hM
  have hCF := supported_dvd hL hcF
  have hshift {w s ℓ} (hs : ActiveFamily S w s ℓ) :
      IsCoprime (numerator aF cF s ℓ) (denominator cF s) :=
    (reduced_shift_conditional moduli S hS w L aF cF hL hcF hcop s ℓ hs).2.1
  have hprod {w s ℓ} (hs : ActiveFamily S w s ℓ) :
      cubicSymbol (ZMaskSpec.elementIdeal _ (activeProduct_ne_zero s)) (numerator aF cF s ℓ) =
        ∏ P ∈ s, localWeight P 2 (Ideal.Quotient.mk P.val
          (cF * complementaryProduct s P * ℓ P)) := by
    rw [active_cubic_product hS hs]
    exact Finset.prod_congr rfl fun P hp => congrArg (localWeight P 2) (numerator_mod_prime hp _ _ _)
  have hram {w s ℓ} (hs : ActiveFamily S w s ℓ) :
      ramifiedInteger ∣ -denominator cF s ↔ ramifiedInteger ∣ cF := by
    rw [dvd_neg, denominator, lambda_prime.dvd_mul]
    exact or_iff_left (primary_not_lambda (active_primary hS hs))
  by_cases hlam : ramifiedInteger ∣ cF
  · let Fixed (a : Integer) (s : Finset NonzeroIdeal) (u : Integerˣ) : ℂ :=
      cubicSymbol (KubSpec.primaryIdeal a) cF *
        (cubicSymbol (ZMaskSpec.elementIdeal _ (activeProduct_ne_zero s)) u)⁻¹
    have oneRow {w s ℓ} (hs : ActiveFamily S w s ℓ) :
        ∃ (u : Integerˣ) (d : Integer), IsPrimary d ∧
          principal d = (KubSpec.primaryIdeal (numerator aF cF s ℓ)).val ∧
          numerator aF cF s ℓ = (u : Integer) * d ∧
          IsCoprime cF d ∧
          ‖Fixed (numerator aF cF s ℓ) s u‖ = 1 ∧
          W ![-denominator cF s, numerator aF cF s ℓ] =
            Fixed (numerator aF cF s ℓ) s u *
              cubicSymbol (ZMaskSpec.elementIdeal _ (activeProduct_ne_zero s))
                (numerator aF cF s ℓ) := by
      let a := numerator aF cF s ℓ
      let r := activeProduct s
      let I := ZMaskSpec.elementIdeal _ (activeProduct_ne_zero s)
      have hr := active_primary hS hs
      have hprimitive : KubSpec.Primitive ![-denominator cF s, a] := by
        simpa [KubSpec.Primitive] using (hshift hs).symm.neg_left
      obtain ⟨u, d, hd, hD, ha⟩ := unramified_factor (unramified_pair hprimitive ((hram hs).mpr hlam))
      change a = (u : Integer) * d at ha
      change principal d = (KubSpec.primaryIdeal a).val at hD
      have had : d ∣ a := (dvd_mul_left _ _).trans (dvd_of_eq ha.symm)
      have hdc : IsCoprime d (denominator cF s) :=
        (hshift hs).of_isCoprime_of_dvd_left had
      have hc := hdc.of_mul_right_left
      refine ⟨u, d, hd, hD, ha, hc.symm, ?_, ?_⟩
      · dsimp only [Fixed]
        rw [norm_mul, norm_inv, cubic_norm _ hd hD hc.symm,
          cubic_norm I hr rfl (coprime_unit_left u r), inv_one, mul_one]
      · rw [W_ramified hprimitive ((hram hs).mpr hlam)]
        change cubicSymbol (KubSpec.primaryIdeal a) (-(cF * r)) = Fixed a s u * cubicSymbol I a
        rw [cubic_neg _ hd hD, cubic_mul _ hd hD,
          cubic_recip Recip.cubic_reciprocity I _ hr hd rfl hD hdc.of_mul_right_right.symm]
        have ha' : cubicSymbol I a = cubicSymbol I u * cubicSymbol I d := by
          rw [ha, cubic_mul I hr rfl]
        rw [ha']
        dsimp only [Fixed]
        have hn : cubicSymbol I u ≠ 0 := fun h => by
          simpa [h] using cubic_pow_three I hr rfl (coprime_unit_left u r)
        change _ = _ * (cubicSymbol I u)⁻¹ * (_ * _)
        field_simp
    by_cases hex : ∃ (w : Integer) (s : Finset NonzeroIdeal) (ℓ : NonzeroIdeal → Integer),
        ActiveFamily S w s ℓ ∧ (∀ P ∈ s, fixedModulus L ^ 2 ∣ ℓ P) ∧
          Ideal.Quotient.mk (principal (fixedModulus L ^ 2)) (activeProduct s) = ρ
    · obtain ⟨w₀, s₀, ℓ₀, hs₀, hl₀, hr₀⟩ := hex
      obtain ⟨u₀, d₀, hd₀, hD₀, ha₀, hc₀, hnorm, _⟩ := oneRow hs₀
      refine ⟨Fixed (numerator aF cF s₀ ℓ₀) s₀ u₀, hnorm, ?_⟩
      intro w s ℓ hs hℓ hr
      obtain ⟨u, d, hd, hD, ha, hc, _, hrow⟩ := oneRow hs
      have hr' := quotient_congr.mp (hr.trans hr₀.symm)
      have hnum : level * cF ∣ numerator aF cF s ℓ - numerator aF cF s₀ ℓ₀ := by
        have sum (s' : Finset NonzeroIdeal) (ℓ' : NonzeroIdeal → Integer)
            (hh : ∀ P ∈ s', fixedModulus L ^ 2 ∣ ℓ' P) :
            level * cF ∣ ∑ P ∈ s', complementaryProduct s' P * ℓ' P :=
          Finset.dvd_sum fun P hp => dvd_mul_of_dvd_right (hM.trans (hh P hp)) _
        unfold numerator
        convert dvd_sub
          (dvd_add (dvd_mul_of_dvd_right (hM.trans hr') aF)
            (dvd_mul_of_dvd_right (sum s ℓ hℓ) cF))
          (dvd_mul_of_dvd_right (sum s₀ ℓ₀ hl₀) cF) using 1
        ring
      have hnum' : level * cF ∣ (u : Integer) * d - (u₀ : Integer) * d₀ := by
        rwa [← ha, ← ha₀]
      have hu := unit_eq_of_mod_three hd hd₀
        (three_dvd_level.trans ((dvd_mul_right level cF).trans hnum'))
      subst u₀
      have hdd := sub_eq_mul_sub u.isUnit hnum'
      have hfixed := fixed_cubic_congr hd hd₀ hD hD₀ hCF.1 hc hc₀ hdd
      have hunit := unit_period Recip.cubic_omega_supplement
        (ZMaskSpec.elementIdeal _ (activeProduct_ne_zero s))
        (ZMaskSpec.elementIdeal _ (activeProduct_ne_zero s₀))
        (active_primary hS hs) (active_primary hS hs₀) rfl rfl
        ((level_dvd_pow (m := 3) (by decide)).trans (hRM.trans hr')) u
      rw [hrow, hprod hs]
      dsimp only [Fixed]
      rw [hfixed, hunit]
    · exact ⟨1, norm_one, fun w s ℓ hs hℓ hr => (hex ⟨w, s, ℓ, hs, hℓ, hr⟩).elim⟩
  · obtain ⟨u, d, hd, hD, hc⟩ := unramified_factor hlam
    let a₀ := aF * Quotient.out ρ
    have hdF : d ∣ cF := (dvd_mul_left _ _).trans (dvd_of_eq hc.symm)
    by_cases hex : ∃ (w : Integer) (s : Finset NonzeroIdeal) (ℓ : NonzeroIdeal → Integer),
        ActiveFamily S w s ℓ ∧ (∀ P ∈ s, fixedModulus L ^ 2 ∣ ℓ P) ∧
          Ideal.Quotient.mk (principal (fixedModulus L ^ 2)) (activeProduct s) = ρ
    · have hrD {s : Finset NonzeroIdeal} {ℓ : NonzeroIdeal → Integer}
          (hℓ : ∀ P ∈ s, fixedModulus L ^ 2 ∣ ℓ P)
          (hr : Ideal.Quotient.mk (principal (fixedModulus L ^ 2)) (activeProduct s) = ρ) :
          d ∣ numerator aF cF s ℓ - a₀ := by
        have hdM : d ∣ fixedModulus L ^ 2 := hdF.trans ((dvd_mul_left cF level).trans hM)
        have hm := quotient_congr.mp (hr.trans (Ideal.Quotient.mk_out ρ).symm)
        unfold numerator a₀
        convert dvd_add (dvd_mul_of_dvd_right (hdM.trans hm) aF)
          (dvd_mul_of_dvd_left hdF (∑ P ∈ s, complementaryProduct s P * ℓ P)) using 1
        ring
      obtain ⟨w₀, s₀, ℓ₀, hs₀, hl₀, hr₀⟩ := hex
      have hco : IsCoprime a₀ d := (coprime_subst_right
        ((hshift hs₀).of_mul_right_left.of_isCoprime_of_dvd_right hdF).symm
        (by simpa only [neg_sub] using (dvd_neg.mpr (hrD hl₀ hr₀) : d ∣ -(numerator aF cF s₀ ℓ₀ - a₀)))).symm
      refine ⟨cubicSymbol (KubSpec.primaryIdeal cF) a₀, cubic_norm _ hd hD hco, ?_⟩
      intro w s ℓ hs hℓ hr
      have hprimitive : KubSpec.Primitive ![-denominator cF s, numerator aF cF s ℓ] := by
        simpa [KubSpec.Primitive] using (hshift hs).symm.neg_left
      rw [W_unramified hprimitive ((hram hs).not.mpr hlam)]
      change cubicSymbol (KubSpec.primaryIdeal (-denominator cF s)) (numerator aF cF s ℓ) = _
      have hden : -denominator cF s = (↑(-u) : Integer) * ramifiedInteger ^ 0 *
          (d * activeProduct s) := by unfold denominator; rw [hc]; simp; ring
      have hd0 : d ≠ 0 := fun hn => hCF.1 (by simp [hc, hn])
      have he :
          (KubSpec.primaryIdeal (-denominator cF s)).val =
            (KubSpec.primaryIdeal cF).val *
              (ZMaskSpec.elementIdeal _ (activeProduct_ne_zero s)).val := by
        rw [hden, primaryIdeal_eq (-u) 0 (primary_mul hd (active_primary hS hs))
          (mul_ne_zero hd0 (activeProduct_ne_zero s)), ← hD]
        exact (Ideal.span_singleton_mul_span_singleton _ _).symm
      rw [cubicSymbol, Symbols.symbol_mul_denominator 3 1 _ _ _ _ he,
        ← cubicSymbol, ← cubicSymbol, cubic_congr_dvd _ hD (hrD hℓ hr), hprod hs]
    · exact ⟨1, norm_one, fun w s ℓ hs hℓ hr => (hex ⟨w, s, ℓ, hs, hℓ, hr⟩).elim⟩


set_option maxHeartbeats 500000 in
open Finset in
/-- Evaluation of the joint active sum, with the fixed and inactive scalars
already outside it. -/
theorem active_product_sum (hFourier : ZMaskSpec.localFourierStatement)
    {ι : Type*} [Fintype ι] (P : ι → NonzeroIdeal)
    (hp : ∀ i, (P i).val.IsPrime) (h6 : ∀ i, (6 : Integer) ∉ (P i).val)
    (j : ι → Fin 6) (u R : ∀ i, (Integer ⧸ (P i).val)ˣ)
    (B : ℂ) (hB : ‖B‖ ≤ 1) :
    ∃ A : ℂ, ‖A‖ ≤ 1 ∧ ∀ h : Integer,
      B * (∑ᶠ v : ∀ i, (Integer ⧸ (P i).val)ˣ,
        ∏ i, localFourier (P i) (j i) (v i : Integer ⧸ (P i).val) *
          (localWeight (P i) 2 ((u i : Integer ⧸ (P i).val) * (v i : Integer ⧸ (P i).val)))⁻¹ *
          residuePhase (P i) (-((↑((R i)⁻¹) : Integer ⧸ (P i).val) * ↑((u i)⁻¹) ^ 2 *
            ↑((v i)⁻¹) * Ideal.Quotient.mk (P i).val h))) =
        A * ∏ i, localFactor (P i) (j i) (Ideal.Quotient.mk (P i).val h) := by
  choose A hA hsum using fun i =>
    (local_sums_conditional hFourier _ (hp i) (h6 i) (j i)).2.2 (u i) (R i)
  refine ⟨B * ∏ i, A i, ?_, ?_⟩
  · rw [norm_mul, norm_prod]
    exact (mul_le_mul_of_nonneg_right hB (prod_nonneg fun _ _ => norm_nonneg _)).trans
      (by simpa using prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hA i))
  · intro h
    have (i : ι) : Finite (Integer ⧸ (P i).val) := Symbols.finite_residue (P i)
    have (i : ι) : Finite (Integer ⧸ (P i).val)ˣ := Finite.of_injective _ Units.val_injective
    let (i : ι) := Fintype.ofFinite (Integer ⧸ (P i).val)ˣ
    let term (i : ι) (v : (Integer ⧸ (P i).val)ˣ) :=
      localFourier (P i) (j i) (v : Integer ⧸ (P i).val) *
        (localWeight (P i) 2 ((u i : Integer ⧸ (P i).val) * (v : Integer ⧸ (P i).val)))⁻¹ *
        residuePhase (P i) (-((↑((R i)⁻¹) : Integer ⧸ (P i).val) * ↑((u i)⁻¹) ^ 2 *
          ↑(v⁻¹) * Ideal.Quotient.mk (P i).val h))
    change B * (∑ᶠ v : ∀ i, (Integer ⧸ (P i).val)ˣ, ∏ i, term i (v i)) = _
    rw [finsum_eq_sum_of_fintype, ← Fintype.prod_sum]
    have hterm (i : ι) :
        ∑ v, term i v = A i * localFactor (P i) (j i) (Ideal.Quotient.mk (P i).val h) := by
      rw [← hsum i, activeSum, finsum_eq_sum_of_fintype]
    simp_rw [hterm, Finset.prod_mul_distrib, mul_assoc]

private theorem representative_difference (P : NonzeroIdeal) {x y : Integer}
    (hx : Ideal.Quotient.mk P.val x = Ideal.Quotient.mk P.val y) :
    ∃ b : Integer, embedding x / embedding (normalizedGenerator P) =
      embedding y / embedding (normalizedGenerator P) + embedding b := by
  obtain ⟨b, hb⟩ := gen_mem.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hx)
  refine ⟨b, ?_⟩
  rw [show x = y + normalizedGenerator P * b by linear_combination hb,
    map_add, map_mul, add_div, mul_comm (embedding (normalizedGenerator P)),
    mul_div_cancel_right₀ _ (embed_ne_zero (gen_ne_zero P))]

open ZMaskSpec (shift shiftIndices movingPrimes) in
/-- Reduce an actual shift from the mask expansion using lifts divisible by
the fixed modulus squared. The difference of the shifts is a lattice vector. -/
theorem reduce_mask_shift (hfinite : ZMaskSpec.movingPrimesFiniteStatement)
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hS : ValidExclusions moduli S) {w : Integer} (hw : w ≠ 0)
    (F : NonzeroIdeal) (hL : FixedSpec.Supported S (normalizedGenerator F))
    (hRL : level ∣ normalizedGenerator F) (ℓ : shiftIndices F S w) :
    ∃ (s : Finset NonzeroIdeal) (ℓ' : NonzeroIdeal → Integer) (aF cF d b : Integer),
      ActiveFamily S w s ℓ' ∧
      (∀ P ∈ s, fixedModulus (normalizedGenerator F) ^ 2 ∣ ℓ' P) ∧
      (∀ P : movingPrimes S w, P.val ∈ s ↔ ℓ.2 P ≠ 0) ∧
      (∀ P : movingPrimes S w, P.val ∈ s →
        Ideal.Quotient.mk P.val.val (ℓ' P.val) = ℓ.2 P) ∧
      normalizedGenerator F = cF * d ∧ Quotient.out ℓ.1 = aF * d ∧ IsCoprime aF cF ∧
      denominator cF s ≠ 0 ∧ IsCoprime (numerator aF cF s ℓ') (denominator cF s) ∧
      shift ℓ = embedding (numerator aF cF s ℓ') / embedding (denominator cF s) + embedding b := by
  let P := movingPrimes S w
  let : Finite P := hfinite S w hw
  let := Fintype.ofFinite P
  let e : P ↪ NonzeroIdeal := ⟨Subtype.val, Subtype.val_injective⟩
  let active : Finset P := Finset.univ.filter fun p => ℓ.2 p ≠ 0
  let s := active.map e
  let lift (p : NonzeroIdeal) : Integer :=
    if hp : p.val.IsPrime ∧ p.val ∉ S ∧ w ∈ p.val then Quotient.out (ℓ.2 ⟨p, hp⟩) else 0
  have hlift (p : P) : lift p.val = Quotient.out (ℓ.2 p) := dite_eq_left p.property
  have hactive (p : P) : p.val ∈ s ↔ ℓ.2 p ≠ 0 := by
    change e p ∈ active.map e ↔ _
    simp [active]
  have hs : ActiveFamily S w s lift := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    refine ⟨q.property.1, q.property.2.1, q.property.2.2, ?_⟩
    intro hz
    exact (hactive q).mp (Finset.mem_map.mpr ⟨q, hq, rfl⟩)
      ((Ideal.Quotient.mk_out (ℓ.2 q)).symm.trans
        (Ideal.Quotient.eq_zero_iff_mem.mpr (hlift q ▸ hz)))
  obtain ⟨ℓ', hℓ'⟩ := lift_active_conditional S w _ hL hRL s lift hs
  have hs' : ActiveFamily S w s ℓ' := by
    intro p hp
    obtain ⟨hprime, hnot, hwP, hx⟩ := hs p hp
    refine ⟨hprime, hnot, hwP, ?_⟩
    intro hz
    exact hx (Ideal.Quotient.eq_zero_iff_mem.mp
      ((hℓ' p hp).1.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hz)))
  obtain ⟨aF, cF, d, hcF, hd, hcop, hcd, hFd⟩ :=
    reduce_fraction_conditional _ (Quotient.out ℓ.1) hL.1
  obtain ⟨hden, hnum, hfrac⟩ := reduced_shift_conditional moduli S hS w _ aF cF
    hL ⟨d, hcd⟩ hcop s ℓ' hs'
  have hmk (p : P) (hp : p.val ∈ s) :
      Ideal.Quotient.mk p.val.val (ℓ' p.val) = ℓ.2 p := by
    rw [(hℓ' p.val hp).1, hlift, Ideal.Quotient.mk_out]
  let targetLift (p : P) : Integer := if p ∈ active then ℓ' p.val else 0
  have hres (p : P) : Ideal.Quotient.mk p.val.val (targetLift p) = ℓ.2 p := by
    by_cases hp : p ∈ active
    · dsimp only [targetLift]
      rw [ite_eq_left hp, hmk p (Finset.mem_map.mpr ⟨p, hp, rfl⟩)]
    · have he : ℓ.2 p = 0 := by simpa [active] using hp
      dsimp only [targetLift]
      rw [ite_eq_right hp, map_zero, he]
  choose β hβ using fun p : P => representative_difference p.val
    ((Ideal.Quotient.mk_out (ℓ.2 p)).trans (hres p).symm)
  refine ⟨s, ℓ', aF, cF, d, ∑ p, β p, hs', fun p hp => (hℓ' p hp).2, hactive, hmk,
    hcd, hFd, hcop, hden, hnum, ?_⟩
  have hfixed : embedding (Quotient.out ℓ.1) / embedding (normalizedGenerator F) =
      embedding aF / embedding cF := by
    rw [hFd, hcd, map_mul, map_mul, mul_div_mul_right _ _ (embed_ne_zero hd)]
  unfold shift
  rw [hfrac, finsum_eq_sum_of_fintype, hfixed, map_sum]
  simp_rw [hβ, Finset.sum_add_distrib]
  rw [add_assoc]
  congr 2
  rw [Finset.sum_map]
  change (∑ p : P, embedding (targetLift p) / embedding (normalizedGenerator p.val)) =
    ∑ p ∈ active, embedding (ℓ' p.val) / embedding (normalizedGenerator p.val)
  refine (Finset.sum_subset (Finset.subset_univ active) ?_).symm.trans ?_
  · intro p hp hpa
    simp [targetLift, hpa]
  · exact Finset.sum_congr rfl fun p hp => by simp [targetLift, hp]


private theorem W_norm {v : KubSpec.Row} (hv : KubSpec.Primitive v) : ‖W v‖ = 1 := by
  by_cases hlam : ramifiedInteger ∣ v 0
  · have h : ¬ ramifiedInteger ∣ v 1 := unramified_pair hv hlam
    obtain ⟨u, d, hd, hD, he⟩ := unramified_factor h
    rw [W_ramified hv hlam]
    exact cubic_norm _ hd hD (hv.of_isCoprime_of_dvd_right
      ((dvd_mul_left _ _).trans (dvd_of_eq he.symm)))
  · obtain ⟨u, d, hd, hD, he⟩ := unramified_factor hlam
    rw [W_unramified hv hlam]
    exact cubic_norm _ hd hD (hv.symm.of_isCoprime_of_dvd_right
      ((dvd_mul_left _ _).trans (dvd_of_eq he.symm)))

private theorem W_matrix_norm (g : Group) : ‖W ![-g.val 1 0, g.val 0 0]‖ = 1 := by
  apply W_norm
  refine ⟨g.val 0 1, g.val 1 1, ?_⟩
  have hd := g.property
  rw [Matrix.det_fin_two] at hd
  change g.val 0 1 * (-g.val 1 0) + g.val 1 1 * g.val 0 0 = 1
  linear_combination hd

private theorem star_unit (z : ℂ) (hz : ‖z‖ = 1) : star z = z⁻¹ := by
  rw [Complex.inv_def, ← Complex.sq_norm, hz]
  simp

private theorem star_kubota_ratio (g g₀ : Group) (s : Finset NonzeroIdeal)
    (x : ∀ P : NonzeroIdeal, Integer ⧸ P.val) (A : ℂ)
    (hW : W ![-g.val 1 0, g.val 0 0] = A * ∏ P ∈ s, localWeight P 2 (x P))
    (hn : ∀ P ∈ s, ‖localWeight P 2 (x P)‖ = 1) :
    star (W ![-g.val 1 0, g.val 0 0] / W ![-g₀.val 1 0, g₀.val 0 0]) =
      star (A / W ![-g₀.val 1 0, g₀.val 0 0]) *
        ∏ P ∈ s, (localWeight P 2 (x P))⁻¹ := by
  rw [hW, mul_comm A, mul_div_assoc, star_mul']
  rw [mul_comm _ (star (A / W ![-g₀.val 1 0, g₀.val 0 0]))]
  congr 1
  change starRingEnd ℂ (∏ P ∈ s, localWeight P 2 (x P)) = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun P hp => star_unit _ (hn P hp)

/-- Substitution of the cubic factor into the actual conjugated theta
multiplier. The fixed scalar has norm one. -/
theorem kubota_ratio_factor (g g₀ : Group) (s : Finset NonzeroIdeal)
    (x : ∀ P : NonzeroIdeal, Integer ⧸ P.val) (A : ℂ) (hA : ‖A‖ = 1)
    (hW : W ![-g.val 1 0, g.val 0 0] = A * ∏ P ∈ s, localWeight P 2 (x P))
    (hn : ∀ P ∈ s, ‖localWeight P 2 (x P)‖ = 1) :
    ∃ B : ℂ, ‖B‖ = 1 ∧
      star (W ![-g.val 1 0, g.val 0 0] / W ![-g₀.val 1 0, g₀.val 0 0]) =
        B * ∏ P ∈ s, (localWeight P 2 (x P))⁻¹ :=
  ⟨_, by simp [hA, W_matrix_norm g₀], star_kubota_ratio g g₀ s x A hW hn⟩

/-- The infinity expansion makes the change of lift by a lattice element
valid at every positive height. -/
theorem theta_lift_period (θ : Hyperbolic.Coordinates → ℂ) (c : ℂ) (d : Integer → ℂ)
    (hθ : ∀ p ∈ Hyperbolic.upper, θ p = c * (p 2 : ℂ) ^ (2 - ZSeriesSpec.criticalParameter) +
      ∑' h : ZTranslatesSpec.NonzeroIndex, d h.val * ThetaSpec.infinityMode h.val p)
    (z : ℂ) (b : Integer) (y : ℝ) (hy : 0 < y) :
    θ (CuspSpec.coordinatesAt (z + embedding b) y) = θ (CuspSpec.coordinatesAt z y) := by
  have hp (w : ℂ) : CuspSpec.coordinatesAt w y ∈ Hyperbolic.upper := hy
  rw [hθ _ (hp _), hθ _ (hp _)]
  congr 1
  apply tsum_congr
  intro h
  unfold ThetaSpec.infinityMode
  have horiz (w : ℂ) : Hyperbolic.horizontal (CuspSpec.coordinatesAt w y) = w :=
    Complex.ext rfl rfl
  simp only [horiz, ZFourierSpec.characterAt, mul_add, phase_add, ← map_mul embedding,
    phase_integral, mul_one]
  rfl


/-- Each of the three residues inverted at an active prime is a unit. -/
theorem active_residue_units {S : Set (Ideal Integer)} {w L cF : Integer}
    (hL : FixedSpec.Supported S L) (hRL : level ∣ L) (hcF : cF ∣ L)
    {s : Finset NonzeroIdeal} {ℓ : NonzeroIdeal → Integer}
    (hs : ActiveFamily S w s ℓ) :
    ∃ (u v R : ∀ P : NonzeroIdeal, (Integer ⧸ P.val)ˣ),
      ∀ P ∈ s,
        (u P : Integer ⧸ P.val) = Ideal.Quotient.mk P.val (cF * complementaryProduct s P) ∧
        (v P : Integer ⧸ P.val) = Ideal.Quotient.mk P.val (ℓ P) ∧
        (R P : Integer ⧸ P.val) = Ideal.Quotient.mk P.val level := by
  have unitFor (P : NonzeroIdeal) (hP : P ∈ s) (x : Integer) (hx : x ∉ P.val) :
      ∃ a : (Integer ⧸ P.val)ˣ, (a : Integer ⧸ P.val) = Ideal.Quotient.mk P.val x := by
    let : P.val.IsMaximal := (Residue.prime_residue P (hs P hP).1).1
    exact ⟨Units.mk0 _ (fun h => hx (Ideal.Quotient.eq_zero_iff_mem.mp h)), rfl⟩
  have hu (P : NonzeroIdeal) (hP : P ∈ s) :
      cF * complementaryProduct s P ∉ P.val :=
    fun he => ((hs P hP).1.mem_or_mem he).elim
      (active_excludes hs hP (supported_dvd hL hcF)) (complementary_clean hs hP)
  let U (P : NonzeroIdeal) (hp : P ∈ s) := unitFor P hp _ (hu P hp)
  let V (P : NonzeroIdeal) (hp : P ∈ s) := unitFor P hp _ (hs P hp).2.2.2
  let T (P : NonzeroIdeal) (hp : P ∈ s) :=
    unitFor P hp _ (active_excludes hs hp (supported_dvd hL hRL))
  refine ⟨fun P => if hp : P ∈ s then choose (U P hp) else 1,
    fun P => if hp : P ∈ s then choose (V P hp) else 1,
    fun P => if hp : P ∈ s then choose (T P hp) else 1, ?_⟩
  intro P hP
  simp only [dite_eq_left hP]
  exact ⟨choose_spec (U P hP), choose_spec (V P hP), choose_spec (T P hP)⟩

/-- The cubic factor at a nonzero active frequency has modulus one. -/
theorem active_cubic_norm {moduli S w s ℓ} (hS : ValidExclusions moduli S)
    (hs : ActiveFamily S w s ℓ) {P : NonzeroIdeal} (hp : P ∈ s)
    (u v : (Integer ⧸ P.val)ˣ) :
    ‖localWeight P 2 ((u : Integer ⧸ P.val) * (v : Integer ⧸ P.val))‖ = 1 := by
  obtain ⟨χ, hχ, ho⟩ := Symbols.residue_symbol_order 6 P (Or.inr (Or.inr rfl))
    (hs P hp).1 (by simpa using prime_outside_six hS (hs P hp).1 (hs P hp).2.1)
  let : P.val.IsMaximal := (Residue.prime_residue P (hs P hp).1).1
  let z := u * v
  have hz : (z : Integer ⧸ P.val) ≠ 0 := Units.ne_zero z
  change ‖localWeight P 2 (z : Integer ⧸ P.val)‖ = 1
  have hχz : (χ (z : Integer ⧸ P.val)) ^ 6 = 1 := by
    have he := congrArg (fun A : MulChar (Integer ⧸ P.val) ℂ => A (z : Integer ⧸ P.val))
      (pow_orderOf_eq_one χ)
    simpa only [ho, MulChar.pow_apply_coe, MulChar.one_apply_coe] using he
  have hn : ‖χ (z : Integer ⧸ P.val)‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : (6 : ℕ) ≠ 0)).mp
    rw [← norm_pow, hχz, norm_one]
  simp [localWeight, hz, ← hχ, norm_pow, hn]

set_option maxHeartbeats 600000 in
theorem active_coefficients : activeCoefficientsStatement := by
  intro moduli S hS w L aF cF hL hRL hcF hcop s j g₀ t lifts g
    hactive hdiv hres hg B hB
  let ρ := Ideal.Quotient.mk (principal (fixedModulus L ^ 2)) (activeProduct s)
  obtain ⟨D, hD, hW⟩ := kubota_factor_conditional moduli S hS L aF cF hL hRL hcF hcop ρ
  let D' := star (D / W ![-g₀.val 1 0, g₀.val 0 0])
  have hD' : ‖D'‖ = 1 := by simp [D', hD, W_matrix_norm g₀]
  obtain ⟨u, _, R, huR⟩ := active_residue_units hL hRL hcF (hactive 1)
  let extend (v : ActiveFrequencies s) (P : NonzeroIdeal) : (Integer ⧸ P.val)ˣ :=
    if hp : P ∈ s then v ⟨P, hp⟩ else 1
  have hext (v : ActiveFrequencies s) (P : s) : extend v P.val = v P := by
    simp [extend, P.property]
  have hlocal (v : ActiveFrequencies s) (P : NonzeroIdeal) (hp : P ∈ s) :
      (u P : Integer ⧸ P.val) = Ideal.Quotient.mk P.val (cF * complementaryProduct s P) ∧
      (extend v P : Integer ⧸ P.val) = Ideal.Quotient.mk P.val (lifts v P) ∧
      (R P : Integer ⧸ P.val) = Ideal.Quotient.mk P.val level :=
    ⟨(huR P hp).1, by rw [hext v ⟨P, hp⟩, hres v ⟨P, hp⟩], (huR P hp).2.2⟩
  have hratio (v : ActiveFrequencies s) :
      star (W ![-(g v).val 1 0, (g v).val 0 0] / W ![-g₀.val 1 0, g₀.val 0 0]) =
        D' * ∏ P : s, (localWeight P.val 2
          ((u P.val : Integer ⧸ P.val.val) * (v P : Integer ⧸ P.val.val)))⁻¹ := by
    let x (P : NonzeroIdeal) := Ideal.Quotient.mk P.val
      (cF * complementaryProduct s P * lifts v P)
    have hx (P : s) : x P.val =
        (u P.val : Integer ⧸ P.val.val) * (v P : Integer ⧸ P.val.val) := by
      dsimp only [x]
      rw [map_mul, ← (hlocal v P.val P.property).1, hres v P]
    have hwv : W ![-(g v).val 1 0, (g v).val 0 0] =
        D * ∏ P ∈ s, localWeight P 2 (x P) := by
      rw [(hg v).1, (hg v).2.1]
      exact hW w s (lifts v) (hactive v) (hdiv v) rfl
    rw [star_kubota_ratio (g v) g₀ s x D hwv (fun P hp => by
      rw [hx ⟨P, hp⟩]
      exact active_cubic_norm hS (hactive v) hp (u P) (v ⟨P, hp⟩))]
    unfold D'
    rw [← Finset.prod_coe_sort]
    simp_rw [hx]
  let e (h : Integer) (v : ActiveFrequencies s) (P : s) :=
    residuePhase P.val (-((↑((R P.val)⁻¹) : Integer ⧸ P.val.val) *
      ↑((u P.val)⁻¹) ^ 2 * ↑((v P)⁻¹) * Ideal.Quotient.mk P.val.val h))
  have hphase (h : Integer) (v : ActiveFrequencies s) :
      phase (embedding (-(h * (g v).val 1 1)) / embedding (level * denominator cF s)) =
        fixedAdditiveFactor cF (Quotient.out t) h * ∏ P : s, e h v P := by
    have hdet := (g v).property
    rw [Matrix.det_fin_two, (hg v).1, (hg v).2.1] at hdet
    have hδ : denominator cF s ∣ numerator aF cF s (lifts v) * (g v).val 1 1 - 1 :=
      ⟨(g v).val 0 1, by linear_combination hdet⟩
    rw [additive_crt_conditional moduli S hS w L aF cF hL hRL hcF hcop s (lifts v)
      (hactive v) _ _ hδ (quotient_congr.mp (hg v).2.2.2) u (extend v) R (hlocal v) h]
    rw [← Finset.prod_coe_sort]
    simp_rw [e, hext]
  let f (v : ActiveFrequencies s) (P : s) :=
    localFourier P.val (j P) (v P : Integer ⧸ P.val.val)
  let m (v : ActiveFrequencies s) (P : s) :=
    (localWeight P.val 2 ((u P.val : Integer ⧸ P.val.val) * (v P : Integer ⧸ P.val.val)))⁻¹
  let term (h : Integer) (v : ActiveFrequencies s) := ∏ P : s, f v P * m v P * e h v P
  obtain ⟨A, hA, hsum⟩ := active_product_sum ZMask.local_fourier (fun P : s => P.val)
    (fun P => (hactive 1 P.val P.property).1)
    (fun P => prime_outside_six hS (hactive 1 P.val P.property).1
      (hactive 1 P.val P.property).2.1)
    j (fun P => u P.val) (fun P => R P.val) (B * D') (by simpa [norm_mul, hD'] using hB)
  refine ⟨A, hA, fun d₀ h => ?_⟩
  let F := d₀ h * fixedAdditiveFactor cF (Quotient.out t) h
  have hsum' : (B * D') * (∑ᶠ v : ActiveFrequencies s, term h v) =
      A * ∏ P : s, localFactor P.val (j P) (Ideal.Quotient.mk P.val.val h) := hsum h
  have hterm (v : ActiveFrequencies s) :
      (∏ P : s, f v P) *
        (star (W ![-(g v).val 1 0, (g v).val 0 0] / W ![-g₀.val 1 0, g₀.val 0 0]) * d₀ h) *
        phase (embedding (-(h * (g v).val 1 1)) / embedding (level * denominator cF s)) =
      term h v * (D' * F) := by
    rw [hratio, hphase]
    simp only [term, Finset.prod_mul_distrib, F, m]
    ring
  change B * (∑ᶠ v : ActiveFrequencies s, _) = A * F * _
  calc
    _ = B * (∑ᶠ v : ActiveFrequencies s, term h v * (D' * F)) := by
      apply congrArg (fun z : ℂ => B * z)
      exact congrArg (fun k : ActiveFrequencies s → ℂ => ∑ᶠ v, k v) (funext hterm)
    _ = ((B * D') * (∑ᶠ v : ActiveFrequencies s, term h v)) * F := by rw [← finsum_mul (term h) (D' * F)]; ring
    _ = _ := by rw [hsum']; ring

end
end LocalUniformity.Eisenstein.ZLocalReflection

theorem _root_.«LocalUniformity».«Eisenstein».«ZLocalReflection».«additive_crt» : _root_.«LocalUniformity».«Eisenstein».«ZLocalReflectionSpec».«additiveCRTStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZLocalReflection».«additive_crt_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZLocalReflection».«finite_references» : _root_.«LocalUniformity».«Eisenstein».«ZLocalReflectionSpec».«finiteReferencesStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZLocalReflection».«finite_references_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZLocalReflection».«kubota_factor» : _root_.«LocalUniformity».«Eisenstein».«ZLocalReflectionSpec».«kubotaFactorStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZLocalReflection».«kubota_factor_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZLocalReflection».«lift_active» : _root_.«LocalUniformity».«Eisenstein».«ZLocalReflectionSpec».«liftStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZLocalReflection».«lift_active_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«ZLocalReflection».«local_factor» : _root_.«LocalUniformity».«Eisenstein».«ZLocalReflectionSpec».«localFactorType» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZLocalReflection».«local_factor_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZLocalReflection».«local_sums» : _root_.«LocalUniformity».«Eisenstein».«ZLocalReflectionSpec».«localSumsStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZLocalReflection».«local_sums_conditional» (@_root_.«LocalUniformity».«Eisenstein».«ZMask».«local_fourier»)
theorem _root_.«LocalUniformity».«Eisenstein».«ZLocalReflection».«matrix_choice» : _root_.«LocalUniformity».«Eisenstein».«ZLocalReflectionSpec».«matrixChoiceStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZLocalReflection».«matrix_choice_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZLocalReflection».«reduce_fraction» : _root_.«LocalUniformity».«Eisenstein».«ZLocalReflectionSpec».«reduceFractionStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZLocalReflection».«reduce_fraction_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZLocalReflection».«reduced_shift» : _root_.«LocalUniformity».«Eisenstein».«ZLocalReflectionSpec».«reducedShiftStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZLocalReflection».«reduced_shift_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZLocalReflection».«transport» : _root_.«LocalUniformity».«Eisenstein».«ZLocalReflectionSpec».«transportStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZLocalReflection».«transport_conditional»
