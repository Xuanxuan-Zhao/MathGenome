import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZFirstPoissonGrouped
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZFirstPoissonDivisors
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFixed
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFirstPoissonDivisors
namespace LocalUniformity.Eisenstein.FirstPoissonGrouped

open FirstPoissonGroupedSpec FirstPoissonDivisorsSpec Set Classical
open scoped BigOperators

open private idealMul idealNorm_mul elementsInDisk elementsInDisk_finite
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
open private principal_mem valuation_eq_count from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private val_pos_iff from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
open private sextic_power_mul sextic_pow_six good_prime_six good_of_le quotient_unit
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff

noncomputable section

private theorem idealNorm_ge_one (I : NonzeroIdeal) : (1 : ℝ) ≤ idealNorm I := by
  exact_mod_cast ZCount.ideal_norm_pos I

private theorem sextic_inv (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (I : NonzeroIdeal) (hI : CoeffSpec.Good moduli S I) (z : Integer) :
    residueSymbolPower 6 I (-1) z = star (sexticSymbol I z) := by
  by_cases h : IsUnit (Ideal.Quotient.mk I.val z)
  · rw [Symbols.symbol_power_of_unit 6 I (-1) z h, zpow_neg_one]
    have hn := Complex.norm_eq_one_of_pow_eq_one (sextic_pow_six hI z h)
      (by decide : (6 : ℕ) ≠ 0)
    exact Complex.inv_eq_conj hn
  · have hd (P : NonzeroIdeal) (hP : P.val.IsPrime) (hle : I.val ≤ P.val) :
        (6 : Integer) ∉ P.val := good_prime_six (good_of_le hI hle) hP
    have hneg := (Symbols.symbol_nonunit 6 I (-1) z (Or.inr (Or.inr rfl)) hd).2 h
    have hpos := (Symbols.symbol_nonunit 6 I 1 z (Or.inr (Or.inr rfl)) hd).2 h
    rw [hneg, sexticSymbol, hpos, star_zero]

private theorem outerIndices_finite (S : Set (Ideal Integer)) (F : ℝ) :
    (RowsSpec.outerIndices S F).Finite :=
  (ZCount.ideals_up_to_finite (2 * F)).subset fun _ hf => hf.2.2.le

private theorem norm_sextic_le {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {I : NonzeroIdeal} (hI : CoeffSpec.Good moduli S I) (z : Integer) :
    ‖sexticSymbol I z‖ ≤ 1 := by
  by_cases h : IsUnit (Ideal.Quotient.mk I.val z)
  · exact (Complex.norm_eq_one_of_pow_eq_one (sextic_pow_six hI z h) (by decide)).le
  · have hd (P : NonzeroIdeal) (hP : P.val.IsPrime) (hle : I.val ≤ P.val) :
        (6 : Integer) ∉ P.val := good_prime_six (good_of_le hI hle) hP
    rw [sexticSymbol, (Symbols.symbol_nonunit 6 I 1 z (Or.inr (Or.inr rfl)) hd).2 h, norm_zero]
    exact zero_le_one

private theorem sextic_dual_twist {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {I : NonzeroIdeal} (hI : CoeffSpec.Good moduli S I) (h f : Integer) :
    sexticSymbol I f ^ 4 * residueSymbolPower 6 I (-1) h =
      star (sexticSymbol I (h * f ^ 2)) := by
  have he :
      sexticSymbol I (h * f ^ 2) = sexticSymbol I h * sexticSymbol I f ^ 2 := by
    simp only [sexticSymbol, pow_two, sextic_power_mul I hI]
  rw [he, sextic_inv moduli S I hI, star_mul, star_pow]
  congr 1
  let z := sexticSymbol I f
  by_cases hu : IsUnit (Ideal.Quotient.mk I.val f)
  · have hz6 := sextic_pow_six hI f hu
    have hn := Complex.norm_eq_one_of_pow_eq_one hz6 (by decide)
    change z ^ 4 = star z ^ 2
    rw [show star z = z⁻¹ from (Complex.inv_eq_conj hn).symm, inv_pow]
    apply eq_inv_of_mul_eq_one_left
    rwa [← pow_add]
  · have hd (P : NonzeroIdeal) (hP : P.val.IsPrime) (hle : I.val ≤ P.val) :
        (6 : Integer) ∉ P.val := good_prime_six (good_of_le hI hle) hP
    have he := (Symbols.symbol_nonunit 6 I 1 f (Or.inr (Or.inr rfl)) hd).2 hu
    simp [sexticSymbol, he]

private theorem norm_idealMobius_le (I : NonzeroIdeal) : ‖(idealMobius I : ℂ)‖ ≤ 1 := by
  unfold idealMobius
  split <;> simp

private theorem divisor_norm_le {I J : NonzeroIdeal} (h : I.val ≤ J.val) :
    (idealNorm J : ℝ) ≤ idealNorm I := by
  obtain ⟨a, ha⟩ := Ideal.dvd_iff_le.mpr h
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact I.property (ha.trans (mul_zero _))
  let K : NonzeroIdeal := ⟨a, ha₀⟩
  have he : I = idealMul (J, K) := Subtype.ext ha
  rw [he, idealNorm_mul, Nat.cast_mul]
  exact le_mul_of_one_le_right (by positivity) (idealNorm_ge_one K)

private theorem outerPairs_finite (S : Set (Ideal Integer)) (v L : ℝ) :
    (outerPairs S v L).Finite := by
  apply ((ZCount.ideals_up_to_finite (2 * v * L)).prod
    (ZCount.ideals_up_to_finite (2 * v * L))).subset
  intro Ct hCt
  have he : (idealNorm Ct.1 : ℝ) * idealNorm Ct.2 ≤ 2 * v * L := hCt.2.2.2
  exact ⟨(le_mul_of_one_le_right (by positivity) (idealNorm_ge_one Ct.2)).trans he,
    (le_mul_of_one_le_left (by positivity) (idealNorm_ge_one Ct.1)).trans he⟩

private theorem inclusionDivisors_finite (C : NonzeroIdeal) :
    (inclusionDivisors C).Finite :=
  (ZCount.ideals_up_to_finite (idealNorm C : ℝ)).subset (fun _ h => divisor_norm_le h)

private theorem poissonFactor_nonneg {H L F : ℝ} (hH : 0 ≤ H) (hF : 0 ≤ F)
    (C d : NonzeroIdeal) : 0 ≤ poissonFactor H L F C d := by
  unfold poissonFactor
  positivity

private theorem represents_unique {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {I : NonzeroIdeal} {v u : FixedSpec.PrimaryResidues M hm}
    (hv : FixedSpec.Represents I v) (hu : FixedSpec.Represents I u) : v = u := by
  apply Subtype.ext
  apply Units.ext
  exact hv.symm.trans hu

private theorem fixedValue_eq {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (ξ : FixedSpec.Character M hm) {I : NonzeroIdeal} {v : FixedSpec.PrimaryResidues M hm}
    (hv : FixedSpec.Represents I v) :
    RowsSpec.fixedValue ξ I = ξ (Additive.ofMul v) := by
  unfold RowsSpec.fixedValue
  rw [represents_unique (Classical.epsilon_spec ⟨v, hv⟩) hv]

private theorem represents_mul {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {I J K : NonzeroIdeal} (hK : K.val = I.val * J.val)
    {v u : FixedSpec.PrimaryResidues M hm}
    (hv : FixedSpec.Represents I v) (hu : FixedSpec.Represents J u) :
    FixedSpec.Represents K (v * u) := by
  unfold FixedSpec.Represents at *
  rw [Eis.normalized_generator_mul I J K hK, map_mul, hv, hu]
  rfl

private theorem quotient_unit_iff (I : NonzeroIdeal) (a : Integer) :
    IsUnit (Ideal.Quotient.mk I.val a) ↔ I.val ⊔ principal a = ⊤ := by
  refine ⟨?_, quotient_unit I a⟩
  intro hu
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [← map_mul, ← map_one (Ideal.Quotient.mk I.val)] at hv
  have h1 : 1 - a * b ∈ I.val :=
    Ideal.Quotient.eq.mp hv.symm
  have h2 : a * b ∈ principal a := (principal_mem _ _).mpr ⟨b, rfl⟩
  apply (Ideal.eq_top_iff_one _).mpr
  exact Submodule.mem_sup.mpr ⟨_, h1, _, h2, sub_add_cancel _ _⟩

private theorem fixedValue_mul {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hvalid : ValidExclusions moduli S) (hM : FixedSpec.AdmissibleModulus moduli S M)
    (ξ : FixedSpec.Character M hm) {I J K : NonzeroIdeal}
    (hI : IsGood S I.val) (hJ : IsGood S J.val) (hK : K.val = I.val * J.val) :
    RowsSpec.fixedValue ξ K = RowsSpec.fixedValue ξ I * RowsSpec.fixedValue ξ J := by
  have hex := (ZFixed.representatives moduli S M hm hvalid hM).2.1
  obtain ⟨v, hv⟩ := hex I hI
  obtain ⟨u, hu⟩ := hex J hJ
  rw [fixedValue_eq ξ (represents_mul hK hv hu), fixedValue_eq ξ hv, fixedValue_eq ξ hu]
  exact ξ.map_add_eq_mul (Additive.ofMul v) (Additive.ofMul u)

private theorem phaseAt_eq {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hvalid : ValidExclusions moduli S) (hM : FixedSpec.AdmissibleModulus moduli S M)
    {G : FixedSpec.PrimaryResidues M hm → ℂ}
    (hG : ∀ I v, IsGood S I.val → FixedSpec.Represents I v → G v = CoeffSpec.GValue I)
    (v : FixedSpec.PrimaryResidues M hm) : PairSpec.phaseAt S v = G v := by
  have hex := (ZFixed.representatives moduli S M hm hvalid hM).2.2 v
  unfold PairSpec.phaseAt
  have he := Classical.epsilon_spec hex
  exact (hG _ _ he.1 he.2).symm

private theorem phaseExpansion {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hvalid : ValidExclusions moduli S) (hM : FixedSpec.AdmissibleModulus moduli S M)
    (ξ : FixedSpec.Character M hm) :
    ∃ c : FixedSpec.Character M hm → ℂ, (∀ χ, ‖c χ‖ ≤ 1) ∧
      ∀ b c₀ : NonzeroIdeal, IsGood S b.val → IsGood S c₀.val →
        ∀ (v u : FixedSpec.PrimaryResidues M hm),
          FixedSpec.Represents b v → FixedSpec.Represents c₀ u →
          RowsSpec.fixedValue ξ b * star (RowsSpec.fixedValue ξ c₀) * PairSpec.phaseAt S (v / u) =
            ∑ᶠ χ, c χ * (RowsSpec.fixedValue χ b * star (RowsSpec.fixedValue χ c₀)) := by
  have := (ZFixed.representatives moduli S M hm hvalid hM).1
  obtain ⟨G, R, hG, _, _, hnorm, _⟩ := ZFixed.phases moduli S M hm hvalid hM
  let F (q : FixedSpec.PrimaryResidues M hm) := ξ (Additive.ofMul q) * G q
  obtain ⟨d, hd, he⟩ := ZFixed.expansion moduli S M hm hvalid hM F 1 (by
    intro v
    simp [F, AddChar.norm_apply, hnorm])
  refine ⟨d, hd, fun b c _ _ v u hv hu => ?_⟩
  have hquot (χ : FixedSpec.Character M hm) :
      χ (Additive.ofMul (v / u)) =
        RowsSpec.fixedValue χ b * star (RowsSpec.fixedValue χ c) := by
    rw [fixedValue_eq χ hv, fixedValue_eq χ hu]
    change χ (Additive.ofMul v - Additive.ofMul u) = _
    rw [χ.map_sub_eq_div (Additive.ofMul v) (Additive.ofMul u), div_eq_mul_inv]
    exact congrArg (χ (Additive.ofMul v) * ·) (Complex.inv_eq_conj (AddChar.norm_apply _ _))
  simpa only [F, phaseAt_eq hvalid hM hG, hquot] using he (v / u)

private theorem valuation_mul (I J : NonzeroIdeal) (P : Ideal Integer) :
    idealValuation P (idealMul (I,J)) = idealValuation P I + idealValuation P J := by
  change Eis.idealValuation P (idealMul (I,J)) = Eis.idealValuation P I + Eis.idealValuation P J
  rw [valuation_eq_count, show (idealMul (I,J)).val = I.val * J.val from rfl,
    UniqueFactorizationMonoid.normalizedFactors_mul I.property J.property, Multiset.count_add,
    valuation_eq_count P I, valuation_eq_count P J]

private theorem goodSquarefree_factors {S : Set (Ideal Integer)} {I J : NonzeroIdeal}
    (h : RowsSpec.GoodSquarefree S (idealMul (I,J))) :
    RowsSpec.GoodSquarefree S I ∧ RowsSpec.GoodSquarefree S J ∧ CoeffSpec.Coprime I J := by
  have hI : (idealMul (I,J)).val ≤ I.val := Ideal.mul_le_left
  have hJ : (idealMul (I,J)).val ≤ J.val := Ideal.mul_le_right
  have hv (P : Ideal Integer) := h.2 P
  simp only [valuation_mul] at hv
  refine ⟨⟨fun P hP hh => h.1 P hP (hI.trans hh), fun P => by have := hv P; omega⟩,
    ⟨fun P hP hh => h.1 P hP (hJ.trans hh), fun P => by have := hv P; omega⟩, ?_⟩
  by_contra hne
  obtain ⟨P, hp, hP⟩ := Ideal.exists_le_maximal _ hne
  have hP0 : P ≠ ⊥ := fun he => I.property (le_bot_iff.mp (le_sup_left.trans (he ▸ hP)))
  let p : NonzeroIdeal := ⟨P, hP0⟩
  have hi := (val_pos_iff p I hp.isPrime).2 (le_sup_left.trans hP)
  have hj := (val_pos_iff p J hp.isPrime).2 (le_sup_right.trans hP)
  have := hv P
  change 0 < idealValuation P I at hi
  change 0 < idealValuation P J at hj
  omega

private theorem idealMobius_mul (I J : NonzeroIdeal)
    (hs : CoeffSpec.Squarefree (idealMul (I,J))) :
    idealMobius (idealMul (I,J)) = idealMobius I * idealMobius J := by
  obtain ⟨hI, hJ, _⟩ := goodSquarefree_factors (S := ∅) ⟨by simp [IsGood], hs⟩
  have hIJ' : ∀ P, idealValuation P (idealMul (I,J)) ≤ 1 := hs
  have hI' : ∀ P, idealValuation P I ≤ 1 := hI.2
  have hJ' : ∀ P, idealValuation P J ≤ 1 := hJ.2
  unfold idealMobius
  rw [ite_eq_left hIJ', ite_eq_left hI', ite_eq_left hJ']
  simp only [valuation_mul]
  rw [finsum_add_distrib (Eis.prime_ideal_factorization I).1
    (Eis.prime_ideal_factorization J).1, pow_add]

private def unsiftedColumn {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (ξ : FixedSpec.Character M hm) (C d : NonzeroIdeal) (y : Integer) (x : NonzeroIdeal) : ℂ :=
  (idealMobius x : ℂ) * RowsSpec.fixedValue ξ x * star (sexticSymbol x y) *
    sexticSymbol x (normalizedGenerator C) ^ 4 * sexticSymbol x (normalizedGenerator d)

private theorem unsiftedColumn_norm {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hvalid : ValidExclusions moduli S) (hM : FixedSpec.AdmissibleModulus moduli S M)
    (ξ : FixedSpec.Character M hm) (C d x : NonzeroIdeal) (y : Integer)
    (hx : IsGood S x.val) : ‖unsiftedColumn ξ C d y x‖ ≤ 1 := by
  have := (ZFixed.representatives moduli S M hm hvalid hM).1
  unfold unsiftedColumn
  simp only [norm_mul, norm_pow, norm_star, RowsSpec.fixedValue, AddChar.norm_apply, mul_one]
  calc
    _ ≤ (1 : ℝ) * 1 * 1 ^ 4 * 1 := by
      have hχ := norm_sextic_le (I := x) (⟨hvalid, hx⟩ : CoeffSpec.Good moduli S x)
      have hμ := norm_idealMobius_le x
      gcongr <;> apply hχ
    _ ≤ 1 := by norm_num

private theorem unsiftedColumn_factor {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hvalid : ValidExclusions moduli S) (hM : FixedSpec.AdmissibleModulus moduli S M)
    (ξ : FixedSpec.Character M hm) (C d t x : NonzeroIdeal) (y : Integer)
    (hb : RowsSpec.GoodSquarefree S (idealMul (t,x))) :
    unsiftedColumn ξ C d y (idealMul (t,x)) =
      unsiftedColumn ξ C d y t * columnFactorValue ξ C t d y x := by
  obtain ⟨ht, hx, htx⟩ := goodSquarefree_factors hb
  have hxt : CoeffSpec.Coprime x t := (sup_comm _ _).trans htx
  have hχ (z : Integer) :
      sexticSymbol (idealMul (t,x)) z = sexticSymbol t z * sexticSymbol x z :=
    Symbols.symbol_mul_denominator 6 1 t x _ z rfl
  unfold unsiftedColumn columnFactorValue
  rw [ite_eq_left hxt, idealMobius_mul _ _ hb.2, Int.cast_mul, fixedValue_mul hvalid hM ξ ht.1 hx.1 rfl]
  simp only [hχ, star_mul, mul_pow]
  ring

private theorem unsiftedColumn_twist {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (ξ : FixedSpec.Character M hm) (C d b f : NonzeroIdeal) (h : Integer)
    (hb : CoeffSpec.Good moduli S b) :
    (idealMobius b : ℂ) * RowsSpec.fixedValue ξ b *
      sexticSymbol b (normalizedGenerator C) ^ 4 *
      sexticSymbol b (normalizedGenerator f) ^ 4 *
      sexticSymbol b (normalizedGenerator d) * residueSymbolPower 6 b (-1) h =
      unsiftedColumn ξ C d (dualImage (f,h)) b := by
  have he := sextic_dual_twist hb h (normalizedGenerator f)
  unfold unsiftedColumn dualImage
  rw [← he]
  ring

private theorem normalizedPoissonKernel {H L : ℝ} (hL : 0 < L)
    (g : SchwartzMap ℂ ℂ) (C d b c : NonzeroIdeal) (h : Integer) :
    let z₁ := (idealNorm C : ℝ) * idealNorm b / L
    let z₂ := (idealNorm C : ℝ) * idealNorm c / L
    let B := (idealNorm b : ℝ) * idealNorm c
    ((H / Real.sqrt B / idealNorm d : ℝ) : ℂ) *
        RadialSpec.profile (fourier g) (H * PairSpec.integralNorm h / (B * idealNorm d)) =
      ((H * idealNorm C / (L * idealNorm d) : ℝ) : ℂ) *
        poissonKernel g (rowParameter H L C d h) (SeparationSpec.join z₁ z₂) := by
  dsimp only
  have hC : 0 < (idealNorm C : ℝ) := zero_lt_one.trans_le (idealNorm_ge_one C)
  have hd : 0 < (idealNorm d : ℝ) := zero_lt_one.trans_le (idealNorm_ge_one d)
  have hb : 0 < (idealNorm b : ℝ) := zero_lt_one.trans_le (idealNorm_ge_one b)
  have hc : 0 < (idealNorm c : ℝ) := zero_lt_one.trans_le (idealNorm_ge_one c)
  let B := (idealNorm b : ℝ) * idealNorm c
  let z₁ := (idealNorm C : ℝ) * idealNorm b / L
  let z₂ := (idealNorm C : ℝ) * idealNorm c / L
  have hB : 0 < B := mul_pos hb hc
  have hprod : z₁ * z₂ = ((idealNorm C : ℝ) / L) ^ 2 * B := by
    dsimp [z₁,z₂,B]
    ring
  have hrad : rowParameter H L C d h / (z₁ * z₂) =
      H * PairSpec.integralNorm h / (B * idealNorm d) := by
    rw [hprod]
    unfold rowParameter
    field_simp [hC.ne', hd.ne', hB.ne', hL.ne']
  have hsqrt : Real.sqrt (z₁ * z₂) = (idealNorm C : ℝ) / L * Real.sqrt B := by
    rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hC.le hL.le)]
  change ((H / Real.sqrt B / idealNorm d : ℝ) : ℂ) * _ =
    ((H * idealNorm C / (L * idealNorm d) : ℝ) : ℂ) *
      ((Real.sqrt (z₁ * z₂))⁻¹ : ℝ) •
        RadialSpec.profile (fourier g) (rowParameter H L C d h / (z₁ * z₂))
  rw [hrad, hsqrt]
  simp only [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 1
  exact_mod_cast (show H / Real.sqrt B / idealNorm d =
    H * idealNorm C / (L * idealNorm d) * (idealNorm C / L * Real.sqrt B)⁻¹ by
      field_simp [hC.ne', hd.ne', hL.ne', (Real.sqrt_pos.2 hB).ne'])

private theorem columnPoint_split (C t x : NonzeroIdeal) (L : ℝ) :
    (idealNorm C : ℝ) * idealNorm (idealMul (t,x)) / L =
      columnPoint L (C,t) x := by
  simp only [columnPoint, columnScale, idealNorm_mul, Nat.cast_mul, div_div_eq_mul_div]
  ring

private theorem nonzeroFrequencies_finite (Y : ℝ) : (nonzeroFrequencies Y).Finite :=
  (elementsInDisk_finite (Real.sqrt Y)).subset fun _ hh => Real.le_sqrt_of_sq_le hh.2

private theorem nonzeroPoissonSummand {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ) (g : SchwartzMap ℂ ℂ)
    {H L : ℝ} (hL : 0 < L) (C b c d f : NonzeroIdeal) (h : Integer)
    (hb : CoeffSpec.Good moduli S b) (hc : CoeffSpec.Good moduli S c)
    (coeff : FixedSpec.Character M hm → ℂ)
    (hphase : RowsSpec.fixedValue ξ b * star (RowsSpec.fixedValue ξ c) *
      PairSpec.phaseAt S
        ((Classical.epsilon (FixedSpec.Represents b) : FixedSpec.PrimaryResidues M hm) /
          Classical.epsilon (FixedSpec.Represents c)) =
      ∑ᶠ χ, coeff χ * (RowsSpec.fixedValue χ b * star (RowsSpec.fixedValue χ c))) :
    poissonPrefactor S ξ W H L C b c f * ((idealMobius d : ℂ) / (idealNorm d : ℂ) *
      PairSpec.pairing b c 1 (normalizedGenerator d) * firstFourierSummand g H b c d h) =
      (((H * idealNorm C / (L * idealNorm d) : ℝ) : ℂ) * (idealMobius d : ℂ) *
        poissonKernel g (rowParameter H L C d h)
          (SeparationSpec.join ((idealNorm C : ℝ) * idealNorm b / L)
            ((idealNorm C : ℝ) * idealNorm c / L))) *
      ∑ᶠ χ, coeff χ *
        ((unsiftedColumn χ C d (dualImage (f,h)) b * W ((idealNorm C : ℝ) * idealNorm b / L)) *
          star (unsiftedColumn χ C d (dualImage (f,h)) c * W ((idealNorm C : ℝ) * idealNorm c / L))) := by
  let B := (idealNorm b : ℝ) * idealNorm c
  let a (x : NonzeroIdeal) : ℂ :=
      (idealMobius x : ℂ) * sexticSymbol x (normalizedGenerator C) ^ 4 *
        sexticSymbol x (normalizedGenerator f) ^ 4 *
        sexticSymbol x (normalizedGenerator d) * residueSymbolPower 6 x (-1) h *
        W ((idealNorm C : ℝ) * idealNorm x / L)
  let U := ((H / Real.sqrt B / idealNorm d : ℝ) : ℂ) *
    RadialSpec.profile (fourier g) (H * PairSpec.integralNorm h / (B * idealNorm d))
  let Y : ℂ := a b * star (a c)
  let Λ : ℂ :=
    ((H * idealNorm C / (L * idealNorm d) : ℝ) : ℂ) *
      poissonKernel g (rowParameter H L C d h)
        (SeparationSpec.join ((idealNorm C : ℝ) * idealNorm b / L)
          ((idealNorm C : ℝ) * idealNorm c / L))
  have hU : U = Λ := normalizedPoissonKernel hL g C d b c h
  have hpart (χ : FixedSpec.Character M hm) (x : NonzeroIdeal)
      (hx : CoeffSpec.Good moduli S x) :
      RowsSpec.fixedValue χ x * a x =
        unsiftedColumn χ C d (dualImage (f,h)) x * W ((idealNorm C : ℝ) * idealNorm x / L) := by
    rw [← unsiftedColumn_twist χ C d x f h hx]
    dsimp [a]
    ring
  have he : poissonPrefactor S ξ W H L C b c f * ((idealMobius d : ℂ) / (idealNorm d : ℂ) *
      PairSpec.pairing b c 1 (normalizedGenerator d) * firstFourierSummand g H b c d h) =
      (U * (idealMobius d : ℂ)) * Y *
        (RowsSpec.fixedValue ξ b * star (RowsSpec.fixedValue ξ c) *
          PairSpec.phaseAt S
            ((Classical.epsilon (FixedSpec.Represents b) : FixedSpec.PrimaryResidues M hm) /
              Classical.epsilon (FixedSpec.Represents c))) := by
    simp only [poissonPrefactor, pairedColumn, PairSpec.pairing, firstFourierSummand, a, U, B, Y,
      sexticSymbol, star_mul, Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  rw [he, hU, hphase, mul_finsum]
  apply Eq.trans ?_ (mul_finsum _ _).symm
  apply finsum_congr
  intro χ
  rw [← hpart χ b hb, ← hpart χ c hc]
  dsimp [Λ,Y]
  simp only [map_mul]
  ring


private theorem nonzeroColumnPair_split {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hvalid : ValidExclusions moduli S) (hM : FixedSpec.AdmissibleModulus moduli S M)
    (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ)
    (C t d x₁ x₂ : NonzeroIdeal) (y : Integer) (L : ℝ)
    (h₁ : RowsSpec.GoodSquarefree S (idealMul (t,x₁)))
    (h₂ : RowsSpec.GoodSquarefree S (idealMul (t,x₂))) :
    let b := idealMul (t,x₁)
    let c := idealMul (t,x₂)
    (unsiftedColumn ξ C d y b * W ((idealNorm C : ℝ) * idealNorm b / L)) *
      star (unsiftedColumn ξ C d y c * W ((idealNorm C : ℝ) * idealNorm c / L)) =
      ((‖unsiftedColumn ξ C d y t‖ ^ 2 : ℝ) : ℂ) *
        (columnFactorValue ξ C t d y x₁ * W (columnPoint L (C,t) x₁)) *
        star (columnFactorValue ξ C t d y x₂ * W (columnPoint L (C,t) x₂)) := by
  dsimp only
  rw [unsiftedColumn_factor hvalid hM ξ C d t x₁ y h₁,
    unsiftedColumn_factor hvalid hM ξ C d t x₂ y h₂,
    columnPoint_split, columnPoint_split]
  let a := unsiftedColumn ξ C d y t
  have ha : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    change a * (starRingEnd ℂ) a = _
    simpa only [Complex.ofReal_pow] using Complex.mul_conj' a
  rw [← ha]
  simp only [star_mul]
  ring



private theorem sum_swap {α β : Type*} {R : Type*} [AddCommMonoid R]
    [Finite α] [Finite β] (K : α → β → R) :
    (∑ᶠ a, ∑ᶠ b, K a b) = ∑ᶠ b, ∑ᶠ a, K a b := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  simp only [finsum_eq_sum_of_fintype]
  exact Finset.sum_comm

private theorem sum_sigma {α : Type*} {β : α → Type*} {R : Type*} [AddCommMonoid R]
    [Finite α] [∀ a, Finite (β a)] (K : (a : α) → β a → R) :
    (∑ᶠ p : Sigma β, K p.1 p.2) = ∑ᶠ a, ∑ᶠ b, K a b := by
  let := Fintype.ofFinite α
  let (a : α) := Fintype.ofFinite (β a)
  simpa only [finsum_eq_sum_of_fintype] using (Fintype.sum_sigma (fun p : Sigma β => K p.1 p.2))

private theorem sum_prod {α β : Type*} {R : Type*} [AddCommMonoid R]
    [Finite α] [Finite β] (K : α → β → R) :
    (∑ᶠ p : α × β, K p.1 p.2) = ∑ᶠ a, ∑ᶠ b, K a b := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  simpa only [finsum_eq_sum_of_fintype] using
    (Fintype.sum_prod_type (fun p : α × β => K p.1 p.2))

private theorem sum_filter {α : Type*} {R : Type*} [AddCommMonoid R]
    [Finite α] (P : α → Prop) (K : α → R) :
    (∑ᶠ a : Subtype P, K a.val) = ∑ᶠ a, if P a then K a else 0 := by
  classical
  let := Fintype.ofFinite α
  simpa only [finsum_eq_sum_of_fintype, Finset.sum_filter] using
    (Finset.sum_subtype (Finset.univ.filter P) (fun a => Finset.mem_filter_univ a) K).symm

private theorem sum_norm_le {α : Type*} [Finite α] (K : α → ℂ) :
    ‖∑ᶠ a, K a‖ ≤ ∑ᶠ a, ‖K a‖ := by
  let := Fintype.ofFinite α
  simpa only [finsum_eq_sum_of_fintype] using norm_sum_le Finset.univ K

private theorem sum_mono {α : Type*} [Finite α] {K J : α → ℝ}
    (h : ∀ a, K a ≤ J a) : (∑ᶠ a, K a) ≤ ∑ᶠ a, J a := by
  let := Fintype.ofFinite α
  simp only [finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun a _ => h a

private theorem commonColumnProduct_mem {S : Set (Ideal Integer)} {T : ℝ}
    {C t : NonzeroIdeal} (x : commonColumns S T C t) :
    commonColumnProduct x ∈ residualColumns S T C :=
  Classical.choose_spec x.property

private theorem columnPoint_eq (L : ℝ) (C t x : NonzeroIdeal) :
    columnPoint L (C,t) x = (idealNorm C : ℝ) * idealNorm t * idealNorm x / L := by
  simp only [columnPoint, columnScale, div_div_eq_mul_div]
  ring

private theorem columnWeight_zero {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} {I : CompactRatios}
    (hvalid : ValidExclusions moduli S) (ξ : FixedSpec.Character M hm)
    {W : ℝ → ℂ} (hW : Function.support W ⊆ Icc I.lower I.upper)
    (C t d : NonzeroIdeal) (y : Integer) (L : ℝ) (x : NonzeroIdeal)
    (hx : RowsSpec.GoodSquarefree S x)
    (hbad : ¬ I.lower ≤ columnPoint L (C,t) x ∨
      ¬ CoeffSpec.Coprime x t ∨ ¬ CoeffSpec.Coprime x C) :
    columnFactorValue ξ C t d y x * W (columnPoint L (C,t) x) = 0 := by
  rcases hbad with h | h | h
  · have hw : W (columnPoint L (C,t) x) = 0 := by
      by_contra hn
      exact h (hW hn).1
    rw [hw, mul_zero]
  · simp [columnFactorValue, h]
  · have hnc : ¬ IsUnit (Ideal.Quotient.mk x.val (normalizedGenerator C)) := by
      rw [quotient_unit_iff, (Eis.normalized_generator_spec C).1.1]
      exact h
    have hd (P : NonzeroIdeal) (hP : P.val.IsPrime) (hle : x.val ≤ P.val) :
        (6 : Integer) ∉ P.val := good_prime_six (good_of_le ⟨hvalid, hx.1⟩ hle) hP
    have hz : sexticSymbol x (normalizedGenerator C) = 0 :=
      (Symbols.symbol_nonunit 6 x 1 (normalizedGenerator C) (Or.inr (Or.inr rfl)) hd).2 hnc
    by_cases ht : CoeffSpec.Coprime x t <;> simp [columnFactorValue, ht, hz]

private def columnPair {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ) (g : SchwartzMap ℂ ℂ)
    (H L : ℝ) (C t d f : NonzeroIdeal) (h : Integer) (x₁ x₂ : NonzeroIdeal) : ℂ :=
  let z₁ := columnPoint L (C,t) x₁
  let z₂ := columnPoint L (C,t) x₂
  (columnFactorValue ξ C t d (dualImage (f,h)) x₁ * W z₁) *
    star (columnFactorValue ξ C t d (dualImage (f,h)) x₂ * W z₂) *
    poissonKernel g (rowParameter H L C d h) (SeparationSpec.join z₁ z₂)

private theorem sum_supportedColumns (window : sumWindowColumnsStatement)
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} {I : CompactRatios}
    (hvalid : ValidExclusions moduli S) (ξ : FixedSpec.Character M hm)
    {W : ℝ → ℂ} (hW : Function.support W ⊆ Icc I.lower I.upper)
    (g : SchwartzMap ℂ ℂ) (H : ℝ) {L : ℝ} (hL : 0 < L)
    (C t d f : NonzeroIdeal) (h : Integer) (ht : t ∈ compatibleFactors S (I.upper * L) C) :
    (∑ᶠ x₁ : commonColumns S (I.upper * L) C t,
      ∑ᶠ x₂ : commonColumns S (I.upper * L) C t, columnPair ξ W g H L C t d f h x₁.val x₂.val) =
      independentColumnSum S I ξ W g H L C t d f h := by
  let A := commonColumns S (I.upper * L) C t
  let B := windowColumns S I.lower I.upper L C t
  have hw : B = supportedColumns S I L (C,t) := by
    ext x
    simp only [B, windowColumns, supportedColumns, mem_ofPred_eq, columnPoint_eq]
  let K := columnPair ξ W g H L C t d f h
  let P (x : NonzeroIdeal) := RowsSpec.GoodSquarefree S x
  let bad (x : NonzeroIdeal) :=
    ¬ I.lower ≤ (idealNorm C : ℝ) * idealNorm t * idealNorm x / L ∨
      ¬ CoeffSpec.Coprime x t ∨ ¬ CoeffSpec.Coprime x C
  have hzero (x : NonzeroIdeal) (hx : bad x) (hxgood : P x) :=
    columnWeight_zero hvalid ξ hW C t d (dualImage (f,h)) L x hxgood (by
      simpa only [columnPoint_eq] using hx)
  have hgA (x : A) : P x.val := goodSquarefree_factors (commonColumnProduct_mem x).1 |>.2.1
  have hgB (x : B) : P x.val := x.property.1
  -- Mask both arguments by squarefreeness when extending the summands off their domains.
  let J (x₁ x₂ : NonzeroIdeal) := if P x₁ ∧ P x₂ then K x₁ x₂ else 0
  have hj₁ (x₁ x₂ : NonzeroIdeal) (hb : bad x₁) : J x₁ x₂ = 0 := by
    unfold J
    split
    · rename_i hp
      simp [K, columnPair, hzero x₁ hb hp.1]
    · rfl
  have hj₂ (x₁ x₂ : NonzeroIdeal) (hb : bad x₂) : J x₁ x₂ = 0 := by
    unfold J
    split
    · rename_i hp
      simp [K, columnPair, hzero x₂ hb hp.2]
    · rfl
  have eq₁ := window (u := I.lower) hvalid hL ht (fun x₁ => ∑ᶠ x₂ : A, J x₁ x₂.val)
    (fun x₁ hb => by simp [hj₁ _ _ hb])
  have eq₂ (x₁ : NonzeroIdeal) := window (u := I.lower) hvalid hL ht (J x₁) (hj₂ x₁)
  unfold independentColumnSum
  rw [← hw]
  calc
    _ = ∑ᶠ x₁ : A, ∑ᶠ x₂ : A, J x₁.val x₂.val := by
      apply finsum_congr; intro x₁
      apply finsum_congr; intro x₂
      simp [J, hgA x₁, hgA x₂, K]
    _ = ∑ᶠ x₁ : B, ∑ᶠ x₂ : A, J x₁.val x₂.val := eq₁
    _ = ∑ᶠ x₁ : B, ∑ᶠ x₂ : B, J x₁.val x₂.val := finsum_congr fun x₁ => eq₂ x₁.val
    _ = _ := by
      apply finsum_congr; intro x₁
      apply finsum_congr; intro x₂
      simp [J, hgB x₁, hgB x₂, K, columnPair]


private def commonHeads (S : Set (Ideal Integer)) (T : ℝ) : Set NonzeroIdeal :=
  {C | RowsSpec.GoodSquarefree S C ∧ (idealNorm C : ℝ) ≤ 2 * T}

private theorem commonHeads_finite (S : Set (Ideal Integer)) (T : ℝ) :
    (commonHeads S T).Finite :=
  (ZCount.ideals_up_to_finite (2 * T)).subset fun _ h => h.2

private theorem head_le_of_residual {S : Set (Ideal Integer)} {T : ℝ} {C b : NonzeroIdeal}
    (hb : b ∈ residualColumns S T C) : (idealNorm C : ℝ) ≤ 2 * T := by
  have h : (idealNorm (idealMul (C,b)) : ℝ) ≤ T := hb.2.2
  rw [idealNorm_mul, Nat.cast_mul] at h
  have hC := idealNorm_ge_one C
  have hb₁ : (idealNorm C : ℝ) ≤ T :=
    (le_mul_of_one_le_right (by positivity) (idealNorm_ge_one b)).trans h
  linarith

private def pairedEquiv (S : Set (Ideal Integer)) (T : ℝ) :
    pairedIndices S T ≃
      Σ C : commonHeads S T, {bc : residualColumns S T C.val × residualColumns S T C.val //
        CoeffSpec.Coprime bc.1.val bc.2.val} where
  toFun p := by
    obtain ⟨⟨C,b,c⟩, hp⟩ := p
    rcases hp with ⟨hC, hb, hc, hCb, hCc, hbc, hnb, hnc⟩
    have h₁ : b ∈ residualColumns S T C := ⟨hb, hCb, hnb⟩
    exact ⟨⟨C, hC, head_le_of_residual h₁⟩, ⟨(⟨b, h₁⟩, ⟨c, hc, hCc, hnc⟩), hbc⟩⟩
  invFun p :=
    ⟨(p.1.val, p.2.val.1.val, p.2.val.2.val), p.1.property.1, p.2.val.1.property.1,
      p.2.val.2.property.1, p.2.val.1.property.2.1, p.2.val.2.property.2.1,
      p.2.property, p.2.val.1.property.2.2, p.2.val.2.property.2.2⟩
  left_inv := by
    rintro ⟨⟨C,b,c⟩, ⟨hC, hb, hc, hCb, hCc, hbc, hnb, hnc⟩⟩
    rfl
  right_inv := by
    rintro ⟨⟨C,hC⟩, ⟨⟨⟨b,hb⟩,⟨c,hc⟩⟩,hbc⟩⟩
    rcases hb with ⟨hb,hCb,hnb⟩
    rcases hc with ⟨hc,hCc,hnc⟩
    rfl

private def outerEquiv (S : Set (Ideal Integer)) (v L : ℝ) :
    outerPairs S v L ≃ Σ C : commonHeads S (v * L), compatibleFactors S (v * L) C.val where
  toFun p := by
    obtain ⟨⟨C,t⟩, hC, ht, hCt, hn⟩ := p
    have h' : (idealNorm C : ℝ) * idealNorm t ≤ 2 * (v * L) := by
      simpa only [mul_assoc] using hn
    exact ⟨⟨C, hC, (le_mul_of_one_le_right (by positivity) (idealNorm_ge_one t)).trans h'⟩,
      ⟨t, ht, hCt, h'⟩⟩
  invFun p :=
    ⟨(p.1.val, p.2.val), p.1.property.1, p.2.property.1, p.2.property.2.1,
      by simpa only [mul_assoc] using p.2.property.2.2⟩
  left_inv := by rintro ⟨⟨C,t⟩, ⟨hC, ht, hCt, hn⟩⟩; rfl
  right_inv := by rintro ⟨⟨C,hC⟩, ⟨t,ht⟩⟩; rfl

private theorem sum_paired (residualFinite : residualColumnsFiniteStatement)
    (S : Set (Ideal Integer)) (T : ℝ) (K : NonzeroIdeal → NonzeroIdeal → NonzeroIdeal → ℂ) :
    (∑ᶠ p : pairedIndices S T, K p.val.1 p.val.2.1 p.val.2.2) =
      ∑ᶠ C : commonHeads S T, ∑ᶠ b : residualColumns S T C.val,
        ∑ᶠ c : residualColumns S T C.val, if CoeffSpec.Coprime b.val c.val then
          K C.val b.val c.val else 0 := by
  let : Finite (commonHeads S T) := commonHeads_finite S T
  let (C : commonHeads S T) : Finite (residualColumns S T C.val) := residualFinite S T C.val
  let G (C : commonHeads S T)
      (bc : {p : residualColumns S T C.val × residualColumns S T C.val //
        CoeffSpec.Coprime p.1.val p.2.val}) := K C.val bc.val.1.val bc.val.2.val
  calc
    _ = ∑ᶠ p : Sigma _, G p.1 p.2 :=
      finsum_eq_of_bijective _ (pairedEquiv S T).bijective fun p => by
        rcases p with ⟨⟨C,b,c⟩, ⟨hC, hb, hc, hCb, hCc, hbc, hnb, hnc⟩⟩
        rfl
    _ = ∑ᶠ C, ∑ᶠ bc, G C bc := sum_sigma G
    _ = _ := by
      apply finsum_congr
      intro C
      rw [show (∑ᶠ bc, G C bc) =
          ∑ᶠ bc : residualColumns S T C.val × residualColumns S T C.val,
            if CoeffSpec.Coprime bc.1.val bc.2.val then K C.val bc.1.val bc.2.val else 0 from
        sum_filter (fun bc : residualColumns S T C.val × residualColumns S T C.val =>
          CoeffSpec.Coprime bc.1.val bc.2.val) (fun bc => K C.val bc.1.val bc.2.val)]
      exact sum_prod (fun (b c : residualColumns S T C.val) =>
        if CoeffSpec.Coprime b.val c.val then K C.val b.val c.val else 0)

private theorem sum_outer {R : Type*} [AddCommMonoid R]
    (compatibleFinite : compatibleFactorsFiniteStatement)
    (S : Set (Ideal Integer)) (v L : ℝ) (K : NonzeroIdeal → NonzeroIdeal → R) :
    (∑ᶠ C : commonHeads S (v * L), ∑ᶠ t : compatibleFactors S (v * L) C.val, K C.val t.val) =
      ∑ᶠ Ct : outerPairs S v L, K Ct.val.1 Ct.val.2 := by
  let : Finite (commonHeads S (v * L)) := commonHeads_finite S (v * L)
  let (C : commonHeads S (v * L)) : Finite (compatibleFactors S (v * L) C.val) :=
    compatibleFinite S (v * L) C.val
  let G (C : commonHeads S (v * L)) (t : compatibleFactors S (v * L) C.val) :=
    K C.val t.val
  exact (sum_sigma G).symm.trans
    (finsum_eq_of_bijective _ (outerEquiv S v L).symm.bijective fun _ => rfl)


private def residualPair {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ) (g : SchwartzMap ℂ ℂ)
    (H L : ℝ) (C d f : NonzeroIdeal) (h : Integer) (b c : NonzeroIdeal) : ℂ :=
  let z₁ := (idealNorm C : ℝ) * idealNorm b / L
  let z₂ := (idealNorm C : ℝ) * idealNorm c / L
  (unsiftedColumn ξ C d (dualImage (f,h)) b * W z₁) *
    star (unsiftedColumn ξ C d (dualImage (f,h)) c * W z₂) *
    poissonKernel g (rowParameter H L C d h) (SeparationSpec.join z₁ z₂)

private def rowCoefficient (a : ℂ) (H L F : ℝ) (C d f : NonzeroIdeal) : ℂ :=
  if CoeffSpec.Coprime C f then a * (idealMobius d : ℂ) * (poissonFactor H L F C d : ℂ) else 0

private theorem block_expand {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hvalid : ValidExclusions moduli S) (hM : FixedSpec.AdmissibleModulus moduli S M)
    (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ) (g : SchwartzMap ℂ ℂ)
    {H L F : ℝ} (hL : 0 < L) (hF : 0 < F) (CΦ v : ℝ)
    (coeff : FixedSpec.Character M hm → ℂ)
    (hphase : ∀ b c : NonzeroIdeal, IsGood S b.val → IsGood S c.val →
      ∀ (r s : FixedSpec.PrimaryResidues M hm),
        FixedSpec.Represents b r → FixedSpec.Represents c s →
        RowsSpec.fixedValue ξ b * star (RowsSpec.fixedValue ξ c) * PairSpec.phaseAt S (r / s) =
          ∑ᶠ χ, coeff χ * (RowsSpec.fixedValue χ b * star (RowsSpec.fixedValue χ c)))
    (C b c f : NonzeroIdeal) (hb : IsGood S b.val) (hc : IsGood S c.val) :
    (((L * F)⁻¹ : ℝ) : ℂ) * nonzeroPoissonBlock S ξ W g CΦ v H L C b c f =
      ∑ᶠ d : inclusionDivisors C, ∑ᶠ h : nonzeroFrequencies (frequencyCutoff CΦ v H L C d.val),
        ∑ᶠ χ, rowCoefficient (coeff χ) H L F C d.val f * residualPair χ W g H L C d.val f h.val b c := by
  by_cases hCf : CoeffSpec.Coprime C f
  · have ex := (ZFixed.representatives moduli S M hm hvalid hM).2.1
    have hphase' := hphase b c hb hc _ _ (Classical.epsilon_spec (ex b hb))
      (Classical.epsilon_spec (ex c hc))
    simp only [nonzeroPoissonBlock, ite_eq_left hCf, mul_finsum]
    apply finsum_congr
    intro d
    apply finsum_congr
    intro h
    rw [nonzeroPoissonSummand ξ W g hL C b c d.val f h.val ⟨hvalid, hb⟩ ⟨hvalid, hc⟩ coeff hphase']
    rw [mul_finsum, mul_finsum]
    apply finsum_congr
    intro χ
    have hd := (idealNorm_ge_one d.val)
    have ha : (L * F)⁻¹ * (H * idealNorm C / (L * idealNorm d.val)) =
        poissonFactor H L F C d.val := by
      unfold poissonFactor
      field_simp [hL.ne', hF.ne', (by linarith : (idealNorm d.val : ℝ) ≠ 0)]
    simp only [rowCoefficient, ite_eq_left hCf, residualPair]
    rw [← ha, Complex.ofReal_mul]
    ring
  · simp [nonzeroPoissonBlock, rowCoefficient, hCf]

private theorem residualPair_split {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} {T : ℝ}
    (hvalid : ValidExclusions moduli S) (hM : FixedSpec.AdmissibleModulus moduli S M)
    (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ) (g : SchwartzMap ℂ ℂ)
    (H L : ℝ) (C t d f : NonzeroIdeal) (h : Integer) (x₁ x₂ : commonColumns S T C t) :
    residualPair ξ W g H L C d f h (commonColumnProduct x₁) (commonColumnProduct x₂) =
      ((‖unsiftedColumn ξ C d (dualImage (f,h)) t‖ ^ 2 : ℝ) : ℂ) *
        columnPair ξ W g H L C t d f h x₁.val x₂.val := by
  let b := idealMul (t,x₁.val)
  let c := idealMul (t,x₂.val)
  have h₁ : RowsSpec.GoodSquarefree S b := (commonColumnProduct_mem x₁).1
  have h₂ : RowsSpec.GoodSquarefree S c := (commonColumnProduct_mem x₂).1
  change residualPair ξ W g H L C d f h b c = _
  dsimp only [residualPair, columnPair, b, c]
  rw [nonzeroColumnPair_split hvalid hM ξ W C t d x₁.val x₂.val (dualImage (f,h)) L h₁ h₂]
  -- The frequencies are unchanged by replacing the two column arguments.
  rw [columnPoint_split C t x₁.val L, columnPoint_split C t x₂.val L]
  ring

private def commonCoefficient {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (χ : FixedSpec.Character M hm) (a : ℂ) (H L F : ℝ) (C t d f : NonzeroIdeal)
    (h : Integer) : ℂ :=
  (idealMobius t : ℂ) * rowCoefficient a H L F C d f *
    ((‖unsiftedColumn χ C d (dualImage (f,h)) t‖ ^ 2 : ℝ) : ℂ)

private theorem commonCoefficient_norm_le {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hvalid : ValidExclusions moduli S) (hM : FixedSpec.AdmissibleModulus moduli S M)
    (χ : FixedSpec.Character M hm) {a : ℂ} (ha : ‖a‖ ≤ 1)
    {H L F : ℝ} (hH : 0 < H) (hF : 0 < F) (C t d f : NonzeroIdeal) (h : Integer)
    (ht : IsGood S t.val) :
    ‖commonCoefficient χ a H L F C t d f h‖ ≤ poissonFactor H L F C d := by
  have hA := poissonFactor_nonneg (L := L) hH.le hF.le C d
  by_cases hCf : CoeffSpec.Coprime C f
  · have hu := unsiftedColumn_norm hvalid hM χ C d t (dualImage (f,h)) ht
    simp only [commonCoefficient, rowCoefficient, ite_eq_left hCf, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hA, abs_of_nonneg (sq_nonneg (‖unsiftedColumn χ C d (dualImage (f,h)) t‖))]
    calc
      _ ≤ 1 * (1 * 1 * poissonFactor H L F C d) * (1 : ℝ) ^ 2 := by
        gcongr <;> exact norm_idealMobius_le _
      _ = _ := by ring
  · simpa [commonCoefficient, rowCoefficient, hCf] using hA

private theorem commute_row_sums {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    [Finite (FixedSpec.Character M hm)] {X : Type} [Finite X]
    (C : NonzeroIdeal) (CΦ v H L : ℝ)
    (K : (d : inclusionDivisors C) →
      nonzeroFrequencies (frequencyCutoff CΦ v H L C d.val) →
        FixedSpec.Character M hm → X → X → ℂ) :
    (∑ᶠ x₁, ∑ᶠ x₂, ∑ᶠ d, ∑ᶠ h, ∑ᶠ χ, K d h χ x₁ x₂) =
      ∑ᶠ d, ∑ᶠ h, ∑ᶠ χ, ∑ᶠ x₁, ∑ᶠ x₂, K d h χ x₁ x₂ := by
  let D := inclusionDivisors C
  let E (d : D) := nonzeroFrequencies (frequencyCutoff CΦ v H L C d.val)
  let Xχ := FixedSpec.Character M hm
  let : Finite D := inclusionDivisors_finite C
  let (d : D) : Finite (E d) := nonzeroFrequencies_finite _
  let J (r : Σ d : D, E d × Xχ) (x : X × X) := K r.1 r.2.1 r.2.2 x.1 x.2
  calc
    _ = ∑ᶠ x : X × X, ∑ᶠ r : Sigma _, J r x := by
      rw [sum_prod (fun x₁ x₂ => ∑ᶠ r : Σ d : D, E d × Xχ, J r (x₁,x₂))]
      apply finsum_congr; intro x₁
      apply finsum_congr; intro x₂
      rw [sum_sigma (fun (d : D) (r : E d × Xχ) => J ⟨d,r⟩ (x₁,x₂))]
      apply finsum_congr; intro d
      exact (sum_prod (K d · · x₁ x₂)).symm
    _ = ∑ᶠ r, ∑ᶠ x, J r x := sum_swap _
    _ = _ := by
      rw [sum_sigma (fun (d : D) (r : E d × Xχ) => ∑ᶠ x, J ⟨d,r⟩ x)]
      apply finsum_congr; intro d
      rw [sum_prod (fun (h : E d) (χ : Xχ) => ∑ᶠ x, J ⟨d,(h,χ)⟩ x)]
      apply finsum_congr; intro h
      apply finsum_congr; intro χ
      exact sum_prod (K d h χ)


private theorem group_residual_sum (quotients : sumCommonColumnsStatement)
    (commonFinite : commonColumnsFiniteStatement) (window : sumWindowColumnsStatement)
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3} [Finite (FixedSpec.Character M hm)]
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} {I : CompactRatios}
    (hvalid : ValidExclusions moduli S) (hM : FixedSpec.AdmissibleModulus moduli S M)
    {W : ℝ → ℂ} (hW : Function.support W ⊆ Icc I.lower I.upper)
    (g : SchwartzMap ℂ ℂ) (CΦ H L F : ℝ) (hL : 0 < L)
    (coeff : FixedSpec.Character M hm → ℂ)
    (C f : NonzeroIdeal) :
    (∑ᶠ b : residualColumns S (I.upper * L) C, ∑ᶠ c : residualColumns S (I.upper * L) C,
      if CoeffSpec.Coprime b.val c.val then
        ∑ᶠ d : inclusionDivisors C,
          ∑ᶠ h : nonzeroFrequencies (frequencyCutoff CΦ I.upper H L C d.val),
            ∑ᶠ χ, rowCoefficient (coeff χ) H L F C d.val f *
              residualPair χ W g H L C d.val f h.val b.val c.val
      else 0) =
    ∑ᶠ t : compatibleFactors S (I.upper * L) C, ∑ᶠ d : inclusionDivisors C,
      ∑ᶠ h : nonzeroFrequencies (frequencyCutoff CΦ I.upper H L C d.val), ∑ᶠ χ,
        commonCoefficient χ (coeff χ) H L F C t.val d.val f h.val *
          independentColumnSum S I χ W g H L C t.val d.val f h.val := by
  let R (b c : NonzeroIdeal) := ∑ᶠ d : inclusionDivisors C,
    ∑ᶠ h : nonzeroFrequencies (frequencyCutoff CΦ I.upper H L C d.val),
      ∑ᶠ χ, rowCoefficient (coeff χ) H L F C d.val f * residualPair χ W g H L C d.val f h.val b c
  change (∑ᶠ b : residualColumns S (I.upper * L) C, ∑ᶠ c : residualColumns S (I.upper * L) C,
      if CoeffSpec.Coprime b.val c.val then R b.val c.val else 0) = _
  rw [quotients C R]
  apply finsum_congr
  intro t
  let X := commonColumns S (I.upper * L) C t.val
  let : Finite X := commonFinite S (I.upper * L) C t.val
  let K (d : inclusionDivisors C)
      (h : nonzeroFrequencies (frequencyCutoff CΦ I.upper H L C d.val))
      (χ : FixedSpec.Character M hm) (x₁ x₂ : X) :=
    (idealMobius t.val : ℂ) * (rowCoefficient (coeff χ) H L F C d.val f *
      residualPair χ W g H L C d.val f h.val (commonColumnProduct x₁) (commonColumnProduct x₂))
  calc
    _ = ∑ᶠ x₁ : X, ∑ᶠ x₂ : X, ∑ᶠ d, ∑ᶠ h, ∑ᶠ χ, K d h χ x₁ x₂ := by
      simp only [R, K, mul_finsum]
      rfl
    _ = ∑ᶠ d, ∑ᶠ h, ∑ᶠ χ, ∑ᶠ x₁ : X, ∑ᶠ x₂ : X, K d h χ x₁ x₂ :=
      commute_row_sums C CΦ I.upper H L K
    _ = _ := by
      apply finsum_congr; intro d
      apply finsum_congr; intro h
      apply finsum_congr; intro χ
      rw [← sum_supportedColumns window hvalid χ hW g H hL C t.val d.val f h.val t.property]
      simp only [mul_finsum]
      apply finsum_congr; intro x₁
      apply finsum_congr; intro x₂
      dsimp only [K]
      rw [residualPair_split hvalid hM χ W g H L C t.val d.val f h.val x₁ x₂]
      unfold commonCoefficient
      ring

private theorem order_grouped_sums {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    [Finite (FixedSpec.Character M hm)]
    (S : Set (Ideal Integer)) (CΦ v H L F : ℝ)
    (K : RowsSpec.outerIndices S F → (Ct : outerPairs S v L) →
      (d : inclusionDivisors Ct.val.1) →
        nonzeroFrequencies (frequencyCutoff CΦ v H L Ct.val.1 d.val) →
          FixedSpec.Character M hm → ℂ) :
    (∑ᶠ f, ∑ᶠ Ct, ∑ᶠ d, ∑ᶠ h, ∑ᶠ χ, K f Ct d h χ) =
      ∑ᶠ χ, ∑ᶠ Ct, ∑ᶠ d, ∑ᶠ f, ∑ᶠ h, K f Ct d h χ := by
  let : Finite (RowsSpec.outerIndices S F) := outerIndices_finite S F
  let : Finite (outerPairs S v L) := outerPairs_finite S v L
  let (Ct : outerPairs S v L) : Finite (inclusionDivisors Ct.val.1) :=
    inclusionDivisors_finite Ct.val.1
  let (Ct : outerPairs S v L) (d : inclusionDivisors Ct.val.1) :
      Finite (nonzeroFrequencies (frequencyCutoff CΦ v H L Ct.val.1 d.val)) :=
    nonzeroFrequencies_finite _
  calc
    _ = ∑ᶠ Ct, ∑ᶠ f, ∑ᶠ d, ∑ᶠ h, ∑ᶠ χ, K f Ct d h χ := sum_swap _
    _ = ∑ᶠ Ct, ∑ᶠ d, ∑ᶠ f, ∑ᶠ h, ∑ᶠ χ, K f Ct d h χ :=
      finsum_congr fun Ct => sum_swap _
    _ = ∑ᶠ Ct, ∑ᶠ d, ∑ᶠ f, ∑ᶠ χ, ∑ᶠ h, K f Ct d h χ :=
      finsum_congr fun Ct => finsum_congr fun d => finsum_congr fun f => sum_swap (K f Ct d)
    _ = ∑ᶠ Ct, ∑ᶠ d, ∑ᶠ χ, ∑ᶠ f, ∑ᶠ h, K f Ct d h χ :=
      finsum_congr fun Ct => finsum_congr fun d => sum_swap _
    _ = ∑ᶠ Ct, ∑ᶠ χ, ∑ᶠ d, ∑ᶠ f, ∑ᶠ h, K f Ct d h χ :=
      finsum_congr fun Ct => sum_swap _
    _ = _ := sum_swap _

/-- Regrouping under the frozen common-divisor and column-window statements. -/
theorem norm_nonzeroPoisson_le_conditional
    (residualFinite : residualColumnsFiniteStatement)
    (compatibleFinite : compatibleFactorsFiniteStatement)
    (commonFinite : commonColumnsFiniteStatement)
    (quotients : sumCommonColumnsStatement)
    (window : sumWindowColumnsStatement) : normNonzeroPoissonStatement := by
  intro I moduli S M hm hvalid hM ξ W hW g CΦ H L F hH hL hF
  let : Finite (FixedSpec.PrimaryResidues M hm) :=
    (ZFixed.representatives moduli S M hm hvalid hM).1
  let : Finite (FixedSpec.Character M hm) :=
    (AddChar.linearIndependent (Additive (FixedSpec.PrimaryResidues M hm)) ℂ).finite
  obtain ⟨coeff, hcoeff, hphase⟩ := phaseExpansion hvalid hM ξ
  let K (f : RowsSpec.outerIndices S F) (Ct : outerPairs S I.upper L)
      (d : inclusionDivisors Ct.val.1)
      (h : nonzeroFrequencies (frequencyCutoff CΦ I.upper H L Ct.val.1 d.val))
      (χ : FixedSpec.Character M hm) :=
    commonCoefficient χ (coeff χ) H L F Ct.val.1 Ct.val.2 d.val f.val h.val *
      independentColumnSum S I χ W g H L Ct.val.1 Ct.val.2 d.val f.val h.val
  -- Preserve cancellation within both column sums before using the triangle inequality.
  have hexact :
      (((L * F)⁻¹ : ℝ) : ℂ) *
        (∑ᶠ f : RowsSpec.outerIndices S F, ∑ᶠ p : pairedIndices S (I.upper * L),
          nonzeroPoissonBlock S ξ W g CΦ I.upper H L p.val.1 p.val.2.1 p.val.2.2 f.val) =
      ∑ᶠ f, ∑ᶠ Ct, ∑ᶠ d, ∑ᶠ h, ∑ᶠ χ, K f Ct d h χ := by
    rw [mul_finsum]
    apply finsum_congr
    intro f
    rw [sum_paired residualFinite S (I.upper * L)
      (fun C b c => nonzeroPoissonBlock S ξ W g CΦ I.upper H L C b c f.val), mul_finsum]
    calc
      _ = ∑ᶠ C : commonHeads S (I.upper * L), ∑ᶠ t : compatibleFactors S (I.upper * L) C.val,
          ∑ᶠ d : inclusionDivisors C.val,
            ∑ᶠ h : nonzeroFrequencies (frequencyCutoff CΦ I.upper H L C.val d.val), ∑ᶠ χ,
              commonCoefficient χ (coeff χ) H L F C.val t.val d.val f.val h.val *
                independentColumnSum S I χ W g H L C.val t.val d.val f.val h.val := by
        apply finsum_congr
        intro C
        rw [← group_residual_sum quotients commonFinite window hvalid hM hW g CΦ H L F hL
          coeff C.val f.val]
        simp only [mul_finsum]
        apply finsum_congr; intro b
        apply finsum_congr; intro c
        split
        · exact block_expand hvalid hM ξ W g hL hF CΦ I.upper coeff hphase
            C.val b.val c.val f.val b.property.1.1 c.property.1.1
        · exact mul_zero _
      _ = _ := sum_outer compatibleFinite S I.upper L (fun C t =>
        ∑ᶠ d : inclusionDivisors C,
          ∑ᶠ h : nonzeroFrequencies (frequencyCutoff CΦ I.upper H L C d.val), ∑ᶠ χ,
            commonCoefficient χ (coeff χ) H L F C t d.val f.val h.val *
              independentColumnSum S I χ W g H L C t d.val f.val h.val)
  have hn : ‖(((L * F)⁻¹ : ℝ) : ℂ)‖ = (L * F)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [← hn, ← norm_mul, hexact, order_grouped_sums S CΦ I.upper H L F K]
  let : Finite (RowsSpec.outerIndices S F) := outerIndices_finite S F
  let : Finite (outerPairs S I.upper L) := outerPairs_finite S I.upper L
  refine (sum_norm_le _).trans (sum_mono fun χ => (sum_norm_le _).trans (sum_mono fun Ct => ?_))
  let : Finite (inclusionDivisors Ct.val.1) := inclusionDivisors_finite Ct.val.1
  refine (sum_norm_le _).trans (sum_mono fun d => (sum_norm_le _).trans (sum_mono fun f => ?_))
  let : Finite (nonzeroFrequencies (frequencyCutoff CΦ I.upper H L Ct.val.1 d.val)) :=
    nonzeroFrequencies_finite _
  refine (sum_norm_le _).trans (sum_mono fun h => ?_)
  dsimp only [K]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (commonCoefficient_norm_le hvalid hM χ (hcoeff χ) hH hF Ct.val.1 Ct.val.2 d.val
      f.val h.val Ct.property.2.1.1) (norm_nonneg _)

end
end LocalUniformity.Eisenstein.FirstPoissonGrouped

theorem _root_.«LocalUniformity».«Eisenstein».«FirstPoissonGrouped».«norm_nonzeroPoisson_le» : _root_.«LocalUniformity».«Eisenstein».«FirstPoissonGroupedSpec».«normNonzeroPoissonStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«FirstPoissonGrouped».«norm_nonzeroPoisson_le_conditional» (@_root_.«LocalUniformity».«Eisenstein».«FirstPoissonDivisors».«residualColumns_finite») (@_root_.«LocalUniformity».«Eisenstein».«FirstPoissonDivisors».«compatibleFactors_finite») (@_root_.«LocalUniformity».«Eisenstein».«FirstPoissonDivisors».«commonColumns_finite») (@_root_.«LocalUniformity».«Eisenstein».«FirstPoissonDivisors».«sum_commonColumns») (@_root_.«LocalUniformity».«Eisenstein».«FirstPoissonDivisors».«sum_windowColumns»)
