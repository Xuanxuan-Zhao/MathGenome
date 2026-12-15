import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticRegroup
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticExchange
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticNormCharacter
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFirstPoissonGrouped
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.SexticRegroup

open LocalUniformity.Eisenstein FixedSpec FirstPoissonDivisorsSpec CompletedSpec
open Classical
open scoped ContDiff
open Spec

noncomputable section

open private idealMul idealNorm_mul factor_pairs_card exponentsEquiv
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
open private principal_nonzero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private goodSquarefree_factors fixedValue_mul phaseAt_eq sextic_inv norm_sextic_le
  norm_idealMobius_le fixedValue_eq quotient_unit_iff
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFirstPoissonGrouped
open private goodSquarefree_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFirstPoisson
open private coprime_mul_right
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFirstPoissonDivisors
open private sextic_power_mul sextic_pow_six from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff
open private integralNorm_mul integralNorm_generator from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Pair
open private arch_mul arch_norm from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Scalar

private theorem product_eq (a b : NonzeroIdeal) : product a b = idealMul (a,b) := by
  unfold product
  rw [dite_eq_left (show a.val * b.val ≠ ⊥ from mul_ne_zero a.property b.property)]
  rfl

private theorem product_val (a b : NonzeroIdeal) : (product a b).val = a.val * b.val := by
  rw [product_eq]
  rfl

private theorem norm_product (a b : NonzeroIdeal) :
    (idealNorm (product a b) : ℝ) = (idealNorm a : ℝ) * idealNorm b := by
  rw [product_eq, idealNorm_mul, Nat.cast_mul]

private theorem generator_product (a b : NonzeroIdeal) :
    normalizedGenerator (product a b) = normalizedGenerator a * normalizedGenerator b :=
  Eis.normalized_generator_mul a b _ (product_val a b)

private theorem generator_ne_zero (a : NonzeroIdeal) : normalizedGenerator a ≠ 0 :=
  (principal_nonzero _).mp ((Eis.normalized_generator_spec a).1.1.symm ▸ a.property)

private theorem qpos (a : NonzeroIdeal) : (0 : ℝ) < idealNorm a := by
  exact_mod_cast ZCount.ideal_norm_pos a

private theorem coprime_of_le {a b c : NonzeroIdeal} (hab : CoeffSpec.Coprime a b)
    (hbc : b.val ≤ c.val) : CoeffSpec.Coprime a c :=
  top_le_iff.mp (hab ▸ sup_le_sup_left hbc a.val)

private theorem coprime_symm {a b : NonzeroIdeal} (h : CoeffSpec.Coprime a b) :
    CoeffSpec.Coprime b a := (sup_comm _ _).trans h

theorem rowFiberBound : Spec.rowFiberBound := by
  intro r f k
  let P := {p : NonzeroIdeal × NonzeroIdeal // idealMul p = f}
  let : Finite P := Finite.of_equiv _ (exponentsEquiv f).symm
  let toPair (p : RowFiber r f k) : P :=
    ⟨(p.val.2.1, p.val.2.2.1), (product_eq _ _).symm.trans p.property.2.1.symm⟩
  have hi : Function.Injective toPair := by
    rintro ⟨⟨g,e,w,h⟩, hg,hf,hk⟩ ⟨⟨g',e',w',h'⟩, hg',hf',hk'⟩ heq
    have he : e = e' := congrArg (fun p : P => p.val.1) heq
    have hw : w = w' := congrArg (fun p : P => p.val.2) heq
    subst e'
    subst w'
    have hh : h = h' := mul_left_cancel₀ (generator_ne_zero e) (hk.symm.trans hk')
    exact Subtype.ext (Prod.ext (hg.trans hg'.symm) (Prod.ext rfl (Prod.ext rfl hh)))
  exact ⟨Finite.of_injective toPair hi, (Nat.card_le_card_of_injective toPair hi).trans_eq
    (factor_pairs_card f)⟩

theorem rowChange : Spec.rowChange := by
  intro moduli S hv g e w h hg hw hgw hge hh
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr hge
  have hn : I ≠ ⊥ := by
    intro hz
    apply g.property
    rw [hI, hz, Ideal.mul_bot]
  let r : NonzeroIdeal := ⟨I, hn⟩
  have hgr : g = product r e := Subtype.ext (by rw [product_val, mul_comm]; exact hI)
  have hg' : RowsSpec.GoodSquarefree S (idealMul (r,e)) := by simpa only [← product_eq, ← hgr]
  obtain ⟨hr, he, hre⟩ := goodSquarefree_factors hg'
  have hew : CoeffSpec.Coprime e w :=
    coprime_symm (coprime_of_le (coprime_symm hgw) hge)
  have hrw : CoeffSpec.Coprime r w :=
    coprime_symm (coprime_of_le (coprime_symm hgw) (hgr ▸ (show (product r e).val ≤ r.val by
      rw [product_val]; exact Ideal.mul_le_left)))
  refine ⟨r, hgr, hr, ?_, ?_, mul_ne_zero (generator_ne_zero e) hh⟩
  · rw [product_eq]
    exact goodSquarefree_mul hv he hw hew
  · rw [product_eq]
    exact (coprime_mul_right r e w).2 ⟨hre, hrw⟩

theorem scales : Spec.scales := by
  intro D r e w n₁ n₂ h
  dsimp only
  have hD := D.property
  have hr := qpos r
  have he := qpos e
  have hw := qpos w
  have h₁ := qpos n₁
  have h₂ := qpos n₂
  simp only [point, norm_product, integralNorm_mul, integralNorm_generator]
  constructor
  · have hprod :
        ((idealNorm n₁ : ℝ) * idealNorm r * ((idealNorm e : ℝ) * idealNorm w) / D.val) *
          ((idealNorm n₂ : ℝ) * idealNorm r * ((idealNorm e : ℝ) * idealNorm w) / D.val) =
        (((idealNorm r : ℝ) * idealNorm e / D.val)^2) *
          (((idealNorm w : ℝ) * idealNorm n₁) * ((idealNorm w : ℝ) * idealNorm n₂)) := by ring
    rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hs : 0 < Real.sqrt (((idealNorm w : ℝ) * idealNorm n₁) *
        ((idealNorm w : ℝ) * idealNorm n₂)) := Real.sqrt_pos.2 (by positivity)
    field_simp
  · field_simp

theorem rowCutoff : Spec.rowCutoff := by
  intro D r f n₁ n₂ k Φ s CΦ hΦ
  dsimp only
  intro h₁ h₂ hnonzero band R C hR hr hC
  let x₁ := point D.val r f n₁
  let x₂ := point D.val r f n₂
  have hx₁ : 0 < x₁ := lt_of_lt_of_le (by norm_num) h₁.1
  have hx₂ : 0 < x₂ := lt_of_lt_of_le (by norm_num) h₂.1
  let Q := PairSpec.integralNorm k
  have hQ : 0 ≤ Q := sq_nonneg _
  have hqr := qpos r
  have hD := D.property
  let t : ℝ := Q * (idealNorm r : ℝ)^2 / (D.val * x₁ * x₂)
  have ht : t ≤ CΦ := (hΦ.2.2.2.2.2 ⟨by change 0 ≤ t; exact div_nonneg (mul_nonneg hQ (sq_nonneg _)) (by positivity),
    subset_tsupport _ hnonzero⟩).2
  have ht' := (div_le_iff₀ (show 0 < D.val * x₁ * x₂ by positivity)).mp ht
  have hCΦ := hΦ.1
  have hbound : x₁ * x₂ ≤ 4 := by nlinarith [mul_le_mul h₁.2 h₂.2 hx₂.le (by norm_num : (0:ℝ) ≤ 2)]
  have hr2 : (band.lower * R)^2 ≤ (idealNorm r : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity [band.lower_pos]) hr 2
  have hCb : 4 * CΦ ≤ C * band.lower^2 := hC
  unfold SexticEnergy.Spec.rowCutoffValue
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (sq_pos_of_pos hR)).2
  have hl : Q * (band.lower * R)^2 ≤ C * band.lower^2 * D.val := calc
    _ ≤ Q * (idealNorm r : ℝ)^2 := mul_le_mul_of_nonneg_left hr2 hQ
    _ ≤ CΦ * (D.val * x₁ * x₂) := ht'
    _ ≤ (4 * CΦ) * D.val := by
      have hh := mul_le_mul_of_nonneg_left hbound (mul_nonneg hCΦ.le hD.le)
      nlinarith only [hh]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCb hD.le
  have hl' : (Q * R^2) * band.lower^2 ≤ (C * D.val) * band.lower^2 := by
    convert hl using 1 <;> ring
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos band.lower_pos)).mp (by simpa only [mul_comm (band.lower^2)] using hl')

private theorem symbol_mul {moduli S} {n : NonzeroIdeal}
    (hn : CoeffSpec.Good moduli S n) (u v : Integer) :
    sexticSymbol n (u*v) = sexticSymbol n u * sexticSymbol n v :=
  sextic_power_mul n hn 1 u v

private theorem symbol_fourth {moduli S} {n : NonzeroIdeal}
    (hn : CoeffSpec.Good moduli S n) (u : Integer) :
    sexticSymbol n (u^4) = sexticSymbol n u ^ 4 := by
  simp only [pow_succ, pow_zero, one_mul, symbol_mul hn]

theorem symbolChange : Spec.symbolChange := by
  intro moduli S n e w h hn
  rw [generator_product, symbol_mul hn, symbol_mul hn, symbol_fourth hn, symbol_mul hn,
    sextic_inv moduli S n hn]
  by_cases he : IsUnit (Ideal.Quotient.mk n.val (normalizedGenerator e))
  · have hz := sextic_pow_six hn (normalizedGenerator e) he
    have hconj := Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hz (by decide))
    change sexticSymbol n h * (starRingEnd ℂ) (sexticSymbol n (normalizedGenerator e)) * _ = _
    rw [← hconj]
    have hi : (sexticSymbol n (normalizedGenerator e)) ^ 4 *
        sexticSymbol n (normalizedGenerator e) = (sexticSymbol n (normalizedGenerator e))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      calc
        _ = sexticSymbol n (normalizedGenerator e) ^ 6 := by ring
        _ = 1 := hz
    rw [mul_pow, ← hi]
    ring
  · have hz : sexticSymbol n (normalizedGenerator e) = 0 :=
      (SexticIdeals.good_symbol_nonunit moduli S n hn.1 hn.2 1 (normalizedGenerator e)).2 he
    simp [hz]

theorem phaseExpansion : Spec.phaseExpansion := by
  intro q _ ψ hψ M hm S m hM
  have hv : ValidExclusions m S := SexticNormCharacter.valid_exclusions ψ
  have hMq : M.val ≤ principal (q : Integer) := by
    rw [← hψ]
    exact hM.2.2.2.1 _ (Finset.mem_singleton_self _)
  obtain ⟨η, hη⟩ := SexticNormCharacter.norm_character (hm := hm) ψ hMq
  obtain ⟨G, P, hG, _, _, hnorm, _⟩ := ZFixed.phases m S M hm hv hM
  let : Finite (Additive (PrimaryResidues M hm)) := (ZFixed.representatives m S M hm hv hM).1
  let F (z : PrimaryResidues M hm) := η (Additive.ofMul z) * G z⁻¹
  obtain ⟨c, hc, hs⟩ := SexticNormCharacter.quotient_expansion (hm := hm) hv hM F 1
    (fun z => by
      change ‖η (Additive.ofMul z) * G z⁻¹‖ ≤ 1
      rw [norm_mul, AddChar.norm_apply, hnorm, mul_one])
  refine ⟨c,hc,fun b d hb hd vb vd hvb hvd => ?_⟩
  simp only [fixedValue_eq _ hvb, fixedValue_eq _ hvd]
  rw [← hs vb vd]
  dsimp only [F]
  rw [inv_div, phaseAt_eq hv hM hG]
  have hmη : η (Additive.ofMul (vb / vd)) = η (Additive.ofMul vb) * star (η (Additive.ofMul vd)) := by
    rw [div_eq_mul_inv]
    change η (Additive.ofMul vb + -Additive.ofMul vd) = _
    rw [AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, Complex.inv_eq_conj (AddChar.norm_apply _ _)]
    rfl
  rw [hmη, hη b vb hvb, hη d vd hvd]
  rfl

theorem rowScalarBound : Spec.rowScalarBound := by
  intro moduli S M hm hv ξ e w h hw
  have hg : CoeffSpec.Good moduli S w := ⟨hv, hw.1⟩
  have ha := ZCoeff.a_norm moduli S w hg hw.2
  have hη : ‖RowsSpec.fixedValue ξ w‖ ≤ 1 := by
    -- Characters of the finite primary residue group are unitary.
    have : Finite (Integer ⧸ M.val) := Symbols.finite_residue M
    let : Finite (PrimaryResidues M hm) := inferInstance
    exact (AddChar.norm_apply ξ _).le
  unfold rowScalar
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hcol : ‖column ξ e h w‖ ≤ 1 := by
    simp only [column, sextic_inv moduli S w hg, norm_mul, norm_star, ha, one_mul]
    calc
      ‖RowsSpec.fixedValue ξ w‖ * ‖sexticSymbol w (normalizedGenerator e)‖ * ‖sexticSymbol w h‖
          ≤ 1 * 1 * 1 := by gcongr <;> exact norm_sextic_le hg _
      _ = 1 := by norm_num
  calc
    ‖(idealMobius e : ℂ)‖ * ‖(idealMobius w : ℂ)‖ * ‖column ξ e h w‖ ^ 2
        ≤ 1 * 1 * 1^2 := by gcongr <;> exact norm_idealMobius_le _
    _ = 1 := by norm_num

theorem smoothWeight : Spec.smoothWeight := by
  intro v W
  refine ⟨?_, ?_⟩
  · have hlog : ContDiffOn ℝ ∞ Real.log (Set.Ioi 0) :=
      Real.contDiffOn_log.mono (fun x hx => ne_of_gt hx)
    have hcast := Complex.ofRealCLM.contDiff.comp_contDiffOn hlog
    exact (Complex.contDiff_exp.comp_contDiffOn
      (contDiffOn_const.mul hcast)).mul W.property.1.contDiffOn
  · intro X n
    have hx := X.property
    have hn := qpos n
    have hlog := Real.log_div hn.ne' hx.ne'
    unfold weighted smoothTwist LocalUniformity.archimedeanTwist
    rw [← mul_assoc, ← Complex.exp_add, hlog, Complex.ofReal_sub]
    congr 2
    ring


private theorem rowColumn_zero {moduli S M} {hm : M.val ≤ principal 3}
    (hv : ValidExclusions moduli S) (ξ : Character M hm)
    (r e w n : NonzeroIdeal) (h : Integer) (hn : IsGood S n.val)
    (hbad : ¬ CoeffSpec.Coprime n w ∨ ¬ CoeffSpec.Coprime n (product r e)) :
    rowColumn ξ r (product e w) (normalizedGenerator e * h) n = 0 := by
  by_cases hr : CoeffSpec.Coprime n r
  · have hbad' : ¬ CoeffSpec.Coprime n (product e w) := by
      intro H
      rw [product_eq] at H
      obtain ⟨he,hw⟩ := (coprime_mul_right n e w).1 H
      have hg : CoeffSpec.Coprime n (product r e) := by
        rw [product_eq]
        exact (coprime_mul_right n r e).2 ⟨hr,he⟩
      exact hbad.elim (fun H => H hw) (fun H => H hg)
    have hnU : ¬ IsUnit (Ideal.Quotient.mk n.val (normalizedGenerator (product e w))) := by
      rw [quotient_unit_iff, (Eis.normalized_generator_spec _).1.1]
      exact hbad'
    have hz : sexticSymbol n (normalizedGenerator (product e w)) = 0 :=
      (SexticIdeals.good_symbol_nonunit moduli S n hv hn 1 _).2 hnU
    simp [rowColumn, symbol_mul (⟨hv,hn⟩ : CoeffSpec.Good moduli S n),
      symbol_fourth (⟨hv,hn⟩ : CoeffSpec.Good moduli S n), hz]
  · simp [rowColumn, hr]

private theorem column_product {moduli S M} {hm : M.val ≤ principal 3}
    (hv : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (ξ : Character M hm) (r e w n : NonzeroIdeal) (h : Integer)
    (hw : RowsSpec.GoodSquarefree S w) (hn : RowsSpec.GoodSquarefree S n)
    (hwn : CoeffSpec.Coprime n w) (hgn : CoeffSpec.Coprime n (product r e)) :
    column ξ e h (product w n) =
      column ξ e h w * rowColumn ξ r (product e w) (normalizedGenerator e * h) n := by
  have hr : CoeffSpec.Coprime n r := coprime_of_le hgn (by rw [product_val]; exact Ideal.mul_le_left)
  have ha := ZCoeff.a_mul moduli S w n (product w n) ⟨hv,hw.1⟩ ⟨hv,hn.1⟩
    hw.2 hn.2 (coprime_symm hwn) (product_val w n)
  have hd (j : ℤ) (u : Integer) :=
    Symbols.symbol_mul_denominator 6 j w n (product w n) u (product_val w n)
  have hχ := symbolChange (moduli := moduli) (S := S) n e w h ⟨hv,hn.1⟩
  simp only [column, rowColumn, ite_eq_left hr, ha, fixedValue_mul hv hM ξ hw.1 hn.1 (product_val w n),
    show sexticSymbol (product w n) h = sexticSymbol w h * sexticSymbol n h from hd 1 h, hd (-1)]
  rw [← hχ]
  ring

private theorem point_product (D : ℝ) (r e w n : NonzeroIdeal) :
    (idealNorm (product r e) : ℝ) * idealNorm (product w n) / D =
      point D r (product e w) n := by
  simp only [norm_product, point]
  ring

private theorem weighted_product (D : ℝ) (v : ℝ) (W : SexticEnergy.Spec.weightValue)
    (r e w n : NonzeroIdeal) :
    weighted v W ((idealNorm (product r e) : ℝ) * idealNorm (product w n) / D) (product w n) =
      LocalUniformity.archimedeanTwist v (idealNorm w) *
        weighted v W (point D r (product e w) n) n := by
  rw [point_product, weighted, show idealNorm (product w n) = idealNorm w * idealNorm n by
    rw [product_eq, idealNorm_mul], arch_mul v (ZCount.ideal_norm_pos w) (ZCount.ideal_norm_pos n)]
  simp only [weighted, mul_assoc]

private theorem regroup_summand {moduli S M} {hm : M.val ≤ principal 3}
    (hv : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (ξ : Character M hm) (D : PositiveScale) (W : SexticEnergy.Spec.weightValue)
    (s : SchwartzMap ℂ ℂ) (v : ℝ) (r e w n₁ n₂ : NonzeroIdeal) (h : Integer)
    (hw : RowsSpec.GoodSquarefree S w)
    (h₁ : RowsSpec.GoodSquarefree S n₁) (h₂ : RowsSpec.GoodSquarefree S n₂)
    (hw₁ : CoeffSpec.Coprime n₁ w) (hw₂ : CoeffSpec.Coprime n₂ w)
    (hg₁ : CoeffSpec.Coprime n₁ (product r e)) (hg₂ : CoeffSpec.Coprime n₂ (product r e)) :
    let g := product r e
    let b := product w n₁
    let c := product w n₂
    let f := product e w
    let k := normalizedGenerator e * h
    let x₁ := point D.val r f n₁
    let x₂ := point D.val r f n₂
    (idealMobius w : ℂ) *
      ((idealMobius e : ℂ) *
        (column ξ e h b * weighted v W ((idealNorm g : ℝ) * idealNorm b / D.val) b) *
        star (column ξ e h c * weighted v W ((idealNorm g : ℝ) * idealNorm c / D.val) c) *
        ((D.val / ((idealNorm e : ℝ) * Real.sqrt ((idealNorm b : ℝ) * idealNorm c)) : ℝ) : ℂ) *
        RadialSpec.profile (fourier s)
          (D.val * PairSpec.integralNorm h / ((idealNorm b : ℝ) * idealNorm c * idealNorm e))) =
    rowScalar ξ e w h *
      ((rowColumn ξ r f k n₁ * weighted v W x₁ n₁) *
        star (rowColumn ξ r f k n₂ * weighted v W x₂ n₂) *
          coupledKernel s D.val r k x₁ x₂) := by
  dsimp only
  obtain ⟨hs,ht⟩ := scales D r e w n₁ n₂ h
  rw [hs, ht, column_product hv hM ξ r e w n₁ h hw h₁ hw₁ hg₁,
    column_product hv hM ξ r e w n₂ h hw h₂ hw₂ hg₂,
    weighted_product, weighted_product]
  unfold rowScalar coupledKernel
  let A := column ξ e h w
  let B := LocalUniformity.archimedeanTwist v (idealNorm w)
  have ha : ((‖A‖ ^ 2 : ℝ) : ℂ) = A * star A := by
    change _ = A * (starRingEnd ℂ) A
    simpa only [Complex.ofReal_pow] using (Complex.mul_conj' A).symm
  have hb : B * star B = 1 := by
    rw [show B * star B = ((‖B‖ ^ 2 : ℝ) : ℂ) by
      change B * (starRingEnd ℂ) B = _
      simpa only [Complex.ofReal_pow] using Complex.mul_conj' B]
    simp [B, arch_norm]
  rw [ha]
  let x₁ := point D.val r (product e w) n₁
  let x₂ := point D.val r (product e w) n₂
  let U₁ := rowColumn ξ r (product e w) (normalizedGenerator e * h) n₁ * weighted v W x₁ n₁
  let U₂ := rowColumn ξ r (product e w) (normalizedGenerator e * h) n₂ * weighted v W x₂ n₂
  let K := coupledKernel s D.val r (normalizedGenerator e * h) x₁ x₂
  calc
    _ = ((idealMobius e : ℂ) * (idealMobius w : ℂ) * (A * star A) *
        (U₁ * star U₂ * K)) * (B * star B) := by
      simp only [A, B, U₁, U₂, x₁, x₂, K, coupledKernel, star_mul]
      ring
    _ = _ := by
      rw [hb, mul_one]
      rfl

private theorem point_window (D : ℝ) (r e w n : NonzeroIdeal) :
    point D r (product e w) n =
      (idealNorm (product r e) : ℝ) * idealNorm w * idealNorm n / D := by
  simp only [point, norm_product]
  ring

theorem regroup : Spec.regroup := by
  intro moduli S M hm hv hM ξ D W s v r e h g hg hh
  let T := 2 * D.val
  let A (b c : NonzeroIdeal) :=
    (idealMobius e : ℂ) *
      (column ξ e h b * weighted v W ((idealNorm g : ℝ) * idealNorm b / D.val) b) *
      star (column ξ e h c * weighted v W ((idealNorm g : ℝ) * idealNorm c / D.val) c) *
      ((D.val / ((idealNorm e : ℝ) * Real.sqrt ((idealNorm b : ℝ) * idealNorm c)) : ℝ) : ℂ) *
      RadialSpec.profile (fourier s)
        (D.val * PairSpec.integralNorm h / ((idealNorm b : ℝ) * idealNorm c * idealNorm e))
  change (∑ᶠ b : residualColumns S T g, ∑ᶠ c : residualColumns S T g,
    if CoeffSpec.Coprime b.val c.val then A b.val c.val else 0) = _
  rw [FirstPoissonDivisors.sum_commonColumns g A]
  apply finsum_congr
  intro w
  let f := product e w.val
  let k := normalizedGenerator e * h
  let z (n : NonzeroIdeal) := point D.val r f n
  let B (n : NonzeroIdeal) := rowColumn ξ r f k n * weighted v W (z n) n
  let L (n₁ n₂ : NonzeroIdeal) := B n₁ * star (B n₂) * coupledKernel s D.val r k (z n₁) (z n₂)
  let J (n₁ n₂ : NonzeroIdeal) :=
    if RowsSpec.GoodSquarefree S n₁ ∧ RowsSpec.GoodSquarefree S n₂ then L n₁ n₂ else 0
  let bad (n : NonzeroIdeal) := ¬ (1/2 : ℝ) ≤ (idealNorm g : ℝ) * idealNorm w.val * idealNorm n / D.val ∨
    ¬ CoeffSpec.Coprime n w.val ∨ ¬ CoeffSpec.Coprime n g
  have hBzero (n : NonzeroIdeal) (hn : RowsSpec.GoodSquarefree S n) (hb : bad n) : B n = 0 := by
    rcases hb with hsmall | hc
    · have hW : W.val (z n) = 0 := by
        by_contra hnz
        have hmW := W.property.2 hnz
        exact hsmall (by simpa only [z, f, point_window] using (show (1/2 : ℝ) ≤ z n from hmW.1))
      simp [B, weighted, hW]
    · simp only [B, f, k, rowColumn_zero hv ξ r e w.val n h hn.1 hc, zero_mul]
  have hJ₁ (a b : NonzeroIdeal) (ha : bad a) : J a b = 0 := by
    by_cases hp : RowsSpec.GoodSquarefree S a ∧ RowsSpec.GoodSquarefree S b
    · simp [J, L, hBzero a hp.1 ha]
    · simp [J, hp]
  have hJ₂ (a b : NonzeroIdeal) (hb : bad b) : J a b = 0 := by
    by_cases hp : RowsSpec.GoodSquarefree S a ∧ RowsSpec.GoodSquarefree S b
    · simp [J, L, hBzero b hp.2 hb]
    · simp [J, hp]
  let U := commonColumns S T g w.val
  let V := windowColumns S (1/2) 2 D.val g w.val
  have hx (x : U) := (FirstPoissonDivisors.mem_commonColumns hv w.property).mp x.property
  calc
    _ = rowScalar ξ e w.val h * (∑ᶠ a : U, ∑ᶠ b : U, J a.val b.val) := by
      simp only [mul_finsum]
      apply finsum_congr
      intro a
      apply finsum_congr
      intro b
      have hp (x : U) : commonColumnProduct x = product w.val x.val :=
        Subtype.ext (product_val _ _).symm
      rw [hp a, hp b, regroup_summand hv hM ξ D W s v r e w.val a.val b.val h
        w.property.1 (hx a).1 (hx b).1 (hx a).2.1 (hx b).2.1 (hx a).2.2.1 (hx b).2.2.1]
      have hp' : RowsSpec.GoodSquarefree S a.val ∧ RowsSpec.GoodSquarefree S b.val :=
        ⟨(hx a).1, (hx b).1⟩
      simp only [J, ite_eq_left hp', L, B, z, f, k]
    _ = rowScalar ξ e w.val h * (∑ᶠ a : V, ∑ᶠ b : U, J a.val b.val) := by
      congr 1
      exact FirstPoissonDivisors.sum_windowColumns hv D.property w.property
        (fun a => ∑ᶠ b : U, J a b.val) (fun a ha => by simp [hJ₁ a _ ha])
    _ = rowScalar ξ e w.val h * (∑ᶠ a : V, ∑ᶠ b : V, J a.val b.val) := by
      congr 1
      apply finsum_congr
      intro a
      exact FirstPoissonDivisors.sum_windowColumns hv D.property w.property (J a.val) (hJ₂ a.val)
    _ = _ := by
      congr 1
      apply finsum_congr
      intro a
      apply finsum_congr
      intro b
      exact ite_eq_left ⟨a.property.1,b.property.1⟩


private theorem exchangeTerm_expansion {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (c : Character M hm → ℂ)
    (D : PositiveScale) (W : SexticEnergy.Spec.weightValue) (s : SchwartzMap ℂ ℂ)
    (v : ℝ) (g e b d : NonzeroIdeal) (h : Integer)
    (hc : let vb : PrimaryResidues M hm := Classical.epsilon (Represents b)
          let vd : PrimaryResidues M hm := Classical.epsilon (Represents d)
          characterSequence ψ (idealNorm b) * star (characterSequence ψ (idealNorm d)) *
              PairSpec.phaseAt (SexticExchange.Spec.exclusions ψ) (vd / vb) =
            ∑ᶠ ξ, c ξ * (RowsSpec.fixedValue ξ b * star (RowsSpec.fixedValue ξ d))) :
    exchangeTerm ψ v W D M hm s g e b d h = ∑ᶠ ξ, c ξ * characterTerm ξ D W s v g e b d h := by
  let K :=
    (idealMobius e : ℂ) * CoeffSpec.aValue b * star (CoeffSpec.aValue d) *
      weighted v W ((idealNorm g : ℝ) * idealNorm b / D.val) b *
      star (weighted v W ((idealNorm g : ℝ) * idealNorm d / D.val) d) *
      PairSpec.pairing b d (-1) (normalizedGenerator e) *
      (((D.val / ((idealNorm e : ℝ) * Real.sqrt ((idealNorm b : ℝ) * idealNorm d)) : ℝ) : ℂ)) *
      SexticExchange.Spec.dualFrequency s D b d e h
  calc
    _ = (characterSequence ψ (idealNorm b) * star (characterSequence ψ (idealNorm d)) *
          PairSpec.phaseAt (SexticExchange.Spec.exclusions ψ)
            ((Classical.epsilon (Represents d) : PrimaryResidues M hm) /
                Classical.epsilon (Represents b))) * K := by
      simp only [exchangeTerm, K, SexticExchange.Spec.columnWeight, SexticExchange.Spec.twist,
        weighted, star_mul, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_natCast]
      ring
    _ = _ := by
      rw [hc, finsum_mul]
      apply finsum_congr
      intro ξ
      have hs (n : NonzeroIdeal) : residueSymbolPower 6 n 1 h = sexticSymbol n h := rfl
      simp only [K, characterTerm, column, PairSpec.pairing, SexticExchange.Spec.dualFrequency,
        hs, star_mul]
      ring

theorem exchangeRegroup : Spec.exchangeRegroup := by
  intro q _ ψ hψ M hm S hM
  have hv : ValidExclusions (SexticExchange.Spec.moduli ψ) S :=
    SexticNormCharacter.valid_exclusions ψ
  obtain ⟨c,hc,hphase⟩ := phaseExpansion ψ hψ (hm := hm) hM
  refine ⟨c,hc,?_⟩
  intro D W s v r e h g hg hh
  let X := residualColumns S (2 * D.val) g
  have hRep := ZFixed.representatives (SexticExchange.Spec.moduli ψ) S M hm hv hM
  let : Finite (PrimaryResidues M hm) := hRep.1
  let : Finite (Character M hm) :=
    (AddChar.linearIndependent (Additive (PrimaryResidues M hm)) ℂ).finite
  let : Fintype X := (FirstPoissonDivisors.residualColumns_finite S (2 * D.val) g).fintype
  let : Fintype (Character M hm) := Fintype.ofFinite _
  let J (ξ : Character M hm) (b d : X) :=
    if CoeffSpec.Coprime b.val d.val then characterTerm ξ D W s v g e b.val d.val h else 0
  calc
    _ = ∑ᶠ b : X, ∑ᶠ d : X, ∑ᶠ ξ, c ξ * J ξ b d := by
      apply finsum_congr
      intro b
      apply finsum_congr
      intro d
      by_cases hbd : CoeffSpec.Coprime b.val d.val
      · have hb := b.property.1.1
        have hd := d.property.1.1
        have hbc := hphase b.val d.val hb hd _ _
          (Classical.epsilon_spec (hRep.2.1 _ hb)) (Classical.epsilon_spec (hRep.2.1 _ hd))
        simpa only [ite_eq_left hbd, J] using
          exchangeTerm_expansion ψ c D W s v g e b.val d.val h hbc
      · simp [hbd, J]
    _ = ∑ᶠ ξ, c ξ * (∑ᶠ b : X, ∑ᶠ d : X, J ξ b d) := by
      simp only [finsum_eq_sum_of_fintype, Finset.mul_sum]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset X))
        (t := (Finset.univ : Finset (Character M hm)))]
    _ = _ := by
      apply finsum_congr
      intro ξ
      rw [← regroup hv hM ξ D W s v r e h hg hh]

/-- The new column is the unnormalized local row coefficient, with the
remaining exclusion at `r`. -/
theorem rowColumn_eq_psi {moduli S} (data : ResidueData moduli S) (ξ : ResidueCharacter data)
    (r f : SquarefreeGoodIdeal S) (k : NonzeroElement) (n : SquarefreeGoodIdeal S) :
    rowColumn ξ r.val.val f.val.val k.val n.val.val =
      if CoeffSpec.Coprime n.val.val r.val.val then
        CoeffSpec.aValue n.val.val * SexticRows.Spec.psiValue data ξ k f.val n.val
      else 0 := by
  simp only [rowColumn, SexticRows.Spec.psiValue, RowsSpec.fixedValue, mul_assoc]

theorem point_eq_div (D : ℝ) (r f n : NonzeroIdeal) :
    point D r f n = (idealNorm n : ℝ) / (D / ((idealNorm r : ℝ) * idealNorm f)) := by
  rw [point, div_div_eq_mul_div, mul_assoc]

theorem prefactor_le (r : NonzeroIdeal) (x y R : ℝ) (band : CompactRatios)
    (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) (hr : (idealNorm r : ℝ) ≤ band.upper * R) :
    (idealNorm r : ℝ) / Real.sqrt (x * y) ≤ 2 * band.upper * R := by
  have hp : (1/2 : ℝ)^2 ≤ x * y :=
    by simpa only [pow_two] using mul_le_mul hx hy (by norm_num : (0 : ℝ) ≤ 1/2) (by linarith : 0 ≤ x)
  have hs : (1/2 : ℝ) ≤ Real.sqrt (x * y) := by
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1/2)] using Real.sqrt_le_sqrt hp
  calc
    _ ≤ (idealNorm r : ℝ) / (1/2) := div_le_div_of_nonneg_left (qpos r).le (by norm_num) hs
    _ ≤ _ := by linarith

end
end OrdinaryV89.SexticRegroup
