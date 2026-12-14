import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubeZ
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Rows
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CompletedSquare
namespace LocalUniformity.Eisenstein.CubeZ

open Classical CompletedSpec CubeZSpec RowsSpec
open scoped BigOperators ContDiff Topology

noncomputable section

open private q_one_le row_finite outer_finite column_finite finiteSum_eq
  uniformNorm_bound addChar_fixed_norm symbol_mul_and_norm fixedValue_mul
  prodIdeal prodIdeal_norm prodIdeal_left_injective exists_prod_of_le divisors mem_divisors
  divisors_card divisor_norm_le mobius_norm from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Rows
open private idealFinset mem_idealFinset idealFinset_linear_bound idealFinset_sum from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
open private good_of_le angular_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff

private theorem q_pos (b : NonzeroIdeal) : 0 < q b :=
  zero_lt_one.trans_le (q_one_le b)

private theorem q_cube_ge (b : NonzeroIdeal) : q b ≤ q b ^ 3 := by
  have h : 1 ≤ q b := q_one_le b
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (q b)), sq_nonneg (q b - 1)]

private theorem scaled_val (X : PositiveScale) (b : NonzeroIdeal) :
    (scaled X b).val = X.val / q b ^ 3 := by
  change X.val / max 1 (q b ^ 3) = _
  rw [max_eq_right ((q_one_le b).trans (q_cube_ge b))]

private theorem test_zero {I : CompactRatios} (V : Test I) {x : ℝ}
    (hx : I.upper < x) : V.val x = 0 :=
  by_contra fun hn => hx.not_ge (V.property.2 hn).2

private def columnTerm {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
    (k : NonzeroElement) (f : GoodIdeal S) {I : CompactRatios} (V : Test I)
    (X : PositiveScale) (n : SquarefreeGoodIdeal S) : ℂ :=
  CoeffSpec.aValue n.val.val * psiValue D ξ k f n.val *
    V.val (q n.val.val / X.val) / (Real.sqrt (q n.val.val) : ℂ)

private theorem columnTerm_zero {moduli S} (D : ResidueData moduli S)
    (ξ : ResidueCharacter D) (k : NonzeroElement) (f : GoodIdeal S)
    {I : CompactRatios} (V : Test I) (X : PositiveScale) (n : SquarefreeGoodIdeal S)
    (hn : I.upper * X.val < q n.val.val) : columnTerm D ξ k f V X n = 0 := by
  simp [columnTerm, test_zero V ((lt_div_iff₀ X.property).mpr hn)]

private def columnsEquiv (S : Set (Ideal Integer)) (Y : ℝ) :
    {n : SquarefreeGoodIdeal S // q n.val.val ≤ Y} ≃ columnIndices S Y (fun _ => True) where
  toFun n := ⟨n.val.val.val, ⟨n.val.val.property, n.val.property⟩, n.property, trivial⟩
  invFun n := ⟨⟨⟨n.val, n.property.1.1⟩, n.property.1.2⟩, n.property.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def rowsEquiv (H : ℝ) : CompletedSquareSpec.Rows H ≃ rowIndices H where
  toFun k := ⟨k.val.val, by
    refine ⟨?_, k.property⟩
    change 0 < ‖embedding k.val.val‖ ^ 2
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ((map_ne_zero_iff _ embedding_injective).2 k.val.property))⟩
  invFun k := ⟨⟨k.val, by
    intro hz
    have hp := k.property.1
    change 0 < ‖embedding k.val‖ ^ 2 at hp
    simp [hz] at hp⟩, k.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem normRange_finite {α : Type*} {val : α → NonzeroIdeal}
    (hv : Function.Injective val) (Y : ℝ) : Set.Finite {x | q (val x) ≤ Y} :=
  (ZCount.ideals_up_to_finite Y).preimage hv.injOn

private theorem columnTerm_finite {moduli S} (D : ResidueData moduli S)
    (ξ : ResidueCharacter D) (k : NonzeroElement) (f : GoodIdeal S)
    {I : CompactRatios} (V : Test I) (X : PositiveScale) :
    (Function.support (columnTerm D ξ k f V X)).Finite :=
  (normRange_finite (val := fun n : SquarefreeGoodIdeal S => n.val.val)
    (Subtype.val_injective.comp Subtype.val_injective) (I.upper * X.val)).subset
      fun n hn => le_of_not_gt (fun h => hn (columnTerm_zero D ξ k f V X n h))

private theorem restrict_finsum {α β : Type*} [AddCommMonoid β] (g : α → β)
    {s : Set α} (hs : s.Finite) (hg : Function.support g ⊆ s) :
    (∑ᶠ a, g a) = ∑ᶠ a : s, g a.val := by
  rw [finiteSum_eq hs, finsum_eq_sum_of_support_subset _]
  rwa [hs.coe_toFinset]

private theorem p_eq_row {moduli S} (D : ResidueData moduli S)
    (ξ : ResidueCharacter D) (k : NonzeroElement) (f : GoodIdeal S)
    {I : CompactRatios} (W : ℝ → ℂ) (V : Test I) (hV : V.val = weightedTest W)
    (X : PositiveScale) :
    pValue D ξ k f V X =
      rowSum S ξ W I.upper X.val (fun _ => True) f.val k.val / (Real.sqrt X.val : ℂ) := by
  change (∑' n, columnTerm D ξ k f V X n) = _
  rw [tsum_eq_finsum (columnTerm_finite D ξ k f V X),
    restrict_finsum _ (normRange_finite
      (Subtype.val_injective.comp Subtype.val_injective) (I.upper * X.val))
      (fun n hn => le_of_not_gt fun h => hn (columnTerm_zero D ξ k f V X n h))]
  unfold rowSum
  rw [div_eq_mul_inv, finsum_mul]
  refine finsum_eq_of_bijective _ (columnsEquiv S (I.upper * X.val)).bijective ?_
  intro n
  have hX : (Real.sqrt X.val : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 X.property).ne'
  have hn : (Real.sqrt (q n.val.val.val) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (q_pos _)).ne'
  change CoeffSpec.aValue n.val.val.val * psiValue D ξ k f n.val.val *
    V.val (q n.val.val.val / X.val) / _ =
    CoeffSpec.aValue n.val.val.val * fixedValue ξ n.val.val.val *
      sexticSymbol n.val.val.val (k.val * normalizedGenerator f.val ^ 4) *
      W (q n.val.val.val / X.val) * _
  rw [hV, weightedTest, Real.sqrt_div (q_pos n.val.val.val).le,
    Complex.ofReal_div]
  unfold psiValue fixedValue
  field_simp

theorem energyIdentity_conditional : energyIdentityStatement := by
  intro moduli S D ξ I W V hV H F X hF
  unfold energyValue energyWithColumns normalizedMass
  simp_rw [p_eq_row D ξ _ _ W V hV X, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg X.val), div_pow, Real.sq_sqrt X.property.le]
  simp_rw [div_eq_mul_inv, ← finsum_mul]
  have he (f : outerIndices S F) :
      (∑ᶠ k : CompletedSquareSpec.Rows H,
        ‖rowSum S ξ W I.upper X.val (fun _ => True) f.val k.val.val‖ ^ 2) =
      ∑ᶠ k : rowIndices H, ‖rowSum S ξ W I.upper X.val (fun _ => True) f.val k.val‖ ^ 2 :=
    finsum_comp_equiv (rowsEquiv H) (f := fun k =>
      ‖rowSum S ξ W I.upper X.val (fun _ => True) f.val k.val‖ ^ 2)
  simp_rw [he]
  ring

private theorem p_zero {moduli S} (D : ResidueData moduli S)
    (ξ : ResidueCharacter D) (k : NonzeroElement) (f : GoodIdeal S)
    {I : CompactRatios} (V : Test I) (X : PositiveScale) (h : I.upper * X.val < 1) :
    pValue D ξ k f V X = 0 := by
  change (∑' n, columnTerm D ξ k f V X n) = _
  simp_rw [columnTerm_zero D ξ k f V X _ (h.trans_le (q_one_le _)), tsum_zero]

private theorem p_scaled_zero {moduli S} (D : ResidueData moduli S)
    (ξ : ResidueCharacter D) (k : NonzeroElement) (f : GoodIdeal S)
    {I : CompactRatios} (V : Test I) (X : PositiveScale) (b : NonzeroIdeal)
    (h : I.upper * X.val < q b ^ 3) :
    pValue D ξ k f V (scaled X b) = 0 := by
  apply p_zero
  rw [scaled_val, ← mul_div_assoc, div_lt_one (pow_pos (q_pos b) _)]
  exact h

private def completedTerm {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
    (k : NonzeroElement) (f : GoodIdeal S) {I : CompactRatios} (V : Test I)
    (X : PositiveScale) (p : GoodIdeal S × SquarefreeGoodIdeal S) : ℂ :=
  coefficientValue D ξ k f p.2 p.1 *
    V.val (q p.2.val.val * q p.1.val ^ 3 / X.val) /
      ((Real.sqrt (q p.2.val.val) * q p.1.val : ℝ) : ℂ)

private theorem completedTerm_finite {moduli S} (D : ResidueData moduli S)
    (ξ : ResidueCharacter D) (k : NonzeroElement) (f : GoodIdeal S)
    {I : CompactRatios} (V : Test I) (X : PositiveScale) :
    (Function.support (completedTerm D ξ k f V X)).Finite := by
  apply ((normRange_finite (val := fun b : GoodIdeal S => b.val)
    Subtype.val_injective (I.upper * X.val)).prod
    (normRange_finite (val := fun n : SquarefreeGoodIdeal S => n.val.val)
      (Subtype.val_injective.comp Subtype.val_injective) (I.upper * X.val))).subset
  rintro ⟨b,n⟩ hp
  have h : q n.val.val * q b.val ^ 3 ≤ I.upper * X.val := by
    by_contra! hh
    exact hp (by simp [completedTerm, test_zero V ((lt_div_iff₀ X.property).mpr hh)])
  have hb : 1 ≤ q b.val ^ 3 := (q_one_le b.val).trans (q_cube_ge b.val)
  exact ⟨(q_cube_ge b.val).trans
    ((le_mul_of_one_le_left (by positivity) (q_one_le n.val.val)).trans h),
    (le_mul_of_one_le_right (q_pos n.val.val).le hb).trans h⟩

theorem expansion_conditional : expansionStatement := by
  intro moduli S D ξ k f I V X
  have he : tValue D ξ k f V X = ∑' p, completedTerm D ξ k f V X p := by
    unfold tValue
    exact (Equiv.prodComm (SquarefreeGoodIdeal S) (GoodIdeal S)).tsum_eq (completedTerm D ξ k f V X)
  rw [he, tsum_eq_finsum (completedTerm_finite D ξ k f V X),
    finsum_curry _ (completedTerm_finite D ξ k f V X)]
  apply finsum_congr
  intro b
  change _ = _ * ∑' n, columnTerm D ξ k f V (scaled X b.val) n
  rw [tsum_eq_finsum (columnTerm_finite D ξ k f V (scaled X b.val)), mul_finsum]
  apply finsum_congr
  intro n
  rw [completedTerm, columnTerm, scaled_val, div_div_eq_mul_div]
  unfold coefficientValue cubeWeight
  push_cast
  ring

private def goodProd {moduli S} (D : ResidueData moduli S) (b c : GoodIdeal S) :
    GoodIdeal S :=
  ⟨prodIdeal b.val c.val, by
    intro P hP hmem
    have h : (b.val.val * c.val.val) ≤ P := hmem
    exact ((D.valid.2.2.1 P hP).2.mul_le.mp h).elim (b.property P hP) (c.property P hP)⟩

private theorem goodProd_q {moduli S} (D : ResidueData moduli S) (b c : GoodIdeal S) :
    q (goodProd D b c).val = q b.val * q c.val :=
  prodIdeal_norm b.val c.val

private theorem weight_mul {moduli S} (D : ResidueData moduli S)
    (ξ : ResidueCharacter D) (k : NonzeroElement) (f b c : GoodIdeal S) :
    cubeWeight D ξ k f (goodProd D b c) =
      cubeWeight D ξ k f b * cubeWeight D ξ k f c := by
  have hpsi (j : GoodIdeal S) :
      psiValue D ξ k f j = fixedValue ξ j.val *
        sexticSymbol j.val (k.val * normalizedGenerator f.val ^ 4) := rfl
  have hm := fixedValue_mul ZFixed.representatives D.valid D.admissible ξ b.property
    c.property (goodProd D b c).property
  have hs := Symbols.symbol_mul_denominator 6 1 b.val c.val (goodProd D b c).val
    (k.val * normalizedGenerator f.val ^ 4) rfl
  have hg := Eis.normalized_generator_mul b.val c.val (goodProd D b c).val rfl
  unfold cubeWeight
  simp only [hpsi]
  change fixedValue ξ (goodProd D b c).val = _ at hm
  rw [hm, hg, map_mul, angular_mul, star_mul]
  change sexticSymbol (goodProd D b c).val _ = sexticSymbol b.val _ * sexticSymbol c.val _ at hs
  rw [hs]
  ring

private theorem scale_prod {moduli S} (D : ResidueData moduli S)
    (X : PositiveScale) (b c : GoodIdeal S) :
    scaled (scaled X b.val) c.val = scaled X (goodProd D b c).val := by
  apply Subtype.ext
  simp only [scaled_val, goodProd_q, mul_pow, div_div]

private theorem q_le_prod_left {moduli S} (D : ResidueData moduli S)
    (b c : GoodIdeal S) : q b.val ≤ q (goodProd D b c).val := by
  rw [goodProd_q]
  exact le_mul_of_one_le_right (q_pos _).le (q_one_le _)

private theorem q_le_prod_right {moduli S} (D : ResidueData moduli S)
    (b c : GoodIdeal S) : q c.val ≤ q (goodProd D b c).val := by
  rw [goodProd_q]
  exact le_mul_of_one_le_left (q_pos _).le (q_one_le _)

private theorem good_of_divisor {moduli S} (D : ResidueData moduli S)
    (r : GoodIdeal S) (a : NonzeroIdeal) (h : r.val.val ≤ a.val) : IsGood S a.val :=
  (good_of_le (show CoeffSpec.Good moduli S r.val from ⟨D.valid, r.property⟩) h).2

private def divisorFiberEquiv {moduli S} (D : ResidueData moduli S) (r : GoodIdeal S) :
    {p : GoodIdeal S × GoodIdeal S // goodProd D p.1 p.2 = r} ≃
      {b : NonzeroIdeal // r.val.val ≤ b.val} :=
  Equiv.ofBijective (fun p => ⟨p.val.1.val, by
    exact (congrArg (fun a : GoodIdeal S => a.val.val) p.property).ge.trans Ideal.mul_le_left⟩) (by
    constructor
    · intro p p' he
      have hb : p.val.1 = p'.val.1 := by
        apply Subtype.ext
        exact congrArg (fun b : {b : NonzeroIdeal // r.val.val ≤ b.val} => b.val) he
      have hc : p.val.2 = p'.val.2 := Subtype.ext (prodIdeal_left_injective p.val.1.val (by
        change (goodProd D p.val.1 p.val.2).val = (goodProd D p.val.1 p'.val.2).val
        rw [p.property, hb, p'.property]))
      exact Subtype.ext (Prod.ext hb hc)
    · intro b
      obtain ⟨c, hc⟩ := exists_prod_of_le b.property
      let a : GoodIdeal S := ⟨b.val, good_of_divisor D r b.val b.property⟩
      let c' : GoodIdeal S := ⟨c, good_of_divisor D r c (by
        exact (congrArg Subtype.val hc).ge.trans Ideal.mul_le_right)⟩
      exact ⟨⟨(a,c'), Subtype.ext hc⟩, rfl⟩)

private theorem divisor_finite (r : NonzeroIdeal) : Set.Finite {b : NonzeroIdeal | r.val ≤ b.val} := by
  exact (divisors r).finite_toSet.subset fun _ h => mem_divisors.mpr h

private theorem finite_fiberwise {α β : Type*} (g : α → β) (A : α → ℂ)
    (ha : (Function.support A).Finite) :
    (∑ᶠ a, A a) = ∑ᶠ b, ∑ᶠ a : {a // g a = b}, A a.val := by
  have hA := (summable_of_hasFiniteSupport (L := SummationFilter.unconditional α) ha).hasSum.tsum_fiberwise g
  have hi (b : β) : (Function.support (fun a : {a // g a = b} => A a.val)).Finite :=
    ha.preimage Subtype.val_injective.injOn
  have hB : (Function.support (fun b => ∑ᶠ a : {a // g a = b}, A a.val)).Finite := by
    apply (ha.image g).subset
    intro b hb
    by_contra hn
    apply hb
    apply finsum_eq_zero_of_forall_eq_zero
    intro a
    by_contra hne
    exact hn ⟨a.val, hne, a.property⟩
  calc
    _ = ∑' a, A a := (tsum_eq_finsum ha).symm
    _ = ∑' b : β, ∑' a : {a // g a = b}, A a.val := hA.tsum_eq.symm
    _ = ∑' b : β, ∑ᶠ a : {a // g a = b}, A a.val :=
      tsum_congr fun b => tsum_eq_finsum (hi b)
    _ = _ := tsum_eq_finsum hB

private def inverseCoefficient (r : NonzeroIdeal) (includeDivisor : NonzeroIdeal → Prop) : ℂ :=
  ∑ᶠ b : {b : NonzeroIdeal // r.val ≤ b.val}, if includeDivisor b.val then (idealMobius b.val : ℂ) else 0

private theorem inverse_expand {moduli S} (D : ResidueData moduli S)
    (ξ : ResidueCharacter D) (k : NonzeroElement) (f : GoodIdeal S)
    {I : CompactRatios} (V : Test I) (X : PositiveScale) (includeDivisor : NonzeroIdeal → Prop) :
    (∑ᶠ b : GoodIdeal S, (if includeDivisor b.val then (idealMobius b.val : ℂ) else 0) *
      cubeWeight D ξ k f b / (q b.val : ℂ) * tValue D ξ k f V (scaled X b.val)) =
    ∑ᶠ r : GoodIdeal S, inverseCoefficient r.val includeDivisor *
      cubeWeight D ξ k f r / (q r.val : ℂ) * pValue D ξ k f V (scaled X r.val) := by
  let g := fun p : GoodIdeal S × GoodIdeal S => goodProd D p.1 p.2
  let A := fun (p : GoodIdeal S × GoodIdeal S) =>
    (if includeDivisor p.1.val then (idealMobius p.1.val : ℂ) else 0) *
      (cubeWeight D ξ k f (g p) / (q (g p).val : ℂ) * pValue D ξ k f V (scaled X (g p).val))
  have ha : (Function.support A).Finite := by
    let R := {b : GoodIdeal S | q b.val ≤ I.upper * X.val}
    have hR : R.Finite := normRange_finite Subtype.val_injective _
    apply (hR.prod hR).subset
    intro p hp
    have hr : q (g p).val ^ 3 ≤ I.upper * X.val := le_of_not_gt fun hn => hp (by
      dsimp [A]
      rw [p_scaled_zero D ξ k f V X (g p).val hn, mul_zero, mul_zero])
    have hq := (q_cube_ge (g p).val).trans hr
    exact ⟨(q_le_prod_left D p.1 p.2).trans hq, (q_le_prod_right D p.1 p.2).trans hq⟩
  calc
    _ = ∑ᶠ p, A p := by
      rw [finsum_curry A ha]
      apply finsum_congr
      intro b
      rw [expansion_conditional D ξ k f V (scaled X b.val), mul_finsum]
      apply finsum_congr
      intro c
      dsimp [A, g]
      rw [weight_mul, goodProd_q, scale_prod D]
      push_cast
      ring
    _ = _ := by
      rw [finite_fiberwise g A ha]
      apply finsum_congr
      intro r
      have he :
          (∑ᶠ a : {p : GoodIdeal S × GoodIdeal S // g p = r}, A a.val) =
          ∑ᶠ b : {b : NonzeroIdeal // r.val.val ≤ b.val},
            (if includeDivisor b.val then (idealMobius b.val : ℂ) else 0) *
              (cubeWeight D ξ k f r / (q r.val : ℂ) * pValue D ξ k f V (scaled X r.val)) := by
        refine finsum_eq_of_bijective _ (divisorFiberEquiv D r).bijective ?_
        intro a
        have ha' : g a.val = r := a.property
        change _ * (cubeWeight D ξ k f (g a.val) / _ * _) = _
        rw [ha']
        rfl
      rw [he, ← finsum_mul]
      unfold inverseCoefficient
      ring

private def goodUnit {moduli S} (D : ResidueData moduli S) : GoodIdeal S :=
  ⟨⟨⊤, top_ne_bot⟩, fun P hP h => (D.valid.2.2.1 P hP).2.ne_top (top_le_iff.mp h)⟩

private theorem generator_unit {moduli S} (D : ResidueData moduli S) :
    normalizedGenerator (goodUnit D).val = 1 := by
  symm
  apply (Eis.normalized_generator_spec _).2
  refine ⟨?_, 0, 1, ?_, by simp⟩
  · simp [principal, goodUnit]
  · simp [IsPrimary]

private theorem q_unit {moduli S} (D : ResidueData moduli S) : q (goodUnit D).val = 1 := by
  unfold q idealNorm
  change (Nat.card (Integer ⧸ (⊤ : Ideal Integer)) : ℝ) = 1
  letI : Unique (Integer ⧸ (⊤ : Ideal Integer)) := ⟨⟨0⟩, fun x => Subsingleton.elim _ _⟩
  simp

private theorem weight_unit {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
    (k : NonzeroElement) (f : GoodIdeal S) : cubeWeight D ξ k f (goodUnit D) = 1 := by
  have hr : FixedSpec.Represents (h := D.three_dvd) (goodUnit D).val 1 := by
    unfold FixedSpec.Represents
    simp [generator_unit]
  have hu : Classical.epsilon (FixedSpec.Represents (h := D.three_dvd) (goodUnit D).val) = 1 := by
    apply Subtype.ext
    apply Units.ext
    exact (Classical.epsilon_spec ⟨1, hr⟩).symm.trans hr
  have hs : sexticSymbol (goodUnit D).val (k.val * normalizedGenerator f.val ^ 4) = 1 :=
    Symbols.symbol_unit_denominator 6 _ 1 _ rfl
  unfold cubeWeight psiValue
  simp [generator_unit, hu, hs, angular, show Additive.ofMul
    (1 : FixedSpec.PrimaryResidues D.modulus D.three_dvd) = 0 from rfl]

private theorem completed_unit_term {moduli S} (D : ResidueData moduli S)
    (ξ : ResidueCharacter D) (k : NonzeroElement) (f : GoodIdeal S)
    {I : CompactRatios} (V : Test I) (X : PositiveScale) (n : SquarefreeGoodIdeal S) :
    completedTerm D ξ k f V X (goodUnit D, n) = columnTerm D ξ k f V X n := by
  change _ = _
  have hw := weight_unit D ξ k f
  unfold cubeWeight at hw
  unfold completedTerm columnTerm coefficientValue
  simp only [q_unit, one_pow, mul_one]
  rw [show CoeffSpec.aValue n.val.val *
        star (angular (embedding (normalizedGenerator (goodUnit D).val))) ^ 3 *
        psiValue D ξ k f n.val * psiValue D ξ k f (goodUnit D) ^ 3 =
      CoeffSpec.aValue n.val.val * psiValue D ξ k f n.val *
        (star (angular (embedding (normalizedGenerator (goodUnit D).val))) ^ 3 *
          psiValue D ξ k f (goodUnit D) ^ 3) by ring, hw, mul_one]

private theorem mobius_sum {moduli S} (D : ResidueData moduli S) (r : GoodIdeal S) :
    inverseCoefficient r.val (fun _ => True) = if r = goodUnit D then 1 else 0 := by
  have h := Eis.mobius_divisor_sum r.val
  have hf := divisor_finite r.val
  have hsub : Function.support (fun b : NonzeroIdeal =>
      if r.val.val ≤ b.val then idealMobius b else 0) ⊆ {b | r.val.val ≤ b.val} := by
    intro b hb
    by_contra! hh
    exact hb (if_neg hh)
  rw [restrict_finsum _ hf hsub] at h
  letI : Fintype {b : NonzeroIdeal // r.val.val ≤ b.val} := hf.fintype
  change (∑ᶠ b : {b : NonzeroIdeal // r.val.val ≤ b.val},
      if r.val.val ≤ b.val then idealMobius b.val else 0) = _ at h
  rw [finsum_eq_sum_of_fintype] at h
  have h' : (∑ b : {b : NonzeroIdeal // r.val.val ≤ b.val}, idealMobius b.val) =
      if r.val.val = ⊤ then 1 else 0 := by
    rw [← h]
    exact Finset.sum_congr rfl fun b _ => (ite_eq_left b.property).symm
  have he : r = goodUnit D ↔ r.val.val = ⊤ :=
    ⟨fun h => congrArg (fun b : GoodIdeal S => b.val.val) h, fun h => Subtype.ext (Subtype.ext h)⟩
  unfold inverseCoefficient
  rw [if_congr he rfl rfl, finsum_eq_sum_of_fintype]
  simp only [if_true]
  exact_mod_cast h'

theorem inversion_conditional : inversionStatement := by
  intro moduli S D ξ k f I V X
  have he := inverse_expand D ξ k f V X (fun _ => True)
  simp only [ite_true, mobius_sum D] at he
  rw [he, finsum_eq_single _ (goodUnit D)]
  · have hx : scaled X (goodUnit D).val = X := by
      apply Subtype.ext
      simp [scaled_val, q_unit]
    simp [q_unit, weight_unit, hx]
  · intro b hb
    simp [hb]

private theorem weightedTest_eventually_zero {I : CompactRatios} {W : ℝ → ℂ}
    (hW : smoothSupported I W) {x : ℝ} (hx : x ∉ Set.Icc I.lower I.upper) :
    weightedTest W =ᶠ[𝓝 x] (0 : ℝ → ℂ) := by
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
  have hz : W y = 0 := by
    by_contra hn
    exact hy (hW.2 hn)
  simp [weightedTest, hz]

private theorem sqrt_complex_smooth {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ (fun y : ℝ => (Real.sqrt y : ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x (Real.contDiffAt_sqrt hx.ne')

private theorem weighted_smooth {I : CompactRatios} {W : ℝ → ℂ}
    (hW : smoothSupported I W) : smoothSupported I (weightedTest W) := by
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Set.Icc I.lower I.upper
    · exact (sqrt_complex_smooth (I.lower_pos.trans_le hx.1)).mul hW.1.contDiffAt
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (weightedTest_eventually_zero hW hx)
  · intro x hx
    by_contra hn
    exact hx (Filter.EventuallyEq.eq_of_nhds (weightedTest_eventually_zero hW hn))

private theorem weighted_jets (I : CompactRatios) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℝ → ℂ, smoothSupported I W →
      ∀ K : ℝ, 0 ≤ K → jetBound W K → jetBound (weightedTest W) (C * K) := by
  let A := fun y : ℝ => (Real.sqrt y : ℂ)
  let U := Set.Ioi (0 : ℝ)
  have hs : ContDiffOn ℝ ∞ A U :=
    fun x hx => (sqrt_complex_smooth hx).contDiffWithinAt
  have hd : UniqueDiffOn ℝ U := isOpen_Ioi.uniqueDiffOn
  have hIU : Set.Icc I.lower I.upper ⊆ U := fun _ hx => I.lower_pos.trans_le hx.1
  have hj (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Set.Icc I.lower I.upper, ‖iteratedDeriv j A x‖ ≤ C := by
    have hc := (hs.continuousOn_iteratedDerivWithin (m := j) (by simp) hd).norm.mono hIU
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hc
    refine ⟨max 0 C, le_max_left _ _, fun x hx => ?_⟩
    have hdiff : ContDiffAt ℝ (j : WithTop ℕ∞) A x :=
      (sqrt_complex_smooth (hIU hx)).of_le (by simp)
    rw [← iteratedDerivWithin_eq_iteratedDeriv hd hdiff (hIU hx)]
    exact (hC ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  choose B hB0 hB using hj
  let M := 1 + ∑ j ∈ Finset.range 41, B j
  have hM : 0 < M := by
    dsimp [M]
    exact lt_add_of_pos_of_le zero_lt_one (Finset.sum_nonneg fun i _ => hB0 i)
  have hBM (j : ℕ) (hj : j ≤ 40) : B j ≤ M := by
    have h := Finset.single_le_sum (f := B) (fun i _ => hB0 i)
      (Finset.mem_range.mpr (show j < 41 by omega))
    dsimp [M]
    linarith
  refine ⟨41 * 2^40 * M, by positivity, ?_⟩
  intro W hW K hK hWK j hj x
  by_cases hx : x ∈ Set.Icc I.lower I.upper
  · have ha : ContDiffAt ℝ (j : WithTop ℕ∞) A x :=
      (sqrt_complex_smooth (hIU hx)).of_le (by simp)
    have hw : ContDiffAt ℝ (j : WithTop ℕ∞) W x :=
      hW.1.contDiffAt.of_le (by simp)
    change ‖iteratedDeriv j (A * W) x‖ ≤ _
    rw [iteratedDeriv_mul ha hw]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range (j+1), (2^40 : ℝ) * M * K := by
        apply Finset.sum_le_sum
        intro i hi
        have hil : i ≤ j := by simpa using hi
        have hc : (j.choose i : ℝ) ≤ 2^40 := by
          exact_mod_cast (Nat.choose_le_two_pow j i).trans
            (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
        simp only [norm_mul, Complex.norm_natCast]
        gcongr
        · exact (hB i x hx).trans (hBM i (hil.trans hj))
        · exact hWK (j-i) (by omega) x
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hj' : (j : ℝ) + 1 ≤ 41 := by exact_mod_cast (show j + 1 ≤ 41 by omega)
        push_cast
        nlinarith [mul_nonneg (sub_nonneg.mpr hj') (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^40 * M) hK)]
  · rw [(weightedTest_eventually_zero hW hx).iteratedDeriv_eq j, iteratedDeriv_const_zero, norm_zero]
    positivity

private theorem weight_norm {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
    (k : NonzeroElement) (f b : GoodIdeal S) : ‖cubeWeight D ξ k f b‖ ≤ 1 := by
  letI := (ZFixed.representatives moduli S D.modulus D.three_dvd D.valid D.admissible).1
  have hψ : ‖psiValue D ξ k f b‖ ≤ 1 := by
    change ‖fixedValue ξ b.val * sexticSymbol b.val (k.val * normalizedGenerator f.val ^ 4)‖ ≤ 1
    rw [norm_mul, addChar_fixed_norm, one_mul]
    exact (symbol_mul_and_norm (show CoeffSpec.Good moduli S b.val from ⟨D.valid, b.property⟩)).2 _
  have ha (z : ℂ) : ‖angular z‖ ≤ 1 := by
    unfold angular
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]
    exact div_self_le_one _
  unfold cubeWeight
  rw [norm_mul, norm_pow, norm_pow, norm_star]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (ha _)) (by positivity)
    (pow_le_one₀ (norm_nonneg _) hψ)

private theorem rows_finite (H : ℝ) : Finite (CompletedSquareSpec.Rows H) := by
  letI := (row_finite H).to_subtype
  exact Finite.of_equiv _ (rowsEquiv H).symm

private theorem mass_nonneg {S : Set (Ideal Integer)} {H F : ℝ} (hF : 0 ≤ F)
    (A : NonzeroElement → GoodIdeal S → ℂ) : 0 ≤ normalizedMass H F A := by
  letI : Finite (CompletedSquareSpec.Rows H) := rows_finite H
  letI : Fintype (CompletedSquareSpec.Rows H) := Fintype.ofFinite _
  letI : Fintype (outerIndices S F) := (outer_finite S F).fintype
  unfold normalizedMass
  simp only [finsum_eq_sum_of_fintype]
  positivity

private theorem weighted_sq {α : Type*} (s : Finset α) (w : α → ℝ)
    (c a : α → ℂ) (hw : ∀ i ∈ s, ‖c i‖ ≤ w i) :
    ‖∑ i ∈ s, c i * a i‖ ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * ‖a i‖ ^ 2 := by
  have hw0 i hi := (norm_nonneg (c i)).trans (hw i hi)
  calc
    _ ≤ (∑ i ∈ s, w i * ‖a i‖) ^ 2 := by
      gcongr
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => by
        rw [norm_mul]
        gcongr
        exact hw i hi)
    _ ≤ _ := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
        (fun i => Real.sqrt (w i) * ‖a i‖)
      have h₁ (i : α) (hi : i ∈ s) : Real.sqrt (w i) * (Real.sqrt (w i) * ‖a i‖) =
          w i * ‖a i‖ := by rw [← mul_assoc, Real.mul_self_sqrt (hw0 i hi)]
      have h₂ (i : α) (hi : i ∈ s) : (Real.sqrt (w i) * ‖a i‖) ^ 2 =
          w i * ‖a i‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (hw0 i hi)]
      rwa [Finset.sum_congr rfl h₁, Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hw0 i hi)),
        Finset.sum_congr rfl h₂] at h

private theorem mass_weighted_sq {α : Type*} {S : Set (Ideal Integer)} (s : Finset α)
    {H F : ℝ} (hF : 0 ≤ F) (w : α → ℝ) (c A : α → NonzeroElement → GoodIdeal S → ℂ)
    (hw : ∀ i ∈ s, ∀ k f, ‖c i k f‖ ≤ w i) :
    normalizedMass H F (fun k f => ∑ i ∈ s, c i k f * A i k f) ≤
      (∑ i ∈ s, w i) * ∑ i ∈ s, w i * normalizedMass H F (A i) := by
  letI : Finite (CompletedSquareSpec.Rows H) := rows_finite H
  letI : Fintype (CompletedSquareSpec.Rows H) := Fintype.ofFinite _
  letI : Fintype (outerIndices S F) := (outer_finite S F).fintype
  simp only [normalizedMass, finsum_eq_sum_of_fintype]
  calc
    _ ≤ F⁻¹ * ∑ f : outerIndices S F, ∑ k : CompletedSquareSpec.Rows H,
        (∑ i ∈ s, w i) * ∑ i ∈ s, w i * ‖A i k.val ⟨f.val, f.property.1.1⟩‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hF)
      exact Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun k _ =>
        weighted_sq s w (fun i => c i k.val ⟨f.val, f.property.1.1⟩)
          (fun i => A i k.val ⟨f.val, f.property.1.1⟩) (fun i hi => hw i hi _ _)
    _ = _ := by
      let B := fun (i : α) (f : outerIndices S F) (k : CompletedSquareSpec.Rows H) =>
        ‖A i k.val ⟨f.val, f.property.1.1⟩‖ ^ 2
      change F⁻¹ * (∑ f, ∑ k, (∑ i ∈ s, w i) * ∑ i ∈ s, w i * B i f k) =
        (∑ i ∈ s, w i) * ∑ i ∈ s, w i * (F⁻¹ * ∑ f, ∑ k, B i f k)
      have hswap :
          (∑ f, ∑ k, ∑ i ∈ s, w i * B i f k) =
          ∑ i ∈ s, w i * ∑ f, ∑ k, B i f k := by
        simp_rw [Finset.mul_sum]
        calc
          _ = ∑ f, ∑ i ∈ s, ∑ k, w i * B i f k := by
            apply Finset.sum_congr rfl
            intro f _
            exact Finset.sum_comm
          _ = _ := Finset.sum_comm
      have hleft :
          (∑ f, ∑ k, (∑ i ∈ s, w i) * ∑ i ∈ s, w i * B i f k) =
          (∑ i ∈ s, w i) * ∑ i ∈ s, w i * ∑ f, ∑ k, B i f k := by
        rw [← hswap, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro f _
        rw [Finset.mul_sum]
      rw [hleft]
      calc
        _ = (∑ i ∈ s, w i) * (F⁻¹ * ∑ i ∈ s, w i * ∑ f, ∑ k, B i f k) := by ring
        _ = _ := by
          rw [Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          ring

private theorem sum_le_ideals {α : Type*} (s : Finset α)
    (v : α → NonzeroIdeal) (hv : Function.Injective v) (Y : ℝ)
    (hy : ∀ a ∈ s, q (v a) ≤ Y) (w : NonzeroIdeal → ℝ) (hw : ∀ b, 0 ≤ w b) :
    (∑ a ∈ s, w (v a)) ≤ ∑ b ∈ idealFinset Y, w b := by
  apply Finset.sum_le_sum_of_injOn v hv.injOn
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact mem_idealFinset.mpr (hy a ha)
  · exact fun _ _ => le_rfl
  · exact fun b _ _ => hw b

private theorem outer_count : ∃ C : ℝ, 0 < C ∧ ∀ S F, 1 ≤ F →
    (Nat.card (outerIndices S F) : ℝ) ≤ C * F := by
  obtain ⟨C, hC, hcount⟩ := idealFinset_linear_bound
  refine ⟨2 * C, by positivity, ?_⟩
  intro S F hF
  letI : Fintype (outerIndices S F) := (outer_finite S F).fintype
  have hs := sum_le_ideals (Finset.univ : Finset (outerIndices S F))
    Subtype.val Subtype.val_injective (2 * F) (fun f _ => f.property.2.2.le)
    (fun _ => 1) (fun _ => zero_le_one)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  rw [Nat.card_eq_fintype_card]
  exact hs.trans ((hcount _ (by linarith)).trans_eq (by ring))

private theorem mass_le_of_row_bound {moduli S} (D : ResidueData moduli S)
    (ξ : ResidueCharacter D) {I : CompactRatios} (V : Test I) (X : PositiveScale)
    {H F C A : ℝ} (hF : 0 < F) (hA : 0 ≤ A)
    (hC : (Nat.card (outerIndices S F) : ℝ) ≤ C * F)
    (h : ∀ f : outerIndices S F, CompletedSquareSpec.mass D ξ ⟨f.val, f.property.1.1⟩ V X H ≤ A) :
    normalizedMass H F (fun k f => tValue D ξ k f V X) ≤ C * A := by
  letI : Fintype (outerIndices S F) := (outer_finite S F).fintype
  change F⁻¹ * (∑ᶠ f : outerIndices S F,
    CompletedSquareSpec.mass D ξ ⟨f.val, f.property.1.1⟩ V X H) ≤ _
  rw [finsum_eq_sum_of_fintype]
  rw [Nat.card_eq_fintype_card] at hC
  calc
    _ ≤ F⁻¹ * ∑ _ : outerIndices S F, A :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => h f) (by positivity)
    _ ≤ F⁻¹ * (C * F * A) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      gcongr
    _ = C * A := by field_simp

private theorem growth_log {Y δ : ℝ} (hY : 1 ≤ Y) (hδ : 0 < δ) :
    Real.log (2 + Y) ≤ (3 ^ δ / δ) * Y ^ δ := by
  calc
    _ ≤ (2 + Y) ^ δ / δ := Real.log_le_rpow_div (by linarith) hδ
    _ ≤ (3 * Y) ^ δ / δ := by gcongr <;> linarith
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; ring

private theorem reciprocal_growth (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      ∑ b ∈ idealFinset Y, (q b)⁻¹ ≤ C * Y ^ δ := by
  obtain ⟨C, hC, hc⟩ := ZCount.reciprocal_sum_bound
  refine ⟨C * (3 ^ δ / δ), by positivity, fun Y hY => ?_⟩
  have h := hc Y hY
  change (∑ᶠ b : idealsUpTo Y, (q b.val)⁻¹) ≤ _ at h
  rw [idealFinset_sum Y (fun b => (q b)⁻¹)] at h
  calc
    _ ≤ C * Real.log (2 + Y) := h
    _ ≤ _ := by rw [mul_assoc]; gcongr; exact growth_log hY hδ

private theorem divisor_growth (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      (∑ b ∈ idealFinset Y, (idealDivisorCount b : ℝ) / q b) ≤ C * (Y ^ δ) ^ 2 := by
  obtain ⟨C, hC, hc⟩ := ZCount.divisor_reciprocal_sum_bound
  refine ⟨C * (3 ^ δ / δ) ^ 2, by positivity, fun Y hY => ?_⟩
  have h := hc Y hY
  change (∑ᶠ b : idealsUpTo Y, (idealDivisorCount b.val : ℝ) / q b.val) ≤ _ at h
  rw [idealFinset_sum Y (fun b => (idealDivisorCount b : ℝ) / q b)] at h
  calc
    _ ≤ C * Real.log (2 + Y) ^ 2 := h
    _ ≤ C * ((3 ^ δ / δ) * Y ^ δ) ^ 2 := by
      have hlog : 0 ≤ Real.log (2 + Y) := Real.log_nonneg (by linarith)
      gcongr
      exact growth_log hY hδ
    _ = _ := by ring

private abbrev ShortIndices (S : Set (Ideal Integer)) (H X : ℝ) :=
  {b : GoodIdeal S // q b.val ^ 3 ≤ cutoffCube H X}

private theorem short_indices_finite (S : Set (Ideal Integer)) (H X : ℝ) :
    Finite (ShortIndices S H X) := by
  letI : Finite {b : GoodIdeal S // q b.val ≤ X} := (normRange_finite (val := fun b : GoodIdeal S => b.val)
    Subtype.val_injective X).to_subtype
  let g : ShortIndices S H X → {b : GoodIdeal S // q b.val ≤ X} :=
    fun b => ⟨b.val, (q_cube_ge b.val.val).trans (b.property.trans (min_le_left _ _))⟩
  exact Finite.of_injective g (fun _ _ h => Subtype.ext (congrArg (fun b : {b : GoodIdeal S // q b.val ≤ X} => b.val) h))

private theorem cutoff_pos {H : ℝ} (hH : 0 < H) (X : PositiveScale) :
    0 < cutoffCube H X.val :=
  lt_min X.property (div_pos (sq_pos_of_pos X.property) (sq_pos_of_pos hH))

private theorem d_growth {d C₀ ε : ℝ} (hd : 2 ≤ d) (hC₀ : 1 ≤ C₀)
    (hε : 0 < ε) :
    let δ := ε / (4 * C₀)
    let R := d ^ C₀
    1 ≤ R ∧ 0 < δ ∧ (R ^ δ) ^ 4 = d ^ ε := by
  intro δ R
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hd0 : 0 ≤ d := by linarith
  refine ⟨Real.one_le_rpow (by linarith) (by linarith), hδ, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ R),
    ← Real.rpow_mul hd0]
  congr 1
  dsimp [δ]
  field_simp

theorem shortBound_conditional (completed : CompletedSquareSpec.completedSquareStatement) :
    CubeZSpec.shortBoundStatement := by
  intro moduli S D ξ I C₀ ε hC₀ hε
  let δ := ε / (4 * C₀)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Cj, hCj, hj⟩ := weighted_jets I
  obtain ⟨Cf, hCf, hf⟩ := outer_count
  obtain ⟨Cl, hCl, hl⟩ := completed D ξ I δ hδ
  obtain ⟨Cw, hCw, hw⟩ := reciprocal_growth δ hδ
  let Cm := Cf * (Cl * 7 ^ δ * 2 * Cj ^ 2)
  refine ⟨Cw ^ 2 * Cm, by dsimp [Cm]; positivity, ?_⟩
  intro W hW K d H F X hK hWK hd hH hX hF hHX hXF
  let V : Test I := ⟨weightedTest W, weighted_smooth hW⟩
  refine ⟨V, rfl, ?_⟩
  let R := d ^ C₀
  have ⟨hR, _, hpow⟩ := d_growth hd hC₀ hε
  have hXR : X.val ≤ R := (le_mul_of_one_le_right X.property.le hF).trans hXF
  have hFR : F ≤ R := (le_mul_of_one_le_left (by linarith) hX).trans hXF
  have hHR : H ≤ R := hHX.trans hXF
  let B := cutoffCube H X.val
  have hB : 0 < B := cutoff_pos (by linarith) X
  let J := ShortIndices S H X.val
  letI : Finite J := short_indices_finite S H X.val
  letI : Fintype J := Fintype.ofFinite _
  let Sc := H + H ^ 2 * F * B / X.val
  have hSc : 0 ≤ Sc := by dsimp [Sc]; positivity
  let T (b : J) (k : NonzeroElement) (f : GoodIdeal S) :=
    tValue D ξ k f V (scaled X b.val.val)
  let w (b : J) := (q b.val.val)⁻¹
  let c (b : J) (k : NonzeroElement) (f : GoodIdeal S) :=
    (idealMobius b.val.val : ℂ) * cubeWeight D ξ k f b.val / (q b.val.val : ℂ)
  have hc b k f : ‖c b k f‖ ≤ w b := by
    dsimp [c, w]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (q_pos _).le, ← one_div]
    apply div_le_div_of_nonneg_right _ (q_pos _).le
    simpa using mul_le_mul (mobius_norm b.val.val) (weight_norm D ξ k f b.val) (norm_nonneg _) zero_le_one
  have hm (b : J) : normalizedMass H F (T b) ≤ Cm * R ^ δ * Sc * K ^ 2 := by
    have hY : 1 ≤ (scaled X b.val.val).val := by
      rw [scaled_val, le_div_iff₀ (pow_pos (q_pos _) _), one_mul]
      exact b.property.trans (min_le_left _ _)
    have hYX : (scaled X b.val.val).val ≤ X.val := by
      rw [scaled_val, div_le_iff₀ (pow_pos (q_pos _) _)]
      exact le_mul_of_one_le_right X.property.le ((q_one_le _).trans (q_cube_ge _))
    have hYinv := (inv_le_one₀ (scaled X b.val.val).property).mpr hY
    have hm' := mass_le_of_row_bound D ξ V (scaled X b.val.val)
      (show 0 < F by linarith)
      (show 0 ≤ Cl * (7 ^ δ * R ^ δ) * (2 * Sc) * (Cj * K)^2 by positivity)
      (hf S F hF) (H := H)
    calc
      _ ≤ Cf * (Cl * (7 ^ δ * R ^ δ) * (2 * Sc) * (Cj * K)^2) := by
        apply hm'
        intro f
        have hqf : q f.val ≤ 2 * F := f.property.2.2.le
        have hL := hl ⟨f.val, f.property.1.1⟩ H hH (scaled X b.val.val) V (Cj * K)
          (by positivity) (hj W hW K hK hWK)
        refine hL.trans ?_
        have hbase : 2 + (scaled X b.val.val).val + (scaled X b.val.val).val⁻¹ + H +
            q f.val ≤ 7 * R := by linarith
        have hcost : H + H ^ 2 * q f.val / (scaled X b.val.val).val ≤ 2 * Sc := by
          have h₁ : H ^ 2 * q f.val * q b.val.val ^ 3 ≤ H ^ 2 * (2 * F) * B := by
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
              (mul_le_mul hqf b.property (pow_nonneg (q_pos _).le _) (by positivity)) (sq_nonneg H)
          rw [scaled_val, div_div_eq_mul_div]
          dsimp [Sc]
          calc
            _ ≤ H + H ^ 2 * (2 * F) * B / X.val := add_le_add_right
              (div_le_div_of_nonneg_right h₁ X.property.le) H
            _ ≤ _ := by ring_nf; linarith
        rw [← Real.mul_rpow (by norm_num : 0 ≤ (7:ℝ)) (by positivity : 0 ≤ R)]
        change _ ≤ _ at hL
        gcongr
        · exact hbase
        · exact hcost
      _ = _ := by dsimp [Cm]; ring
  have hws : (∑ b : J, w b) ≤ Cw * R ^ δ := by
    exact (sum_le_ideals Finset.univ (fun b : J => b.val.val)
      (Subtype.val_injective.comp Subtype.val_injective) R
      (fun b _ => (q_cube_ge _).trans (b.property.trans ((min_le_left _ _).trans hXR)))
      (fun b => (q b)⁻¹) (fun b => inv_nonneg.mpr (q_pos b).le)).trans (hw R hR)
  have hEq : shortPart D ξ H X V = fun k f => ∑ b : J, c b k f * T b k f := by
    funext k f
    exact finsum_eq_sum_of_fintype _
  rw [hEq]
  calc
    _ ≤ (∑ b : J, w b) * ∑ b : J, w b * normalizedMass H F (T b) :=
      mass_weighted_sq Finset.univ (by linarith) w c T (fun b _ => hc b)
    _ ≤ (∑ b : J, w b) * ∑ b : J, w b * (Cm * R ^ δ * Sc * K ^ 2) := by
      have hw0 b : 0 ≤ w b := inv_nonneg.mpr (q_pos b.val.val).le
      apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun b _ => hw0 b)
      exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hm b) (hw0 b)
    _ = (∑ b : J, w b) ^ 2 * (Cm * R ^ δ * Sc * K ^ 2) := by
      rw [← Finset.sum_mul]
      ring
    _ ≤ (Cw * R ^ δ) ^ 2 * (Cm * R ^ δ * Sc * K ^ 2) := by
      have hsum : 0 ≤ ∑ b : J, w b := Finset.sum_nonneg fun b _ => inv_nonneg.mpr (q_pos b.val.val).le
      gcongr
    _ = (Cw ^ 2 * Cm) * (R ^ δ) ^ 3 * Sc * K ^ 2 := by ring
    _ ≤ _ := by
      change _ ≤ (Cw^2 * Cm) * d^ε * Sc * K^2
      rw [← hpow]
      have hRδ : 1 ≤ R ^ δ := Real.one_le_rpow hR hδ.le
      gcongr
      decide

private abbrev LongIndices (S : Set (Ideal Integer)) (I : CompactRatios) (H X : ℝ) :=
  {b : GoodIdeal S // cutoffCube H X < q b.val ^ 3 ∧ q b.val ≤ I.upper * X}

private theorem long_indices_finite (S : Set (Ideal Integer)) (I : CompactRatios) (H X : ℝ) :
    Finite (LongIndices S I H X) :=
  ((normRange_finite (val := fun b : GoodIdeal S => b.val)
    Subtype.val_injective (I.upper * X)).subset fun _ h => h.2).to_subtype

private theorem inverseCoefficient_norm (r : NonzeroIdeal) (includeDivisor : NonzeroIdeal → Prop) :
    ‖inverseCoefficient r includeDivisor‖ ≤ idealDivisorCount r := by
  let s : Set NonzeroIdeal := {b | r.val ≤ b.val}
  change ‖∑ᶠ b : s, if includeDivisor b.val then (idealMobius b.val : ℂ) else 0‖ ≤ _
  rw [finiteSum_eq (s := s) (divisor_finite r) (fun b =>
    if includeDivisor b then (idealMobius b : ℂ) else 0)]
  have he : (divisor_finite r).toFinset = divisors r := Finset.ext fun b => by
    simp only [Set.Finite.mem_toFinset, mem_divisors]
    rfl
  rw [he]
  calc
    _ ≤ ∑ b ∈ divisors r, ‖if includeDivisor b then (idealMobius b : ℂ) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ divisors r, (1 : ℝ) := Finset.sum_le_sum fun b _ => by
      split_ifs
      · exact mobius_norm b
      · simp
    _ = _ := by simp [divisors_card]

private def longCoeff {S : Set (Ideal Integer)} {moduli} (D : ResidueData moduli S)
    (ξ : ResidueCharacter D) (H X : ℝ) (k : NonzeroElement) (f b : GoodIdeal S) : ℂ :=
  inverseCoefficient b.val (fun a => cutoffCube H X < q a ^ 3) *
    cubeWeight D ξ k f b / (q b.val : ℂ)

private theorem longCoeff_norm {S : Set (Ideal Integer)} {moduli} (D : ResidueData moduli S)
    (ξ : ResidueCharacter D) (H X : ℝ) (k : NonzeroElement) (f b : GoodIdeal S) :
    ‖longCoeff D ξ H X k f b‖ ≤ (idealDivisorCount b.val : ℝ) / q b.val := by
  unfold longCoeff
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (q_pos _).le]
  apply div_le_div_of_nonneg_right _ (q_pos _).le
  simpa using mul_le_mul (inverseCoefficient_norm b.val (fun a => cutoffCube H X < q a ^ 3))
    (weight_norm D ξ k f b) (norm_nonneg _) (by positivity)

private theorem longCoeff_zero {S : Set (Ideal Integer)} {moduli} (D : ResidueData moduli S)
    (ξ : ResidueCharacter D) (H X : ℝ) (k : NonzeroElement) (f b : GoodIdeal S)
    (hb : q b.val ^ 3 ≤ cutoffCube H X) : longCoeff D ξ H X k f b = 0 := by
  have hz : inverseCoefficient b.val (fun a => cutoffCube H X < q a ^ 3) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro a
    have hac : q a.val ≤ q b.val := divisor_norm_le a.property
    have hax : q a.val ^ 3 ≤ cutoffCube H X := (pow_le_pow_left₀ (q_pos _).le hac _).trans hb
    exact ite_eq_right (not_lt_of_ge hax)
  simp [longCoeff, hz]

private theorem split_expansion {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
    (H : ℝ) (X : PositiveScale) {I : CompactRatios} (V : Test I)
    (k : NonzeroElement) (f : GoodIdeal S) :
    pValue D ξ k f V X = shortPart D ξ H X V k f +
      ∑ᶠ b : LongIndices S I H X.val,
        longCoeff D ξ H X.val k f b.val * pValue D ξ k f V (scaled X b.val.val) := by
  let G (b : GoodIdeal S) :=
    (idealMobius b.val : ℂ) * cubeWeight D ξ k f b / (q b.val : ℂ) *
      tValue D ξ k f V (scaled X b.val)
  let A (b : GoodIdeal S) :=
    (if q b.val ^ 3 ≤ cutoffCube H X.val then (idealMobius b.val : ℂ) else 0) *
      cubeWeight D ξ k f b / (q b.val : ℂ) * tValue D ξ k f V (scaled X b.val)
  let B (b : GoodIdeal S) :=
    (if cutoffCube H X.val < q b.val ^ 3 then (idealMobius b.val : ℂ) else 0) *
      cubeWeight D ξ k f b / (q b.val : ℂ) * tValue D ξ k f V (scaled X b.val)
  let J := {b : GoodIdeal S | q b.val ^ 3 ≤ cutoffCube H X.val}
  have hJ : J.Finite := by
    letI : Finite J := short_indices_finite S H X.val
    exact Set.toFinite _
  have ha : Function.support A ⊆ J := by
    intro b hb
    by_contra! hn
    exact hb (by simp [A, show ¬ q b.val ^ 3 ≤ cutoffCube H X.val from hn])
  have hb : (Function.support B).Finite := by
    apply (normRange_finite (val := fun b : GoodIdeal S => b.val)
      Subtype.val_injective (I.upper * X.val)).subset
    intro b hb
    change q b.val ≤ I.upper * X.val
    by_contra! hn
    have ht : tValue D ξ k f V (scaled X b.val) = 0 := by
      rw [expansion_conditional D ξ k f V (scaled X b.val)]
      apply finsum_eq_zero_of_forall_eq_zero
      intro c
      rw [scale_prod D]
      have h := (q_cube_ge (goodProd D b c).val)
      rw [p_scaled_zero D ξ k f V X (goodProd D b c).val
        (hn.trans_le ((q_le_prod_left D b c).trans h)), mul_zero]
    exact hb (by simp [B, ht])
  have hsum : (∑ᶠ b, G b) = (∑ᶠ b, A b) + ∑ᶠ b, B b := by
    rw [← finsum_add_distrib (hJ.subset ha) hb]
    apply finsum_congr
    intro b
    by_cases h : q b.val ^ 3 ≤ cutoffCube H X.val
    · simp [G, A, B, h, h.not_gt]
    · simp [G, A, B, h, lt_of_not_ge h]
  have hs : (∑ᶠ b, A b) = shortPart D ξ H X V k f := by
    rw [restrict_finsum A hJ ha]
    apply finsum_congr
    intro b
    have hh : q b.val.val ^ 3 ≤ cutoffCube H X.val := b.property
    simp [A, hh]
  have hl : (∑ᶠ b, B b) = ∑ᶠ b : GoodIdeal S,
      longCoeff D ξ H X.val k f b * pValue D ξ k f V (scaled X b.val) :=
    inverse_expand D ξ k f V X (fun a => cutoffCube H X.val < q a ^ 3)
  have hLongFinite : Set.Finite {b : GoodIdeal S |
    cutoffCube H X.val < q b.val ^ 3 ∧ q b.val ≤ I.upper * X.val} :=
    (normRange_finite (val := fun b : GoodIdeal S => b.val)
      Subtype.val_injective (I.upper * X.val)).subset fun _ h => h.2
  rw [inversion_conditional D ξ k f V X]
  change (∑ᶠ b, G b) = _
  rw [hsum, hs, hl]
  congr 1
  apply restrict_finsum _ hLongFinite
  intro b hb
  refine ⟨lt_of_not_ge fun h => hb (by simp [longCoeff_zero D ξ H X.val k f b h]), ?_⟩
  exact le_of_not_gt fun h => hb (by
    dsimp only
    rw [p_scaled_zero D ξ k f V X b.val (h.trans_le (q_cube_ge _)), mul_zero])

private theorem scaled_le (X : PositiveScale) (b : NonzeroIdeal) :
    (scaled X b).val ≤ X.val := by
  rw [scaled_val, div_le_iff₀ (pow_pos (q_pos _) _)]
  exact le_mul_of_one_le_right X.property.le ((q_one_le _).trans (q_cube_ge _))

private theorem long_scale_range {H : ℝ} (hH : 0 < H) (X : PositiveScale)
    (b : NonzeroIdeal) (hb : cutoffCube H X.val < q b ^ 3)
    (hL : 1 < (scaled X b).val) :
    (scaled X b).val ≤ X.val ∧ (scaled X b).val < H ^ 2 / X.val := by
  have hq := pow_pos (q_pos b) 3
  rw [scaled_val, lt_div_iff₀ hq, one_mul] at hL
  have hcut : X.val ^ 2 / H ^ 2 < q b ^ 3 :=
    (min_lt_iff.mp hb).resolve_left (not_lt_of_ge hL.le)
  refine ⟨scaled_le X b, ?_⟩
  rw [scaled_val, div_lt_div_iff₀ hq X.property]
  have h := (div_lt_iff₀ (sq_pos_of_pos hH)).mp hcut
  simpa [pow_two, mul_comm] using h

/-- Every energy in the restricted supremum occurs at a scale in the source range. -/
theorem largeEnergy_scale {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
    (W : ℝ → ℂ) (v H : ℝ) (X : PositiveScale) (F : ℝ) (hH : 0 < H)
    {e : ℝ} (he : e ∈ largeEnergies D ξ W v H X F) :
    ∃ L : ℝ, 1 < L ∧ L ≤ X.val ∧ L < H ^ 2 / X.val ∧ e = energyValue S ξ W v H L F := by
  obtain ⟨b, hb, hL, rfl⟩ := he
  have ⟨hLX, hLH⟩ := long_scale_range hH X b.val hb hL
  exact ⟨_, hL, hLX, hLH, rfl⟩

private theorem largeEnergies_finite {moduli S} (D : ResidueData moduli S)
    (ξ : ResidueCharacter D) (W : ℝ → ℂ) (v H : ℝ) (X : PositiveScale) (F : ℝ) :
    (largeEnergies D ξ W v H X F).Finite := by
  apply ((normRange_finite (val := fun b : GoodIdeal S => b.val)
    Subtype.val_injective X.val).image
      (fun b => energyValue S ξ W v H (scaled X b.val).val F)).subset
  rintro e ⟨b, hb, hL, rfl⟩
  rw [scaled_val, lt_div_iff₀ (pow_pos (q_pos _) _), one_mul] at hL
  exact ⟨b, (q_cube_ge _).trans hL.le, rfl⟩

private theorem mass_add_le {S : Set (Ideal Integer)} {H F : ℝ} (hF : 0 ≤ F)
    (A B : NonzeroElement → GoodIdeal S → ℂ) :
    normalizedMass H F (fun k f => A k f + B k f) ≤
      2 * (normalizedMass H F A + normalizedMass H F B) := by
  letI : Finite (CompletedSquareSpec.Rows H) := rows_finite H
  letI : Fintype (CompletedSquareSpec.Rows H) := Fintype.ofFinite _
  letI : Fintype (outerIndices S F) := (outer_finite S F).fintype
  simp only [normalizedMass, finsum_eq_sum_of_fintype]
  let a (f : outerIndices S F) (k : CompletedSquareSpec.Rows H) :=
    A k.val ⟨f.val, f.property.1.1⟩
  let b (f : outerIndices S F) (k : CompletedSquareSpec.Rows H) :=
    B k.val ⟨f.val, f.property.1.1⟩
  calc
    _ ≤ F⁻¹ * ∑ f, ∑ k, 2 * (‖a f k‖ ^ 2 + ‖b f k‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hF)
      apply Finset.sum_le_sum
      intro f _
      apply Finset.sum_le_sum
      intro k _
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (a f k) (b f k)) 2).trans
        (by nlinarith [sq_nonneg (‖a f k‖ - ‖b f k‖)])
    _ = _ := by
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      ring

private theorem cutoff_cost {H F : ℝ} (hH : 0 < H) (hF : 0 ≤ F)
    (X : PositiveScale) (hHX : H ≤ X.val * F) :
    H + H ^ 2 * F * cutoffCube H X.val / X.val ≤ 2 * (X.val * F) := by
  have hB : cutoffCube H X.val ≤ X.val ^ 2 / H ^ 2 := min_le_right _ _
  have hcost : H ^ 2 * F * cutoffCube H X.val / X.val ≤ X.val * F := by
    calc
      _ ≤ H ^ 2 * F * (X.val ^ 2 / H ^ 2) / X.val :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by positivity)) X.property.le
      _ = _ := by field_simp
  linarith

private theorem long_bound {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
    (I : CompactRatios) (C₀ ε : ℝ) (hC₀ : 1 ≤ C₀) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (W : ℝ → ℂ), smoothSupported I W →
      ∀ (K d H F : ℝ) (X : PositiveScale) (V : Test I), V.val = weightedTest W →
        0 ≤ K → jetBound W K → 2 ≤ d → 1 ≤ H → 1 ≤ X.val → 1 ≤ F →
        H ≤ X.val * F → X.val * F ≤ d ^ C₀ →
        normalizedMass H F (fun k f => ∑ᶠ b : LongIndices S I H X.val,
            longCoeff D ξ H X.val k f b.val * pValue D ξ k f V (scaled X b.val.val)) ≤
          C * d ^ ε * (X.val * F * K ^ 2 + sSup (largeEnergies D ξ W I.upper H X F)) := by
  let δ := ε / (4 * C₀)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Cw, hc, hw⟩ := divisor_growth δ hδ
  obtain ⟨Cs, hs, hshort⟩ := Rows.short_bound I
  let U := max 1 I.upper
  let Cw' := Cw * (U ^ δ) ^ 2
  refine ⟨(Cw' ^ 2) * (Cs + 1), by dsimp [Cw', U]; positivity, ?_⟩
  intro W hW K d H F X V hV hK hKj hd hH hX hF hHX hXF
  let R := d ^ C₀
  have ⟨hR, _, hpow⟩ := d_growth hd hC₀ hε
  have hXR : X.val ≤ R := (le_mul_of_one_le_right X.property.le hF).trans hXF
  let J := LongIndices S I H X.val
  letI : Finite J := long_indices_finite S I H X.val
  letI : Fintype J := Fintype.ofFinite _
  let e := sSup (largeEnergies D ξ W I.upper H X F)
  have hef := largeEnergies_finite D ξ W I.upper H X F
  have he0 : 0 ≤ e := by
    rcases (largeEnergies D ξ W I.upper H X F).eq_empty_or_nonempty with hz | ⟨_, b, hb, hL, rfl⟩
    · simp [e, hz]
    · refine le_trans ?_ (le_csSup hef.bddAbove ⟨b, hb, hL, rfl⟩)
      rw [energyIdentity_conditional D ξ I W V hV H F (scaled X b.val) (by linarith)]
      exact mass_nonneg (by linarith) _
  let w (b : J) := (idealDivisorCount b.val.val : ℝ) / q b.val.val
  have hw0 (b : J) : 0 ≤ w b := div_nonneg (Nat.cast_nonneg _) (q_pos _).le
  let A (b : J) (k : NonzeroElement) (f : GoodIdeal S) :=
    pValue D ξ k f V (scaled X b.val.val)
  let c (b : J) (k : NonzeroElement) (f : GoodIdeal S) := longCoeff D ξ H X.val k f b.val
  let Q := X.val * F * K ^ 2 + e
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have he' (b : J) : normalizedMass H F (A b) ≤ (Cs + 1) * Q := by
    let L := scaled X b.val.val
    change normalizedMass H F (fun k f => pValue D ξ k f V L) ≤ _
    rw [← energyIdentity_conditional D ξ I W V hV H F L (by linarith)]
    by_cases hL : 1 < L.val
    · have hLrange := long_scale_range (show 0 < H by linarith) X b.val.val b.property.1 hL
      have heL : energyValue S ξ W I.upper H L.val F ≤ e :=
        le_csSup hef.bddAbove ⟨b.val, b.property.1, hL, rfl⟩
      dsimp [Q]
      nlinarith [mul_nonneg hs.le he0, mul_nonneg (show 0 ≤ Cs + 1 by linarith)
        (show 0 ≤ X.val * F * K^2 by positivity)]
    · have hU : uniformNorm W ≤ K := by
        apply ciSup_le
        intro x
        simpa using hKj 0 (by decide) x
      have hU0 : 0 ≤ uniformNorm W := (norm_nonneg (W 0)).trans (uniformNorm_bound I hW 0)
      calc
        _ ≤ Cs * H * uniformNorm W ^ 2 :=
          hshort _ _ _ _ D.valid D.admissible ξ W hW H L.val F (by linarith)
            L.property hF (not_lt.mp hL)
        _ ≤ Cs * (X.val * F) * K ^ 2 := by gcongr
        _ ≤ _ := by
          dsimp [Q]
          nlinarith [mul_nonneg (show 0 ≤ Cs + 1 by linarith) he0,
            show 0 ≤ X.val * F * K ^ 2 by positivity]
  have hsum : (∑ b : J, w b) ≤ Cw' * (R ^ δ) ^ 2 := by
    have hU : 1 ≤ U := le_max_left _ _
    have hY : 1 ≤ U * R := one_le_mul_of_one_le_of_one_le hU hR
    calc
      _ ≤ ∑ b ∈ idealFinset (U * R), (idealDivisorCount b : ℝ) / q b := by
        refine sum_le_ideals Finset.univ (fun b : J => b.val.val)
          (Subtype.val_injective.comp Subtype.val_injective) (U * R) ?_
          (fun b => (idealDivisorCount b : ℝ) / q b) ?_
        · intro b _
          exact b.property.2.trans (mul_le_mul (le_max_right _ _) hXR X.property.le (by linarith))
        · intro b
          exact div_nonneg (Nat.cast_nonneg _) (q_pos b).le
      _ ≤ Cw * ((U * R) ^ δ) ^ 2 := hw _ hY
      _ = _ := by rw [Real.mul_rpow (by linarith) (by linarith)]; dsimp [Cw']; ring
  have hEq : (fun k f => ∑ᶠ b : LongIndices S I H X.val, longCoeff D ξ H X.val k f b.val *
        pValue D ξ k f V (scaled X b.val.val)) =
      fun k f => ∑ b : J, c b k f * A b k f := by
    funext k f
    exact finsum_eq_sum_of_fintype _
  rw [hEq]
  calc
    _ ≤ (∑ b : J, w b) * ∑ b : J, w b * normalizedMass H F (A b) :=
      mass_weighted_sq Finset.univ (by linarith) w c A (fun b _ k f => longCoeff_norm D ξ _ _ _ _ _)
    _ ≤ (∑ b : J, w b) * ∑ b : J, w b * ((Cs + 1) * Q) := by
      apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun b _ => hw0 b)
      exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (he' b) (hw0 b)
    _ = (∑ b : J, w b) ^ 2 * ((Cs + 1) * Q) := by rw [← Finset.sum_mul]; ring
    _ ≤ (Cw' * (R ^ δ)^2) ^ 2 * ((Cs + 1) * Q) := by
      have hn : 0 ≤ ∑ b : J, w b := Finset.sum_nonneg fun b _ => hw0 b
      gcongr
    _ = (Cw' ^ 2) * (Cs + 1) * d ^ ε * Q := by
      rw [← hpow]
      ring

theorem cubeBound_conditional (completed : CompletedSquareSpec.completedSquareStatement) :
    cubeBoundStatement := by
  intro moduli S D ξ I C₀ ε hC₀ hε
  obtain ⟨Cs, hs, hshort⟩ := shortBound_conditional completed D ξ I C₀ ε hC₀ hε
  obtain ⟨Cl, hl, hlong⟩ := long_bound D ξ I C₀ ε hC₀ hε
  refine ⟨2 * (2 * Cs + Cl), by positivity, ?_⟩
  intro W hW K d H F X hK hKj hd hH hX hF hHX hXF
  obtain ⟨V, hV, hshort⟩ := hshort W hW K d H F X hK hKj hd hH hX hF hHX hXF
  have hlong := hlong W hW K d H F X V hV hK hKj hd hH hX hF hHX hXF
  let e := sSup (largeEnergies D ξ W I.upper H X F)
  let Q := X.val * F * K ^ 2 + e
  have he0 : 0 ≤ e := by
    rcases (largeEnergies D ξ W I.upper H X F).eq_empty_or_nonempty with hz | ⟨_, b, hb, hL, rfl⟩
    · simp [e, hz]
    · refine le_trans ?_ (le_csSup (largeEnergies_finite D ξ W I.upper H X F).bddAbove ⟨b, hb, hL, rfl⟩)
      rw [energyIdentity_conditional D ξ I W V hV H F (scaled X b.val) (by linarith)]
      exact mass_nonneg (by linarith) _
  have hcost := cutoff_cost (show 0 < H by linarith) (show 0 ≤ F by linarith) X hHX
  have hs' : normalizedMass H F (shortPart D ξ H X V) ≤ 2 * Cs * d ^ ε * Q := by
    refine hshort.trans ?_
    have h₁ : H + H ^ 2 * F * cutoffCube H X.val / X.val ≤ 2 * (X.val * F) := hcost
    have h₂ : X.val * F * K ^ 2 ≤ Q := le_add_of_nonneg_right he0
    calc
      _ ≤ Cs * d ^ ε * (2 * (X.val * F)) * K ^ 2 := by gcongr
      _ = 2 * Cs * d ^ ε * (X.val * F * K ^ 2) := by ring
      _ ≤ _ := by gcongr
  rw [energyIdentity_conditional D ξ I W V hV H F X (by linarith)]
  simp_rw [split_expansion D ξ H X V]
  exact (mass_add_le (by linarith) _ _).trans
    (by
      change 2 * (_ + _) ≤ 2 * (2 * Cs + Cl) * d ^ ε * Q
      calc
        _ ≤ 2 * (2 * Cs * d ^ ε * Q + Cl * d ^ ε * Q) :=
          mul_le_mul_of_nonneg_left (add_le_add hs' hlong) (by norm_num)
        _ = _ := by ring)

end
end LocalUniformity.Eisenstein.CubeZ

theorem _root_.«LocalUniformity».«Eisenstein».«CubeZ».«cubeBound» : _root_.«LocalUniformity».«Eisenstein».«CubeZSpec».«cubeBoundStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«CubeZ».«cubeBound_conditional» (@_root_.«LocalUniformity».«Eisenstein».«CompletedSquare».«completedSquare»)
theorem _root_.«LocalUniformity».«Eisenstein».«CubeZ».«energyIdentity» : _root_.«LocalUniformity».«Eisenstein».«CubeZSpec».«energyIdentityStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«CubeZ».«energyIdentity_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«CubeZ».«expansion» : _root_.«LocalUniformity».«Eisenstein».«CubeZSpec».«expansionStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«CubeZ».«expansion_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«CubeZ».«inversion» : _root_.«LocalUniformity».«Eisenstein».«CubeZSpec».«inversionStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«CubeZ».«inversion_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«CubeZ».«shortBound» : _root_.«LocalUniformity».«Eisenstein».«CubeZSpec».«shortBoundStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«CubeZ».«shortBound_conditional» (@_root_.«LocalUniformity».«Eisenstein».«CompletedSquare».«completedSquare»)
