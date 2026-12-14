import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZTranslates
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZTranslatedFourierRecovery
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZRecursion
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZTranslatedPeriodTest
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cusp
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.FiniteFourier
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZBessel
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZTranslatedFourierRecovery
namespace LocalUniformity.Eisenstein.ZTranslates

open ZTranslatesSpec ZSeriesSpec ZFourierSpec Hyperbolic Set Filter MeasureTheory ZHeightTestSpec
open CuspSpec (elementNorm representative)
open KubSpec (Group level reduce Primitive)
open scoped BigOperators ContDiff Topology

noncomputable section
open Classical

open private phase_add norm_phase phase_integral from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
open private horizontal_continuous from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZHeightTest
open private primaryIdeal_symbol_pow characterValue_norm_le W_pow locally_differentiate_series rowSize summable_rowSize
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeries
open private primitive_rowMul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Kub
open private residue_reduce_representative reduceAt_eq_of_dvd primitive_primary_row_iff
  primitive_unit_part_congr primitive_unit_part_mul_primary primitive_ramified_row
  finite_level ramified_isCoprime ramifiedValueAt base_residue_term primaryIdeal_eq_elementIdeal
  quotientCrtEquiv_reduce primary_symbol_zero_of_not_coprime
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CuspLocalFactors
open private finite_units analyticAt_const_cpow affinePlane affinePlane_continuous
  map_affinePlane_volume squareCoordinates squareCoordinates_continuous primitiveRowsPerm
  kernelTerm_integralAction integralAction_upper embeddedSL from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cusp
open private norm_unit ramifiedRow primary_nonzero cpow_ramified
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CuspRowFactorization
open private primitiveRowsByFirst primitiveSecondResidues primitiveSecondEquiv
  translatedWeight_eq_cuspFactor translatedWeight_periodic rowMul_upperShear
  square_rowHeight_shift integerCoordinatesEquiv integral_unit_squares primitive_shift_iff
  rowPlane_integral planeFactor_ne_zero elementNorm_pos kernelTerm_zero_row
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cusp
open private norm_positive primary_associated_eq from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private summable_unweighted from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZZeta
open private cSym cSym_mul cSym_pow unit_symbol_local lambda_symbol_local
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCuspScale

private theorem norm_cuspFactor_le_one (ν : Character) (g : Group) (v : KubSpec.Row)
    (hv : Primitive v) : ‖ZCuspScaleSpec.cuspFactor g (CuspSpec.cuspCharacter ν) v‖ ≤ 1 := by
  have hJ : KubSpec.J v ^ 3 = 1 := by
    by_cases hz : v 0 = 0 ∨ v 1 = 0
    · simp [KubSpec.J, hz]
    · simpa only [KubSpec.J, ite_eq_right hz] using
        primaryIdeal_symbol_pow (fun h => hz (Or.inl h)) hv
  unfold ZCuspScaleSpec.cuspFactor
  dsimp only
  split
  · next hw =>
      let w := KubSpec.rowMul v g⁻¹
      have hw' : Primitive w := primitive_rowMul hv _
      have hν := congrArg (fun x : ℂˣ => (x : ℂ)) (congrArg ν
        (ZSeries.primary_residue_exponent.1
          (CuspSpec.toSeriesResidues (ZCuspScaleSpec.primaryResidue (w 0) hw))))
      simp only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] at hν
      rw [norm_div, norm_mul,
        Complex.norm_eq_one_of_pow_eq_one hJ (by decide),
        Complex.norm_eq_one_of_pow_eq_one (W_pow ⟨w, hw'⟩) (by decide)]
      exact le_of_eq (by
        simpa only [CuspSpec.cuspCharacter, MonoidHom.comp_apply, mul_one, div_one] using
          Complex.norm_eq_one_of_pow_eq_one hν (by decide))
  · simp

private theorem norm_localWeight_le_one (ν : Character) (g : Group) (u : Integerˣ)
    (k : ℕ) (c d : KubSpec.Residue) : ‖localWeight ν g u k c d‖ ≤ 1 := by
  unfold localWeight
  dsimp only
  split
  · next h =>
      exact norm_cuspFactor_le_one _ _ _ (Classical.choose_spec h).2.2.2
  · simp

/-- An actual primitive row can be used in place of the chosen local lift. -/
theorem localWeight_of_primitive (ν : Character) (g : Group) (u : Integerˣ) (k : ℕ)
    (c D E : Integer) (hc : IsPrimary c) (hprim : Primitive (ZCuspScaleSpec.row u k c E))
    (hE : reduce E = reduce (c * D)) :
    localWeight ν g u k (reduce c) (reduce D) =
      ZCuspScaleSpec.cuspFactor g (CuspSpec.cuspCharacter ν) (ZCuspScaleSpec.row u k c E) := by
  unfold localWeight
  dsimp only
  split
  · next he =>
      have hl := Classical.choose_spec he
      exact ZCuspScale.factor_depends_on_residue g (CuspSpec.cuspCharacter ν) u k
        _ _ c E hl.1 hc hl.2.2.2 hprim hl.2.1 (hl.2.2.1.trans
          ((map_mul reduce c D).symm.trans hE.symm))
  · next he =>
      exact (he ⟨(c, E), hc, rfl, hE.trans (map_mul reduce c D), hprim⟩).elim

/-- The test for existence of a primitive lift imposes exactly the local
ramified condition on the second component. -/
theorem exists_primitive_local_lift (u : Integerˣ) (k : ℕ) (c D : Integer)
    (hc : IsPrimary c) :
    (∃ v : Integer × Integer, IsPrimary v.1 ∧ reduce v.1 = reduce c ∧
      reduce v.2 = reduce c * reduce D ∧ Primitive (ZCuspScaleSpec.row u k v.1 v.2)) ↔
       Primitive (ZCuspScaleSpec.row u k 1 D) := by
  constructor
  · rintro ⟨⟨b, E⟩, _, _, hE, hp⟩
    have hx := ((primitive_primary_row_iff u k b E).mp hp).1
    have he : reduce E = reduce (c * D) := hE.trans (map_mul reduce c D).symm
    exact (primitive_unit_part_mul_primary u k hc D).mp
      ((primitive_unit_part_congr u k he).mp hx)
  · intro hp
    have hOne : IsPrimary (1 : Integer) := ZCuspScaleSpec.primaryElements.one_mem
    obtain ⟨E, hE, hprim⟩ := ZCuspScale.scaled_lift u k 1 D c hOne hc hp
    exact ⟨(c, E), hc, rfl, hE.trans (map_mul reduce c D), by simpa only [mul_one] using hprim⟩

private theorem localWeight_eq_ramifiedValueAt (ν : Character) (g : Group) (u : Integerˣ)
    (k : ℕ) (c D E : Integer) (hc : IsPrimary c) (hE : reduce E = reduce (c * D)) :
    localWeight ν g u k (reduce c) (reduce D) =
      ramifiedValueAt ν g u k c (reduce E) := by
  by_cases h : Primitive (ZCuspScaleSpec.row u k 1 D)
  · have hOne : IsPrimary (1 : Integer) := ZCuspScaleSpec.primaryElements.one_mem
    obtain ⟨E', hE', hp⟩ := ZCuspScale.scaled_lift u k 1 D c hOne hc h
    have hp' : Primitive (ZCuspScaleSpec.row u k c E') := by simpa only [mul_one] using hp
    rw [localWeight_of_primitive ν g u k c D E' hc hp' hE']
    unfold ramifiedValueAt
    have hex : ∃ d, reduce d = reduce E ∧ Primitive (ZCuspScaleSpec.row u k c d) :=
      ⟨E', hE'.trans hE.symm, hp'⟩
    rw [dite_eq_left hex]
    have hx := Classical.choose_spec hex
    exact ZCuspScale.factor_depends_on_residue g _ u k _ _ _ _ hc hc hp' hx.2 rfl
      (hE'.trans (hE.symm.trans hx.1.symm))
  · unfold localWeight ramifiedValueAt
    dsimp only
    rw [dite_eq_right (mt (exists_primitive_local_lift u k c D hc).mp h)]
    apply Eq.symm
    apply dite_eq_right
    rintro ⟨E', hE', hp⟩
    apply h
    apply (exists_primitive_local_lift u k c D hc).mp
    exact ⟨(c, E'), hc, rfl, hE'.trans (hE.trans (map_mul reduce c D)), hp⟩

/-- The row weight at the Chinese remainder representative, including the
primitive-row restriction. -/
theorem crt_weight (ν : Character) (g : Group) (u : Integerˣ) (k : ℕ)
    (c D X : Integer) (hc : IsPrimary c) :
    let m := ramifiedInteger ^ (k + 4)
    let v := ZCuspScaleSpec.row u k c (((u : Integer) * m) * X + c * D)
    (if Primitive v then KubSpec.J v *
      ZCuspScaleSpec.cuspFactor g (CuspSpec.cuspCharacter ν) v else 0) =
      localWeight ν g u k (reduce c) (reduce D) *
        cubicSymbol (KubSpec.primaryIdeal c) ((u : Integer) * m) *
        cubicSymbol (KubSpec.primaryIdeal c) X := by
  dsimp only
  let m := ramifiedInteger ^ (k + 4)
  let E := (u : Integer) * m * X + c * D
  have hredm : reduce m = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr ⟨ramifiedInteger ^ k, by
      dsimp only [m, level]; rw [pow_add, mul_comm]⟩)
  have hE : reduce E = reduce (c * D) := by simp [E, hredm]
  change (if Primitive (ZCuspScaleSpec.row u k c E) then _ else 0) = _
  rw [base_residue_term ZCuspScale.factor_depends_on_residue ν g u k c E hc]
  rw [← localWeight_eq_ramifiedValueAt ν g u k c D E hc hE,
    ← primaryIdeal_eq_elementIdeal c hc]
  have hmod : reduceAt c E = reduceAt c ((u : Integer) * m * X) := by
    have hz : reduceAt c c = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self c)
    simp [E, hz]
  have he : cubicSymbol (KubSpec.primaryIdeal c) E =
      cubicSymbol (KubSpec.primaryIdeal c) ((u : Integer) * m * X) :=
    Symbols.symbol_mk_eq 3 (KubSpec.primaryIdeal c) 1 E _ (by
      rw [primaryIdeal_eq_elementIdeal c hc]
      exact hmod)
  rw [he]
  change _ * cSym c (((u : Integer) * m) * X) = _
  rw [cSym_mul hc, mul_assoc]
  rfl

private theorem ramified_ne_zero : ramifiedInteger ≠ 0 := by
  intro h
  have hn := Eis.ramified_prime.2.2.2.1
  norm_num [h, normSquared] at hn

private theorem embedding_ne_zero {x : Integer} (hx : x ≠ 0) : embedding x ≠ 0 :=
  fun h => hx (embedding_injective (h.trans (map_zero embedding).symm))

private theorem level_dvd_ramified_power (k : ℕ) : level ∣ ramifiedInteger ^ (k + 4) :=
  ⟨ramifiedInteger ^ k, by rw [pow_add, mul_comm]; rfl⟩

private theorem phase_congr_quotient (u : Integerˣ) (h m x y : Integer) (hm : m ≠ 0)
    (he : reduceAt m x = reduceAt m y) :
    phase (embedding (h * x) / embedding ((u : Integer) * m)) =
      phase (embedding (h * y) / embedding ((u : Integer) * m)) := by
  obtain ⟨j, hj⟩ := (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he) : m ∣ x - y)
  have hx : x = y + m * j := by linear_combination hj
  rw [hx, mul_add, map_add, add_div, phase_add]
  have hE : embedding (h * (m * j)) / embedding ((u : Integer) * m) =
      embedding (h * j * (↑u⁻¹ : Integer)) := by
    simp only [map_mul]
    have hU : embedding (u : Integer) * embedding (↑u⁻¹ : Integer) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    apply (div_eq_iff (mul_ne_zero (embedding_ne_zero u.ne_zero) (embedding_ne_zero hm))).2
    rw [show embedding h * embedding j * embedding (↑u⁻¹ : Integer) *
        (embedding (u : Integer) * embedding m) =
        embedding h * (embedding m * embedding j) *
          (embedding (u : Integer) * embedding (↑u⁻¹ : Integer)) by ring, hU, mul_one]
  rw [hE, phase_integral, mul_one]

private theorem translated_phase (u : Integerˣ) (k : ℕ) (h j : Integer) :
    phase (embedding (h * (level * j)) /
        embedding ((u : Integer) * ramifiedInteger ^ (k + 4))) =
      phase (embedding h / embedding ((u : Integer) * ramifiedInteger ^ k) *
        embedding j) := by
  congr 1
  have hRam := embedding_ne_zero ramified_ne_zero
  have hu := embedding_ne_zero u.ne_zero
  simp only [level, pow_add, map_mul, map_pow]
  field_simp [hRam, hu]

private theorem ramified_phase_nontrivial (u : Integerˣ) (k : ℕ) (h : Integer)
    (hh : ¬ ramifiedInteger ^ k ∣ h) :
    ∃ j : Integer, phase (embedding h / embedding ((u : Integer) * ramifiedInteger ^ k)
      * embedding j) ≠ 1 := by
  by_contra! hj
  have hz := (phase_dual (embedding h / embedding ((u : Integer) * ramifiedInteger ^ k))).mp
  obtain ⟨a, ha⟩ := hz (by rintro _ ⟨j, rfl⟩; exact hj j)
  have hmul := (eq_div_iff (embedding_ne_zero (mul_ne_zero u.ne_zero
    (pow_ne_zero k ramified_ne_zero)))).mp ha
  apply hh
  refine ⟨(u : Integer) * a, embedding_injective ?_⟩
  rw [← hmul]
  simp only [map_mul]
  ring

theorem ramified_sum_conditional : ramifiedStatement := by
  intro ν g u k c h _
  let m : Integer := ramifiedInteger ^ (k + 4)
  have hm : m ≠ 0 := pow_ne_zero _ ramified_ne_zero
  let : Finite (Integer ⧸ principal m) :=
    Symbols.finite_residue ⟨principal m, fun h => hm (Ideal.span_singleton_eq_bot.mp h)⟩
  let := Fintype.ofFinite (Integer ⧸ principal m)
  let F (D : Integer) : ℂ :=
    localWeight ν g u k (reduce c) (reduce D) *
      phase (embedding (h * D) / embedding ((u : Integer) * m))
  have hF {D D' : Integer} (he : reduceAt m D = reduceAt m D') : F D = F D' := by
    dsimp [F]
    rw [show reduce D = reduce D' from reduceAt_eq_of_dvd (level_dvd_ramified_power k) he,
      phase_congr_quotient u h m D D' hm he]
  change (¬ ramifiedInteger ^ k ∣ h →
    (∑' d, F (representative m d)) / (elementNorm level : ℂ) = 0) ∧
    ‖(∑' d, F (representative m d)) / (elementNorm level : ℂ)‖ ≤ _
  constructor
  · intro hh
    obtain ⟨j, hj⟩ := ramified_phase_nontrivial u k h hh
    let e := Equiv.addRight (reduceAt m (level * j))
    let ζ := phase (embedding h / embedding ((u : Integer) * ramifiedInteger ^ k) *
      embedding j)
    have hshift (d : Integer ⧸ principal m) :
        F (representative m (e d)) = F (representative m d) * ζ := by
      rw [hF (D' := representative m d + level * j) (by
        rw [residue_reduce_representative, map_add, residue_reduce_representative]
        rfl)]
      have hr : reduce (level * j) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right ..))
      simp only [F, map_add, hr, add_zero, mul_add h, add_div, phase_add]
      rw [translated_phase, mul_assoc]
    have ht := e.tsum_eq (fun d => F (representative m d))
    simp only [hshift, tsum_mul_right] at ht
    have hzero : (∑' d, F (representative m d)) = 0 := by
      apply (mul_eq_zero.mp (show (∑' d, F (representative m d)) * (ζ - 1) = 0 by
        rw [mul_sub, mul_one, ht, sub_self])).resolve_right
      exact sub_ne_zero.mpr hj
    rw [hzero, zero_div]
  · have hn (i : ℕ) : elementNorm (ramifiedInteger ^ i) = (3 : ℝ) ^ i := by
      rw [CuspLocalFactors.elementNorm_pow, elementNorm, Eis.ramified_prime.2.2.2.1]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, show elementNorm level = 3 ^ 4 from hn 4,
      abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by positivity)).2
    calc
      _ ≤ ∑ d : Integer ⧸ principal m, ‖F (representative m d)‖ := by
        rw [tsum_fintype]
        exact norm_sum_le _ _
      _ ≤ ∑ _d : Integer ⧸ principal m, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro d _
        dsimp only [F]
        rw [norm_mul, norm_phase, mul_one]
        exact norm_localWeight_le_one _ _ _ _ _ _
      _ = (3 : ℝ) ^ k * (3 : ℝ) ^ 4 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          ← Nat.card_eq_fintype_card, Eis.norm_index m hm,
          show normSquared (embedding m) = elementNorm m from rfl, hn (k + 4), pow_add]

private abbrev ResiduesAt (m : Integer) := Integer ⧸ principal m

private theorem reduceAt_self (m : Integer) : reduceAt m m = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self m)

/-- CRT with representatives of the form u m X + c D, where m and c are
coprime. In this choice the unit cancels from the phase at the primary modulus. -/
private def crtRepresentatives (u : Integerˣ) (m c M : Integer)
    (hcop : IsCoprime m c) (hM : M = (u : Integer) * m * c) :
    ResiduesAt m × ResiduesAt c ≃ ResiduesAt M := by
  have hi : principal M = principal (m * c) := by
    change Ideal.span {M} = Ideal.span {m * c}
    rw [hM, mul_assoc, ← Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_eq_top.mpr u.isUnit, Ideal.top_mul]
  let E := (Ideal.quotEquivOfEq hi).trans (CuspLocalFactors.quotientCrtEquiv m c hcop)
  have ha := (CuspLocalFactors.isUnit_reduced_iff_coprime m c).mpr hcop
  let a := ha.unit
  have hb := (CuspLocalFactors.isUnit_reduced_iff_coprime c ((u : Integer) * m)).mpr
    (IsCoprime.mul_right ⟨0, ↑u⁻¹, by simp⟩ hcop.symm)
  let b := hb.unit
  let T := Equiv.prodCongr a.mulLeft b.mulLeft
  refine Equiv.ofBijective (fun (d, x) => reduceAt M
    ((u : Integer) * m * representative c x + c * representative m d)) ?_
  apply (E.bijective.of_comp_iff' _).mp
  convert T.bijective using 1
  funext p
  obtain ⟨d, x⟩ := p
  dsimp only [Function.comp_apply, E]
  rw [RingEquiv.trans_apply]
  change CuspLocalFactors.quotientCrtEquiv m c hcop ((Ideal.quotEquivOfEq hi)
    (Ideal.Quotient.mk (principal M) _)) = _
  rw [Ideal.quotEquivOfEq_mk, ← show reduceAt (m * c) _ = Ideal.Quotient.mk (principal (m * c)) _ from rfl,
    quotientCrtEquiv_reduce]
  change (_, _) = ((a : ResiduesAt m) * d, (b : ResiduesAt c) * x)
  rw [ha.unit_spec, hb.unit_spec]
  simp only [map_add, map_mul, reduceAt_self, mul_zero, zero_mul, zero_add, add_zero,
    residue_reduce_representative]

private theorem crt_phase (u : Integerˣ) {m c : Integer} (hm : m ≠ 0) (hc : c ≠ 0)
    (h D X : Integer) :
    phase (embedding (h * ((u : Integer) * m * X + c * D)) /
      embedding ((u : Integer) * m * c)) =
      phase (embedding (h * X) / embedding c) *
        phase (embedding (h * D) / embedding ((u : Integer) * m)) := by
  rw [mul_add, map_add, add_div, phase_add]
  congr 1 <;> congr 1 <;>
    simp only [map_mul] <;>
    field_simp [embedding_ne_zero hc, embedding_ne_zero hm, embedding_ne_zero u.ne_zero]

/-- The finite sum arising at frequency h in the translated unfolding. -/
def unfoldedModeWeight (ν : Character) (g : Group) (C h : Integer) : ℂ :=
  (∑' d : ResiduesAt (C * level),
    let D := representative (C * level) d
    let v : KubSpec.Row := ![C, D]
    (if Primitive v then KubSpec.J v * ZCuspScaleSpec.cuspFactor g (CuspSpec.cuspCharacter ν) v
      else 0) * phase (embedding (h * D) / embedding (C * level))) / (elementNorm level : ℂ)

theorem unfoldedModeWeight_eq (ν : Character) (g : Group) (u : Integerˣ) (k : ℕ)
    (c : ZFourierSpec.PrimaryModulus) (h : Integer) :
    unfoldedModeWeight ν g ((u : Integer) * ramifiedInteger ^ k * c.val) h =
      ramifiedSum ν g u k (reduce c.val) h *
        cubicSymbol (KubSpec.primaryIdeal c.val) ((u : Integer) * ramifiedInteger ^ (k + 4)) *
        ZFourierSpec.gaussSum h c := by
  let m := ramifiedInteger ^ (k + 4)
  let C := (u : Integer) * ramifiedInteger ^ k * c.val
  have hM : C * level = (u : Integer) * m * c.val := by
    dsimp only [C, level, m]
    rw [pow_add]
    ring
  have hm : m ≠ 0 := pow_ne_zero _ ramified_ne_zero
  have hMc : C * level ≠ 0 := by
    rw [hM]
    exact mul_ne_zero (mul_ne_zero u.ne_zero hm) c.property.2
  let E := crtRepresentatives u m c.val (C * level) (ramified_isCoprime c.val c.property.1).pow_left hM
  let F (d : ResiduesAt m) := localWeight ν g u k (reduce c.val) (reduce (representative m d)) *
    phase (embedding (h * representative m d) / embedding ((u : Integer) * m))
  let G (x : ResiduesAt c.val) :=
    cubicSymbol (ZFourierSpec.modulusIdeal c) (representative c.val x) *
      phase (embedding (h * representative c.val x) / embedding c.val)
  let σ := cubicSymbol (KubSpec.primaryIdeal c.val) ((u : Integer) * m)
  let : Finite (ResiduesAt m) := Symbols.finite_residue (CuspLocalFactors.elementIdeal m hm)
  let : Finite (ResiduesAt c.val) := Symbols.finite_residue (ZFourierSpec.modulusIdeal c)
  let := Fintype.ofFinite (ResiduesAt m)
  let := Fintype.ofFinite (ResiduesAt c.val)
  change unfoldedModeWeight ν g C h = (∑' d, F d) / (elementNorm level : ℂ) * σ * ∑' x, G x
  unfold unfoldedModeWeight
  rw [← E.tsum_eq]
  have hpoint (dx : ResiduesAt m × ResiduesAt c.val) :
      let D := representative (C * level) (E dx)
      let v : KubSpec.Row := ![C, D]
      (if Primitive v then KubSpec.J v * ZCuspScaleSpec.cuspFactor g (CuspSpec.cuspCharacter ν) v
        else 0) * phase (embedding (h * D) / embedding (C * level)) =
        F dx.1 * G dx.2 * σ := by
    dsimp only
    let D := representative (C * level) (E dx)
    let D' := (u : Integer) * m * representative c.val dx.2 + c.val * representative m dx.1
    have hr : reduceAt (C * level) D = reduceAt (C * level) D' :=
      residue_reduce_representative (C * level) (E dx)
    have hl := reduceAt_eq_of_dvd (dvd_mul_left level C) hr
    have hc := reduceAt_eq_of_dvd (show c.val ∣ C * level from
      ⟨(u : Integer) * m, by rw [hM, mul_comm]⟩) hr
    have hs : cubicSymbol (CuspLocalFactors.elementIdeal c.val c.property.2) D =
        cubicSymbol (CuspLocalFactors.elementIdeal c.val c.property.2) D' :=
      Symbols.symbol_mk_eq 3 _ 1 _ _ hc
    let v := ZCuspScaleSpec.row u k c.val D
    change (if Primitive v then KubSpec.J v *
      ZCuspScaleSpec.cuspFactor g (CuspSpec.cuspCharacter ν) v else 0) *
      phase (embedding (h * D) / embedding (C * level)) = _
    dsimp only [v]
    rw [base_residue_term ZCuspScale.factor_depends_on_residue ν g u k c.val D c.property.1,
      show reduce D = reduce D' from hl, hs,
      ← base_residue_term ZCuspScale.factor_depends_on_residue ν g u k c.val D' c.property.1]
    have hp : phase (embedding (h * D) / embedding (C * level)) =
        phase (embedding (h * D') / embedding (C * level)) := by
      simpa only [Units.val_one, one_mul] using
        phase_congr_quotient 1 h (C * level) D D' hMc hr
    rw [hp, hM, crt_weight ν g u k c.val _ _ c.property.1,
      crt_phase u hm c.property.2 h]
    have hI : (KubSpec.primaryIdeal c.val) = ZFourierSpec.modulusIdeal c :=
      primaryIdeal_eq_elementIdeal c.val c.property.1
    unfold F G σ
    rw [hI]
    ring
  simp_rw [hpoint]
  rw [tsum_mul_right, tsum_fintype, Fintype.sum_prod_type, tsum_fintype, tsum_fintype]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  ring

private abbrev primaryResidueGroup : CommGroup primaryResidues where
  __ := (inferInstance : CommMonoid primaryResidues)
  inv r := r ^ 2
  inv_mul_cancel r := by
    change r ^ 2 * r = 1
    rw [← pow_succ]
    exact ZSeries.primary_residue_exponent.1 r

private def primaryCharacters : AddChar (Additive primaryResidues) ℂ ≃ Character := by
  let := primaryResidueGroup
  exact AddChar.toMonoidHomEquiv.trans MonoidHom.toHomUnitsMulEquiv.toEquiv

private theorem finite_primaryResidues : Finite primaryResidues := by
  let : Finite KubSpec.Residue := finite_level
  exact Finite.of_injective Subtype.val Subtype.val_injective

private theorem finite_character : Finite Character := by
  let := primaryResidueGroup
  let := finite_primaryResidues
  exact Finite.of_equiv _ primaryCharacters

/-- Expand a bounded function on primary residues in the very same characters
that index the unshifted Dirichlet series. Each Fourier weight is bounded by
the original supremum. -/
theorem primary_character_expansion (f : primaryResidues → ℂ) (B : ℝ)
    (hB : ∀ r, ‖f r‖ ≤ B) :
    ∃ w : Character → ℂ, (∀ ν, ‖w ν‖ ≤ B) ∧
      ∀ r, f r = ∑' ν : Character, w ν * (ν r : ℂ) := by
  let := primaryResidueGroup
  let := finite_primaryResidues
  let := Fintype.ofFinite (Additive primaryResidues)
  let f' : Additive primaryResidues → ℂ := fun x => f x.toMul
  let e := primaryCharacters
  let w : Character → ℂ := fun ν => FiniteFourierSpec.coefficient f' (e.symm ν)
  refine ⟨w, ?_, ?_⟩
  · intro ν
    let χ := e.symm ν
    change ‖𝔼 x : Additive primaryResidues, f' x * star (χ x)‖ ≤ B
    refine (RCLike.norm_expect_le (K := ℝ)).trans ?_
    calc
      _ ≤ 𝔼 _x : Additive primaryResidues, B := by
        apply Finset.expect_le_expect
        intro x _
        simpa [norm_mul, χ.norm_apply x, f'] using hB x.toMul
      _ = B := Fintype.expect_const B
  · intro r
    rw [← e.tsum_eq]
    simp only [w, Equiv.symm_apply_apply, tsum_fintype]
    have h (χ : AddChar (Additive primaryResidues) ℂ) :
        (e χ r : ℂ) = χ (Additive.ofMul r) := rfl
    simp_rw [h]
    exact FiniteFourier.inversion f' (Additive.ofMul r)

/-- The series weight at the pole makes the ramified estimate geometrically
summable, even if the ramified valuation of the frequency is unbounded. -/
theorem weighted_ramified_sum_bound (ν : Character) (g : Group) (u : Integerˣ)
    (k : ℕ) (c h : Integer) (hc : IsPrimary c) :
    ‖(3 : ℂ) ^ (-criticalParameter * (k : ℂ)) * ramifiedSum ν g u k (reduce c) h‖ ≤
      ((3 : ℝ) ^ (-1 / 3 : ℝ)) ^ k := by
  have he : ‖(3 : ℂ) ^ (-criticalParameter * (k : ℂ))‖ =
      (3 : ℝ) ^ (-(4 / 3 : ℝ) * k) := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    congr 1
    simp [criticalParameter, Complex.mul_re]
  rw [norm_mul, he]
  calc
    _ ≤ (3 : ℝ) ^ (-(4 / 3 : ℝ) * k) * (3 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left (ramified_sum_conditional ν g u k c h hc).2 (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast (3 : ℝ) k, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
        ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1
      ring

private theorem supplementary_congr (u : Integerˣ) (k : ℕ) {c c' : Integer}
    (hc : IsPrimary c) (hc' : IsPrimary c') (hred : reduce c = reduce c') :
    cubicSymbol (KubSpec.primaryIdeal c) ((u : Integer) * ramifiedInteger ^ k) =
      cubicSymbol (KubSpec.primaryIdeal c') ((u : Integer) * ramifiedInteger ^ k) := by
  change cSym c ((u : Integer) * ramifiedInteger ^ k) =
    cSym c' ((u : Integer) * ramifiedInteger ^ k)
  rw [cSym_mul hc, cSym_mul hc', cSym_pow hc, cSym_pow hc',
    unit_symbol_local Kub.ratio_depends_on_residue u hc hc' hred,
    lambda_symbol_local Kub.ratio_depends_on_residue hc hc' hred]

private theorem norm_supplementary (u : Integerˣ) (k : ℕ) {c : Integer}
    (hc : IsPrimary c) :
    ‖cubicSymbol (KubSpec.primaryIdeal c) ((u : Integer) * ramifiedInteger ^ k)‖ = 1 := by
  have hcop : IsCoprime c ((u : Integer) * ramifiedInteger ^ k) := by
    apply IsCoprime.mul_right
    · exact ⟨0, ↑u⁻¹, by simp⟩
    · exact (ramified_isCoprime c hc).symm.pow_right
  exact Complex.norm_eq_one_of_pow_eq_one
    (primaryIdeal_symbol_pow (CuspLocalFactors.primary_ne_zero hc) hcop) (by decide)

/-- The local factor times the supplementary symbol has a bounded expansion
at the residue. Division by q_R is part of the ramified sum. -/
theorem expanded_ramified_supplement (ν : Character) (g : Group) (u : Integerˣ)
    (k : ℕ) (h : Integer) :
    ∃ w : Character → ℂ,
      (∀ ν', ‖w ν'‖ ≤ ((3 : ℝ) ^ (-1 / 3 : ℝ)) ^ k) ∧
      ∀ c : Integer, IsPrimary c →
        (3 : ℂ) ^ (-criticalParameter * (k : ℂ)) * ramifiedSum ν g u k (reduce c) h *
          cubicSymbol (KubSpec.primaryIdeal c) ((u : Integer) * ramifiedInteger ^ (k + 4)) =
          ∑' ν' : Character, w ν' * characterValue ν' c := by
  let F (c : Integer) :=
    (3 : ℂ) ^ (-criticalParameter * (k : ℂ)) * ramifiedSum ν g u k (reduce c) h *
      cubicSymbol (KubSpec.primaryIdeal c) ((u : Integer) * ramifiedInteger ^ (k + 4))
  let f (r : primaryResidues) :=
    if hr : ∃ c : Integer, IsPrimary c ∧ reduce c = r.val then F (Classical.choose hr) else 0
  have hF (c : Integer) (hc : IsPrimary c) : ‖F c‖ ≤ ((3 : ℝ) ^ (-1 / 3 : ℝ)) ^ k := by
    dsimp only [F]
    rw [norm_mul, norm_supplementary u (k + 4) hc, mul_one]
    exact weighted_ramified_sum_bound ν g u k c h hc
  rcases primary_character_expansion f _ (fun r => by
    unfold f
    split
    · next hr => exact hF _ (Classical.choose_spec hr).1
    · simpa using pow_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _) k) with ⟨w, hw, he⟩
  refine ⟨w, hw, fun c hc => ?_⟩
  have hr : ∃ a : Integer, IsPrimary a ∧ reduce a = (primaryClass c hc).val := ⟨c, hc, rfl⟩
  have hf : f (primaryClass c hc) = F c := by
    unfold f
    rw [dite_eq_left hr]
    have hh : reduce (Classical.choose hr) = reduce c := (Classical.choose_spec hr).2
    dsimp only [F]
    rw [hh, supplementary_congr u (k + 4) (Classical.choose_spec hr).1 hc hh]
  change F c = _
  rw [← hf, he (primaryClass c hc)]
  simp only [characterValue, dite_eq_left hc]

/-- All contributing ramified exponents are included in this range for h ≠ 0. -/
def ramifiedCutoff (h : Integer) : ℕ := multiplicity ramifiedInteger h + 1

theorem ramified_sum_eq_zero_above_cutoff (ν : Character) (g : Group) (u : Integerˣ)
    (k : ℕ) (c h : Integer) (hc : IsPrimary c) (hh : h ≠ 0) (hk : ramifiedCutoff h ≤ k) :
    ramifiedSum ν g u k (reduce c) h = 0 := by
  have hp : Prime ramifiedInteger := (Ideal.span_singleton_prime ramified_ne_zero).mp
    Eis.ramified_prime.2.2.2.2.1
  exact (ramified_sum_conditional ν g u k c h hc).1
    ((FiniteMultiplicity.of_prime_left hp hh).not_pow_dvd_of_multiplicity_lt hk)

/-- The arithmetic coefficient assembled from the translated local sums
satisfies the same uniform support and bound as the unshifted coefficients. -/
theorem assembled_coefficients_bound (hsupp : ZRecursionSpec.supportStatement) :
    ∃ C ≥ (0 : ℝ), ∀ (ν : Character) (g : Group),
      ∃ w : Integerˣ → ℕ → Character → Integer → ℂ,
        (∀ (u : Integerˣ) (k : ℕ) (h : Integer) (c : ZFourierSpec.PrimaryModulus),
          (3 : ℂ) ^ (-criticalParameter * (k : ℂ)) *
              unfoldedModeWeight ν g ((u : Integer) * ramifiedInteger ^ k * c.val) h =
            (∑' ν' : Character, w u k ν' h * characterValue ν' c.val) *
              ZFourierSpec.gaussSum h c) ∧
        CoefficientBound C (fun h =>
          ∑ k ∈ Finset.range (ramifiedCutoff h), ∑' u : Integerˣ, ∑' ν' : Character,
            w u k ν' h * ZRecursionSpec.d ν' h) := by
  let ι := Integerˣ × Character
  let := finite_units
  let := finite_character
  let := Fintype.ofFinite Integerˣ
  let := Fintype.ofFinite Character
  let : Fintype ι := inferInstanceAs (Fintype (Integerˣ × Character))
  let W (ν : Character) (g : Group) (u : Integerˣ) (k : ℕ) (ν' : Character) (h : Integer) :=
    Classical.choose (expanded_ramified_supplement ν g u k h) ν'
  let ρ : ℝ := (3 : ℝ) ^ (-1 / 3 : ℝ)
  have hρ : 0 ≤ ρ := by positivity
  have hρ₁ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  -- The uniform constant is the sum of the geometric upper bounds, times
  -- the uniform constant from the unshifted series.
  rcases hsupp with ⟨hs, A, hA, hbase, hbound⟩
  let M : ℝ := (Fintype.card ι : ℝ) * A
  let S : ℝ := ∑' k : ℕ, ρ ^ k
  refine ⟨M * S, mul_nonneg (by positivity) (tsum_nonneg (fun k => pow_nonneg hρ k)), ?_⟩
  intro ν g
  refine ⟨W ν g, ?_, ?_⟩
  · intro u k h c
    rw [unfoldedModeWeight_eq, ← mul_assoc, ← mul_assoc]
    exact congrArg (· * ZFourierSpec.gaussSum h c)
      ((Classical.choose_spec (expanded_ramified_supplement ν g u k h)).2 c.val c.property.1)
  · constructor
    · intro h hh hn
      simp [fun ν' => hs ν' h hh hn]
    · intro u m n b hn hsf hb
      let h := (u : Integer) * ramifiedInteger ^ m * n * b ^ 3
      let L : ℝ := (3 : ℝ) ^ (m / 6 : ℝ) * ‖embedding b‖
      have hL : 0 ≤ L := by positivity
      have hM : 0 ≤ M := by positivity
      have hd (i : ι) : ‖ZRecursionSpec.d i.2 h‖ ≤ A * L := by
        simpa only [h, L, mul_assoc] using hbound i.2 u m n b hn hsf hb
      change ‖∑ k ∈ Finset.range (ramifiedCutoff h), ∑' v : Integerˣ, ∑' ν' : Character,
        W ν g v k ν' h * ZRecursionSpec.d ν' h‖ ≤ M * S * _ * _
      have he (k : ℕ) : (∑' v : Integerˣ, ∑' ν' : Character,
          W ν g v k ν' h * ZRecursionSpec.d ν' h) =
          ∑ i : ι, W ν g i.1 k i.2 h * ZRecursionSpec.d i.2 h := by
        rw [Fintype.sum_prod_type]
        simp only [tsum_fintype]
      simp_rw [he]
      calc
        _ ≤ ∑ k ∈ Finset.range (ramifiedCutoff h), M * L * ρ ^ k := by
          refine (norm_sum_le ..).trans (Finset.sum_le_sum fun k _ => ?_)
          refine (norm_sum_le ..).trans ?_
          calc
            _ ≤ ∑ _i : ι, ρ ^ k * (A * L) := by
              apply Finset.sum_le_sum
              intro i _
              rw [norm_mul]
              exact mul_le_mul
                ((Classical.choose_spec (expanded_ramified_supplement ν g i.1 k h)).1 i.2)
                (hd i) (norm_nonneg _) (pow_nonneg hρ k)
            _ = _ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              unfold M
              ring
        _ = M * L * ∑ k ∈ Finset.range (ramifiedCutoff h), ρ ^ k := (Finset.mul_sum ..).symm
        _ ≤ M * L * S := mul_le_mul_of_nonneg_left
          ((summable_geometric_of_lt_one hρ hρ₁).sum_le_tsum (Finset.range (ramifiedCutoff h))
            (fun k _ => pow_nonneg hρ k)) (mul_nonneg hM hL)
        _ = _ := by unfold L; ring

/-- The support estimate is polynomial in the Euclidean frequency. -/
theorem coefficient_bound_by_norm (C : ℝ) (hC : 0 ≤ C) (a : Integer → ℂ)
    (ha : CoefficientBound C a) (h : NonzeroIndex) :
    ‖a h.val‖ ≤ C * (elementNorm h.val) ^ (1 / 6 : ℝ) := by
  by_cases hs : ZRecursionSpec.IsSupportedIndex h.val
  · obtain ⟨u, m, n, b, hn, hs, hb, he⟩ := hs
    have hqn : 1 ≤ elementNorm n := by
      rw [elementNorm, (embedding_norm n).1]
      exact_mod_cast norm_positive (CuspLocalFactors.primary_ne_zero hn)
    have hq : (3 : ℝ) ^ m * ‖embedding b‖ ^ 6 ≤ elementNorm h.val := by
      rw [he, CuspLocalFactors.elementNorm_mul, CuspLocalFactors.elementNorm_mul,
        CuspLocalFactors.elementNorm_mul, norm_unit, one_mul, CuspLocalFactors.elementNorm_pow,
        CuspLocalFactors.elementNorm_pow,
        show elementNorm ramifiedInteger = 3 from Eis.ramified_prime.2.2.2.1]
      dsimp only [elementNorm, normSquared]
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hqn) (by positivity)
    have hpow := Real.rpow_le_rpow (by positivity) hq (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_natCast_mul (norm_nonneg (embedding b)),
      show ((6 : ℕ) : ℝ) * (1 / 6) = 1 by norm_num, Real.rpow_one] at hpow
    rw [he]
    refine (ha.2 u m n b hn hs hb).trans ?_
    simpa only [he, div_eq_mul_inv, one_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left hpow hC
  · rw [ha.1 h.val h.property hs, norm_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (by unfold elementNorm normSquared; positivity) _)

/-- Each mode has period R times the Eisenstein lattice. -/
theorem mode_periodic (h t : Integer) (p : Coordinates) :
    mode h (translate (level * t) p) = mode h p := by
  have hheight : translate (level * t) p 2 = p 2 := rfl
  have hhorizontal : horizontal (translate (level * t) p) =
      horizontal p + embedding (level * t) := by
    apply Complex.ext <;> rfl
  have hfreq : frequency h * embedding (level * t) = embedding (h * t) := by
    unfold frequency
    rw [map_mul, map_mul]
    have hR : embedding level ≠ 0 := embedding_ne_zero (pow_ne_zero _ ramified_ne_zero)
    field_simp [hR]
  rw [mode, mode, hheight, hhorizontal, mul_add, phase_add, hfreq, phase_integral, mul_one]

theorem series_periodic (a : Integer → ℂ) (t : Integer) (p : Coordinates) :
    (∑' h : NonzeroIndex, a h.val * mode h.val (translate (level * t) p)) =
      ∑' h : NonzeroIndex, a h.val * mode h.val p := by
  simp only [mode_periodic]

theorem mode_smooth (h : NonzeroIndex) : ContDiffOn ℝ ∞ (mode h.val) upper := by
  let t : ℝ := 4 * Real.pi * ‖frequency h.val / lambda‖
  have hR : embedding level ≠ 0 := embedding_ne_zero (pow_ne_zero _ ramified_ne_zero)
  have hRam : lambda ≠ 0 := Eis.ramified_prime.2.1 ▸ embedding_ne_zero ramified_ne_zero
  have ht : 0 < t := mul_pos (by positivity) (norm_pos_iff.mpr
    (div_ne_zero (div_ne_zero (embedding_ne_zero h.property) hR) hRam))
  have hK := Bessel.regularity.2.1 (1 / 3)
  have hB : ContDiffOn ℝ ∞ (fun p : Coordinates => BesselSpec.K (1 / 3) (t * p 2)) upper := by
    have hinner : ContDiff ℝ ∞ (fun p : Coordinates => t * p 2) := by fun_prop
    exact hK.comp hinner.contDiffOn (fun p hp => mul_pos ht hp)
  have hz (p : Coordinates) : horizontal p = (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [horizontal, Complex.mul_re, Complex.mul_im]
  have hcast (i : Fin 3) : ContDiff ℝ ∞ (fun p : Coordinates => (p i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ _ i)
  have hhor : ContDiff ℝ ∞ horizontal := by
    rw [show horizontal = _ from funext hz]
    exact (hcast 0).add ((hcast 1).mul contDiff_const)
  let z (p : Coordinates) := frequency h.val * horizontal p / lambda
  have hz' : ContDiff ℝ ∞ z := (contDiff_const.mul hhor).div_const _
  have hre : ContDiff ℝ ∞ (fun p => (z p).re) := Complex.reCLM.contDiff.comp hz'
  have harg : ContDiff ℝ ∞ (fun p => (2 * Real.pi) * ((z p).re + (z p).re)) :=
    contDiff_const.mul (hre.add hre)
  have hphase : ContDiff ℝ ∞ (fun p : Coordinates => phase (frequency h.val * horizontal p)) := by
    unfold phase trace additivePhase
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
    exact ((Complex.ofRealCLM.contDiff.comp harg).mul contDiff_const).cexp
  exact (((hcast 2).contDiffOn.mul hB).mul hphase.contDiffOn)


/-- Once all derivative majorants are available, differentiation of the
series is local on open balls of positive height. -/
theorem smooth_series_of_derivative_majorants (a : Integer → ℂ) (ha : DerivativesSummable a) :
    ContDiffOn ℝ ∞ (fun p => ∑' h : NonzeroIndex, a h.val * mode h.val p) upper ∧
      ∀ n (p : Coordinates), p ∈ upper →
        iteratedFDeriv ℝ n (fun q => ∑' h : NonzeroIndex, a h.val * mode h.val q) p =
          ∑' h : NonzeroIndex, iteratedFDeriv ℝ n (fun q => a h.val * mode h.val q) p := by
  have hlocal (p : Coordinates) (hp : p ∈ upper) :
      ∃ B, IsOpen B ∧ p ∈ B ∧
        ContDiffOn ℝ ∞ (fun q => ∑' h : NonzeroIndex, a h.val * mode h.val q) B ∧
        ∀ n (q : Coordinates), q ∈ B →
          iteratedFDeriv ℝ n (fun q => ∑' h : NonzeroIndex, a h.val * mode h.val q) q =
            ∑' h : NonzeroIndex, iteratedFDeriv ℝ n (fun q => a h.val * mode h.val q) q := by
    let ε := p 2 / 2
    have hε : 0 < ε := half_pos hp
    have ho : IsOpen {q : Coordinates | ε < q 2} :=
      isOpen_lt continuous_const (continuous_apply 2)
    have hpε : p ∈ {q : Coordinates | ε < q 2} := by
      change p 2 / 2 < p 2
      exact half_lt_self hp
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hpε)
    choose b hb hbnd using ha ε hε
    have hup : Metric.ball p r ⊆ upper := fun _ h => hε.trans (hsub h)
    have hsm (i : NonzeroIndex) :
        ContDiffOn ℝ ∞ (fun q : Coordinates => a i.val * mode i.val q) (Metric.ball p r) :=
      contDiffOn_const.mul ((mode_smooth i).mono hup)
    exact ⟨Metric.ball p r, Metric.isOpen_ball, Metric.mem_ball_self hr,
      locally_differentiate_series _ _ Metric.isOpen_ball (convex_ball _ _).isPreconnected
        hsm b hb (fun n i q hq => hbnd n i q (le_of_lt (hsub hq)))⟩
  constructor
  · intro p hp
    obtain ⟨B, ho, hm, hs, _⟩ := hlocal p hp
    exact (hs.contDiffAt (ho.mem_nhds hm)).contDiffWithinAt
  · intro n p hp
    obtain ⟨B, _, hm, _, h⟩ := hlocal p hp
    exact h n p hm

/-- The residue of the translated horizontal mean has its complete height
dependence determined by the regularized mean at height one. -/
theorem translated_mean_residue (ν : Character) (g : Group) :
    ∃ N : ℂ → ℂ, CuspSpec.IsMeanNumerator (CuspSpec.average ν .base g 1) N ∧
      ∀ y > (0 : ℝ), ∃ Ny : ℂ → ℂ,
        CuspSpec.IsMeanNumerator (CuspSpec.average ν .base g y) Ny ∧
          Ny criticalParameter = N criticalParameter * (y : ℂ) ^ (2 - criticalParameter) := by
  obtain ⟨N, hN, hN₀⟩ := Cusp.continuation ν .base g 1 zero_lt_one
  let C := CuspSpec.constantCoefficient ν .base g
  refine ⟨N, ⟨hN, hN₀⟩, ?_⟩
  intro y hy
  let Ny (s : ℂ) := (s - criticalParameter) * C * (y : ℂ) ^ s +
    (N s - (s - criticalParameter) * C) * (y : ℂ) ^ (2 - s)
  have hy₀ := Complex.ofReal_ne_zero.mpr hy.ne'
  refine ⟨Ny, ⟨?_, ?_⟩, ?_⟩
  · intro s hs
    have hlinear : AnalyticAt ℂ (fun z => (z - criticalParameter) * C) s :=
      (analyticAt_id.sub analyticAt_const).mul analyticAt_const
    exact (hlinear.mul (analyticAt_const_cpow hy₀ analyticAt_id)).add
      (((hN s hs).sub hlinear).mul
        (analyticAt_const_cpow hy₀ (analyticAt_const.sub analyticAt_id)))
  · intro s hs
    have h1 := Cusp.factorization ν .base g 1 s zero_lt_one hs
    have hy' := Cusp.factorization ν .base g y s hy hs
    rw [show CuspSpec.planeFactor y s = CuspSpec.planeFactor 1 s *
        (y : ℂ) ^ (2 - s) by
      unfold CuspSpec.planeFactor
      simp only [Complex.ofReal_one, Complex.one_cpow, mul_one]
      ring] at hy'
    dsimp only [Ny]
    rw [hN₀ s hs, h1, hy']
    simp only [C, Complex.ofReal_one, Complex.one_cpow, mul_one]
    ring
  · simp [Ny]

private def besselHeight (y : ℝ) : ℂ := (y : ℂ) * BesselSpec.K (1 / 3) y

private theorem besselHeight_smooth : ContDiffOn ℝ ∞ besselHeight (Set.Ioi 0) :=
  Complex.ofRealCLM.contDiff.contDiffOn.mul (Bessel.regularity.2.1 (1 / 3))

private theorem derivative_ofReal (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ => (y : ℂ)) x =
      Complex.ofReal (iteratedDeriv n (fun y : ℝ => y) x) := by
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  have ho := Complex.ofRealCLM.iteratedFDeriv_comp_left
    (f := fun y : ℝ => y) (contDiffAt_id : ContDiffAt ℝ (n : ℕ∞ω) id x) le_rfl
  exact congrArg (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ) ℂ =>
    f (fun _ => 1)) ho

private theorem besselHeight_large (n : ℕ) :
    ∃ C > (0 : ℝ), ∀ x ≥ 1, ‖iteratedDeriv n besselHeight x‖ ≤ C * Real.exp (-x / 2) := by
  choose B hB hdec using Bessel.decay (1 / 3 : ℂ)
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * 3 * B (n - i),
    Finset.sum_pos (fun i hi => by
      have hc : 0 < n.choose i := Nat.choose_pos (by simpa using hi)
      exact mul_pos (mul_pos (by exact_mod_cast hc) (by norm_num)) (hB _)) ⟨0, by simp⟩, ?_⟩
  intro x hx
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hsm : ContDiffAt ℝ (n : ℕ∞ω) (BesselSpec.K (1 / 3)) x :=
    ((Bessel.regularity.2.1 (1 / 3)).contDiffAt (Ioi_mem_nhds hx₀)).of_le (by simp)
  have hexp : x + 1 ≤ 3 * Real.exp (x / 2) := by
    have h₁ : x / 2 ≤ Real.exp (x / 2) := (Real.add_one_le_exp (x / 2)).trans' (by linarith)
    have h₂ : 1 ≤ Real.exp (x / 2) := Real.one_le_exp (by linarith)
    linarith
  unfold besselHeight
  have hc : ContDiffAt ℝ (n : ℕ∞ω) (fun y : ℝ => (y : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt
  rw [iteratedDeriv_fun_mul hc hsm, Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' : ‖iteratedDeriv i (fun y : ℝ => (y : ℂ)) x‖ ≤ x + 1 := by
    rw [derivative_ofReal, Complex.norm_real, iteratedDeriv_fun_id]
    split
    · rw [Real.norm_of_nonneg hx₀.le]
      linarith
    · split <;> simp <;> linarith
  rw [norm_mul, norm_mul, norm_natCast]
  calc
    _ ≤ (n.choose i : ℝ) * (3 * Real.exp (x / 2)) * (B (n - i) * Real.exp (-x)) := by
      gcongr
      · exact hi'.trans hexp
      · exact hdec _ x hx
    _ = _ := by
      rw [show (n.choose i : ℝ) * (3 * Real.exp (x / 2)) * (B (n - i) * Real.exp (-x)) =
        (n.choose i : ℝ) * 3 * B (n - i) * (Real.exp (x / 2) * Real.exp (-x)) by ring,
        ← Real.exp_add, show x / 2 + -x = -x / 2 by ring]

private theorem besselHeight_decay (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x ≥ δ, ‖iteratedDeriv n besselHeight x‖ ≤ C * Real.exp (-x / 2) := by
  obtain ⟨A, hA, hlarge⟩ := besselHeight_large n
  have hcont : ContinuousOn (fun x => ‖iteratedDeriv n besselHeight x‖ * Real.exp (x / 2))
      (Set.Icc δ 1) := by
    intro x hx
    have hs := besselHeight_smooth.contDiffAt (Ioi_mem_nhds (hδ.trans_le hx.1))
    have hd : ContinuousAt (iteratedDeriv n besselHeight) x := by
      rw [iteratedDeriv_eq_equiv_comp]
      exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin n) ℂ).symm.continuous.continuousAt.comp
        (hs.continuousAt_iteratedFDeriv (by simp))
    exact (hd.norm.mul (by fun_prop)).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hcont
  refine ⟨max A B, hA.le.trans (le_max_left ..), fun x hx => ?_⟩
  by_cases h : 1 ≤ x
  · exact (hlarge x h).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_nonneg _))
  · have hb := hB (Set.mem_image_of_mem _ (show x ∈ Set.Icc δ 1 from ⟨hx, le_of_not_ge h⟩))
    calc
      _ = (‖iteratedDeriv n besselHeight x‖ * Real.exp (x / 2)) * Real.exp (-x / 2) := by
        rw [mul_assoc, ← Real.exp_add, show x / 2 + -x / 2 = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb.trans (le_max_right ..)) (Real.exp_nonneg _)

private theorem norm_iterated_comp_linear {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F) {f : F → G} {s : Set F} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (p : E) (hp : L p ∈ s) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (f ∘ L) p‖ ≤ ‖iteratedFDeriv ℝ n f (L p)‖ * ‖L‖ ^ n := by
  have ht : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
  have hfp := (hf.contDiffAt (hs.mem_nhds hp)).of_le (show (n : ℕ∞ω) ≤ ∞ by simp)
  have hfc := (hf.comp_continuousLinearMap L).contDiffAt (ht.mem_nhds hp)
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv ht.uniqueDiffOn (hfc.of_le (by simp)) hp,
    L.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn ht.uniqueDiffOn hp (by simp),
    iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn hfp hp]
  simpa using (iteratedFDeriv ℝ n f (L p)).norm_compContinuousLinearMap_le (fun _ => L)

private def heightLinear : Coordinates →L[ℝ] ℝ := ContinuousLinearMap.proj 2

private def horizontalLinear : Coordinates →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0) +
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj 1)

private theorem horizontalLinear_apply (p : Coordinates) : horizontalLinear p = horizontal p := by
  apply Complex.ext <;> simp [horizontalLinear, horizontal, Complex.mul_re, Complex.mul_im]

private def phaseLinear (w : ℂ) : Coordinates →L[ℝ] ℂ :=
  (Complex.I • Complex.ofRealCLM).comp
    ((4 * Real.pi) • (Complex.reCLM.comp ((w / lambda) • horizontalLinear)))

private theorem phaseLinear_exp (w : ℂ) (p : Coordinates) :
    Complex.exp (phaseLinear w p) = phase (w * horizontal p) := by
  unfold phase trace additivePhase
  simp only [phaseLinear, ContinuousLinearMap.comp_apply, smul_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, horizontalLinear_apply, Complex.reCLM_apply,
    Complex.star_def, Complex.add_re, Complex.conj_re]
  congr 1
  rw [div_mul_eq_mul_div]
  push_cast
  ring

private theorem phaseLinear_norm (w : ℂ) :
    ‖phaseLinear w‖ ≤ (‖Complex.I • Complex.ofRealCLM‖ *
      (‖(4 * Real.pi : ℝ)‖ * (‖Complex.reCLM‖ *
        (‖horizontalLinear‖ / ‖lambda‖)))) * ‖w‖ := by
  unfold phaseLinear
  calc
    _ ≤ ‖Complex.I • Complex.ofRealCLM‖ *
        (‖(4 * Real.pi : ℝ)‖ * (‖Complex.reCLM‖ * (‖w / lambda‖ * ‖horizontalLinear‖))) := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      simp only [norm_smul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((Complex.reCLM.opNorm_comp_le ((w / lambda) • horizontalLinear)).trans_eq
          (by rw [norm_smul])) (norm_nonneg _)) (by positivity)
    _ = _ := by rw [norm_div]; ring

private theorem phase_derivative_bound (w : ℂ) (p : Coordinates) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun q => phase (w * horizontal q)) p‖ ≤ ‖phaseLinear w‖ ^ n := by
  simp_rw [← phaseLinear_exp]
  have he : ContDiff ℝ ∞ Complex.exp := (Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ
  have hb := norm_iterated_comp_linear (phaseLinear w) isOpen_univ he.contDiffOn p
    (Set.mem_univ _) n
  have hn : ‖iteratedFDeriv ℝ n Complex.exp (phaseLinear w p)‖ ≤ 1 := by
    calc
      _ ≤ ‖iteratedFDeriv ℂ n Complex.exp (phaseLinear w p)‖ :=
        by
          have hs : ContDiffAt ℂ (n : ℕ∞ω) Complex.exp (phaseLinear w p) :=
            Complex.contDiff_exp.contDiffAt
          rw [← hs.restrictScalars_iteratedFDeriv (𝕜 := ℝ)]
          rfl
      _ = _ := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Complex.iter_deriv_exp,
          phaseLinear_exp, norm_phase]
  exact hb.trans (by simpa using mul_le_mul_of_nonneg_right hn (pow_nonneg (norm_nonneg _) n))

private theorem embedding_norm_ge_one (h : NonzeroIndex) : 1 ≤ ‖embedding h.val‖ := by
  have hn : (1 : ℝ) ≤ (h.val.norm : ℝ) := by exact_mod_cast norm_positive h.property
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [one_pow]
  change 1 ≤ normSquared (embedding h.val)
  rwa [(embedding_norm h.val).1]

private theorem mode_derivative_bound (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∃ D ≥ (0 : ℝ), ∃ c > (0 : ℝ), ∀ (h : NonzeroIndex) (p : Coordinates), ε ≤ p 2 →
      ‖iteratedFDeriv ℝ n (mode h.val) p‖ ≤
        D * ‖embedding h.val‖ ^ n * Real.exp (-c * ‖embedding h.val‖) := by
  let κ : ℝ := 4 * Real.pi / (‖embedding level‖ * ‖lambda‖)
  have hR : embedding level ≠ 0 := embedding_ne_zero (pow_ne_zero _ ramified_ne_zero)
  have hRam : lambda ≠ 0 := Eis.ramified_prime.2.1 ▸ embedding_ne_zero ramified_ne_zero
  have hκ : 0 < κ :=
    div_pos (by positivity) (mul_pos (norm_pos_iff.mpr hR) (norm_pos_iff.mpr hRam))
  let δ := κ * ε
  have hδ : 0 < δ := mul_pos hκ hε
  choose B hB hb using besselHeight_decay δ hδ
  let P : ℝ := ‖Complex.I • Complex.ofRealCLM‖ * (‖(4 * Real.pi : ℝ)‖ *
    (‖Complex.reCLM‖ * (‖horizontalLinear‖ / ‖lambda‖))) / ‖embedding level‖
  let A (i : ℕ) := B i * (κ * ‖heightLinear‖) ^ i
  let D := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * P ^ (n - i)
  have hP : 0 ≤ P := by positivity
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (hB i) (by positivity)))
      (pow_nonneg hP _)
  refine ⟨κ⁻¹ * D, mul_nonneg (inv_nonneg.mpr hκ.le) hD, δ / 2, half_pos hδ, ?_⟩
  intro h p hp
  let r := ‖embedding h.val‖
  have hr : 1 ≤ r := embedding_norm_ge_one h
  have hr₀ := zero_lt_one.trans_le hr
  let t := κ * r
  have ht : 0 < t := mul_pos hκ hr₀
  have hteq : 4 * Real.pi * ‖frequency h.val / lambda‖ = t := by
    simp only [frequency, norm_div, κ, t, r]
    ring
  let L := t • heightLinear
  let f : Coordinates → ℂ := besselHeight ∘ L
  let g : Coordinates → ℂ := fun q => phase (frequency h.val * horizontal q)
  have hL (q : Coordinates) : L q = t * q 2 := rfl
  have hp₀ : 0 < p 2 := hε.trans_le hp
  have hU : IsOpen upper := isOpen_lt continuous_const (continuous_apply 2)
  have hf : ContDiffOn ℝ ∞ f upper :=
    (besselHeight_smooth.comp_continuousLinearMap L).mono fun q hq => mul_pos ht hq
  have hg : ContDiff ℝ ∞ g := by
    change ContDiff ℝ ∞ (fun q => phase (frequency h.val * horizontal q))
    simp_rw [← phaseLinear_exp]
    exact ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp
      (phaseLinear _).contDiff
  have hfbound (i : ℕ) :
      ‖iteratedFDeriv ℝ i f p‖ ≤ A i * r ^ i * Real.exp (-(δ / 2) * r) := by
    have harg : δ ≤ L p := by
      rw [hL]
      dsimp only [δ, t]
      exact mul_le_mul_of_nonneg_left
        (hp.trans (le_mul_of_one_le_left hp₀.le hr)) hκ.le |>.trans_eq (by ring)
    have hb' := hb i (L p) harg
    have hex : Real.exp (-(L p) / 2) ≤ Real.exp (-(δ / 2) * r) := by
      rw [Real.exp_le_exp, hL]
      dsimp only [t, δ]
      nlinarith [mul_nonneg (mul_nonneg hκ.le hr₀.le) (sub_nonneg.mpr hp)]
    have he := norm_iterated_comp_linear L isOpen_Ioi besselHeight_smooth p
      (show 0 < L p by linarith) i
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at he
    calc
      _ ≤ (B i * Real.exp (-(δ / 2) * r)) * ‖L‖ ^ i :=
        he.trans (mul_le_mul_of_nonneg_right
          (hb'.trans (mul_le_mul_of_nonneg_left hex (hB i))) (pow_nonneg (norm_nonneg _) i))
      _ = _ := by
        simp only [L, norm_smul, Real.norm_of_nonneg ht.le, t, A, mul_pow]
        ring
  have hgbound (i : ℕ) : ‖iteratedFDeriv ℝ i g p‖ ≤ P ^ i * r ^ i := by
    apply (phase_derivative_bound (frequency h.val) p i).trans
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((phaseLinear_norm _).trans_eq ?_) i
    dsimp only [P, frequency, r]
    rw [norm_div]
    ring
  have hprod := norm_iteratedFDerivWithin_mul_le hf hg.contDiffOn hU.uniqueDiffOn
    hp₀ (n := n) (by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hp₀] at hprod
  have hprod' : ‖iteratedFDeriv ℝ n (fun q => f q * g q) p‖ ≤
      D * r ^ n * Real.exp (-(δ / 2) * r) := by
    apply hprod.trans
    simp only [D, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    calc
      _ ≤ (n.choose i : ℝ) * (A i * r ^ i * Real.exp (-(δ / 2) * r)) *
          (P ^ (n - i) * r ^ (n - i)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hfbound i) (by positivity))
            (hgbound (n - i)) (norm_nonneg _)
            (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (hB i)
              (by positivity)) (pow_nonneg hr₀.le i)) (Real.exp_nonneg _)))
      _ = _ := by
        have he : r ^ i * r ^ (n - i) = r ^ n := by
          rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
        rw [← he]
        ring
  have hm : mode h.val = fun q => (t : ℂ)⁻¹ * (f q * g q) := by
    funext q
    rw [mode, hteq]
    dsimp only [f, g, Function.comp_apply, besselHeight]
    rw [hL, Complex.ofReal_mul t (q 2)]
    have hi : (t : ℂ)⁻¹ * (t : ℂ) = 1 :=
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne')
    calc
      _ = ((t : ℂ)⁻¹ * (t : ℂ)) *
          ((q 2 : ℂ) * BesselSpec.K (1 / 3) (t * q 2) * phase (frequency h.val * horizontal q)) := by
        rw [hi, one_mul]
      _ = _ := by ring

  rw [hm]
  change ‖iteratedFDeriv ℝ n (fun q => (t : ℂ)⁻¹ • (f q * g q)) p‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (f := fun q => f q * g q)
    (((hf.mul hg.contDiffOn).contDiffAt (hU.mem_nhds hp₀)).of_le (by simp)), norm_smul,
    norm_inv, Complex.norm_of_nonneg ht.le]
  calc
    _ ≤ κ⁻¹ * (D * r ^ n * Real.exp (-(δ / 2) * r)) := by
      apply mul_le_mul (inv_anti₀ hκ (le_mul_of_one_le_right hκ.le hr)) hprod'
        (norm_nonneg _) (inv_nonneg.mpr hκ.le)
    _ = _ := by ring

private theorem summable_frequency_norm :
    Summable (fun h : NonzeroIndex => ‖embedding h.val‖ ^ (-5 : ℝ)) := by
  let j (h : NonzeroIndex) : ZSeriesSpec.PrimitiveRow :=
    ⟨![1, h.val], ⟨1, 0, by simp⟩⟩
  have hj : Function.Injective j := fun a b h =>
    Subtype.ext (congrArg (fun row : ZSeriesSpec.PrimitiveRow => row.val 1) h)
  have hS := (summable_rowSize (5 / 2 : ℂ) (by norm_num)).comp_injective hj
  have he (h : NonzeroIndex) : rowSize (j h) = ‖embedding h.val‖ := by
    unfold rowSize
    change max ‖embedding 1‖ ‖embedding h.val‖ = _
    rw [map_one, norm_one, max_eq_right (embedding_norm_ge_one h)]
  change Summable (fun h => rowSize (j h) ^ (-2 * (5 / 2 : ℂ).re)) at hS
  simpa only [he, show -2 * (5 / 2 : ℂ).re = (-5 : ℝ) by norm_num]
    using hS

private theorem polynomial_decay_le (n : ℕ) (c r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    r ^ (n + 1) * Real.exp (-c * r) ≤ ((n + 6).factorial : ℝ) / c ^ (n + 6) * r ^ (-5 : ℝ) := by
  have hb := Real.pow_div_factorial_le_exp (c * r) (mul_nonneg hc.le hr.le) (n + 6)
  have hf : (0 : ℝ) < (n + 6).factorial := by exact_mod_cast Nat.factorial_pos _
  have hcp := pow_pos hc (n + 6)
  have h : (c * r) ^ (n + 6) * Real.exp (-c * r) ≤ (n + 6).factorial := by
    calc
      _ ≤ Real.exp (c * r) * (n + 6).factorial * Real.exp (-c * r) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hf).mp hb) (Real.exp_nonneg _)
      _ = _ := by
        rw [mul_right_comm, ← Real.exp_add, show c * r + -c * r = 0 by ring, Real.exp_zero, one_mul]
  rw [mul_pow] at h
  have h' : r ^ (n + 6) * Real.exp (-c * r) ≤ ((n + 6).factorial : ℝ) / c ^ (n + 6) := by
    apply (le_div_iff₀ hcp).2
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h
  rw [show (-5 : ℝ) = -(↑(5 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hr.le, Real.rpow_natCast, ← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hr 5)).2
  calc
    _ = r ^ (n + 6) * Real.exp (-c * r) := by rw [show n + 6 = n + 1 + 5 by omega, pow_add]; ring
    _ ≤ _ := h'

/-- The coefficient estimate gives normal convergence of the series and of
every spatial derivative on each region of height bounded below. -/
theorem derivativesSummable_of_coefficientBound (C : ℝ) (hC : 0 ≤ C) (a : Integer → ℂ)
    (ha : CoefficientBound C a) : DerivativesSummable a := by
  intro ε hε n
  obtain ⟨D, hD, c, hc, hd⟩ := mode_derivative_bound ε hε n
  let B := C * D * (((n + 6).factorial : ℝ) / c ^ (n + 6))
  refine ⟨fun h => B * ‖embedding h.val‖ ^ (-5 : ℝ), summable_frequency_norm.mul_left B, ?_⟩
  intro h p hp
  let r := ‖embedding h.val‖
  have hr : 1 ≤ r := embedding_norm_ge_one h
  have hr₀ := zero_lt_one.trans_le hr
  have hb : ‖a h.val‖ ≤ C * r := by
    refine (coefficient_bound_by_norm C hC a ha h).trans (mul_le_mul_of_nonneg_left ?_ hC)
    change (r ^ (2 : ℕ)) ^ (1 / 6 : ℝ) ≤ _
    rw [← Real.rpow_natCast_mul hr₀.le]
    nth_rw 2 [← Real.rpow_one r]
    exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  change ‖iteratedFDeriv ℝ n (fun q => a h.val • mode h.val q) p‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (((mode_smooth h).contDiffAt
    ((isOpen_lt continuous_const (continuous_apply 2)).mem_nhds
      (show p ∈ upper from hε.trans_le hp))).of_le (by simp)), norm_smul]
  calc
    _ ≤ (C * r) * (D * r ^ n * Real.exp (-c * r)) :=
      mul_le_mul hb (hd h p hp) (norm_nonneg _) (mul_nonneg hC hr₀.le)
    _ = C * D * (r ^ (n + 1) * Real.exp (-c * r)) := by rw [pow_succ]; ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (polynomial_decay_le n c r hc hr₀) (mul_nonneg hC hD)
      simpa only [B, mul_assoc] using hh
private theorem gaussSum_norm_le (h : Integer) (m : PrimaryModulus) :
    ‖ZFourierSpec.gaussSum h m‖ ≤ elementNorm m.val := by
  let : Finite (Integer ⧸ principal m.val) := Symbols.finite_residue (modulusIdeal m)
  let := Fintype.ofFinite (Integer ⧸ principal m.val)
  have hI : modulusIdeal m = KubSpec.primaryIdeal m.val :=
    (primaryIdeal_eq_elementIdeal m.val m.property.1).symm
  unfold ZFourierSpec.gaussSum
  rw [tsum_fintype]
  calc
    _ ≤ ∑ x : Integer ⧸ principal m.val, ‖cubicSymbol (modulusIdeal m) (representative m.val x) *
        phase (embedding (h * representative m.val x) / embedding m.val)‖ := norm_sum_le _ _
    _ ≤ ∑ _x : Integer ⧸ principal m.val, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      rw [norm_mul, norm_phase, mul_one]
      by_cases hx : IsCoprime m.val (representative m.val x)
      · rw [hI, Complex.norm_eq_one_of_pow_eq_one
            (primaryIdeal_symbol_pow m.property.2 hx) (by decide)]
      · change ‖cubicSymbol (CuspLocalFactors.elementIdeal m.val m.property.2)
                   (representative m.val x)‖ ≤ 1
        rw [primary_symbol_zero_of_not_coprime m.val _ m.property.1 hx, norm_zero]
        exact zero_le_one
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
        Eis.norm_index m.val m.property.2]
      rfl

theorem summable_dirichletTerm (ν : Character) (h : Integer) (s : ℂ) (hs : 2 < s.re) :
    Summable (dirichletTerm ν h s) := by
  have hI : Function.Injective modulusIdeal := by
    intro a b hab
    apply Subtype.ext
    exact primary_associated_eq a.property.1 b.property.1
      ((Ideal.span_singleton_eq_span_singleton).mp (congrArg Subtype.val hab))
  have hnorm (c : PrimaryModulus) : (idealNorm (modulusIdeal c) : ℝ) = elementNorm c.val :=
    Eis.norm_index c.val c.property.2
  have hs' : 1 < (s - 1).re := by simp; linarith
  have hsum := (summable_unweighted hs').comp_injective hI
  apply Summable.of_norm_bounded hsum
  intro c
  have hq : 0 < elementNorm c.val := by
    unfold elementNorm normSquared
    exact pow_pos (norm_pos_iff.mpr (embedding_ne_zero c.property.2)) _
  change ‖dirichletTerm ν h s c‖ ≤ ‖ZZetaSpec.dirichletTerm (fun _ => 1) (s - 1) (modulusIdeal c)‖
  have hb : ‖characterValue ν c.val * ZFourierSpec.gaussSum h c‖ ≤ elementNorm c.val := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (characterValue_norm_le ν c.val)).trans
      (gaussSum_norm_le h c)
  rw [dirichletTerm, norm_mul, ZZetaSpec.dirichletTerm, one_mul, ← Complex.ofReal_natCast,
    hnorm, Complex.norm_cpow_eq_rpow_re_of_pos hq,
    Complex.norm_cpow_eq_rpow_re_of_pos hq]
  calc
    _ ≤ elementNorm c.val * (elementNorm c.val) ^ (-s).re :=
      mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hq.le _)
    _ = (elementNorm c.val) ^ (1 : ℝ) * (elementNorm c.val) ^ (-s).re := by rw [Real.rpow_one]
    _ = _ := by
      rw [← Real.rpow_add hq]
      congr 1
      simp
      ring

/-- The Dirichlet factor of the translated Fourier mode in the half-plane of
absolute convergence. The nonzero frequency cuts off the ramified sum. -/
def modeDirichlet (ν : Character) (g : Group) (h : Integer) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (ramifiedCutoff h), ∑' u : Integerˣ,
    (3 : ℂ) ^ (-s * (k : ℂ)) * ∑' c : PrimaryModulus,
      unfoldedModeWeight ν g ((u : Integer) * ramifiedInteger ^ k * c.val) h *
        (elementNorm c.val : ℂ) ^ (-s)

private def ramifiedCpow (k : ℕ) (s : ℂ) : ℂ :=
  (3 : ℂ) ^ (-(s - criticalParameter) * (k : ℂ))

private theorem ramifiedCpow_mul (k : ℕ) (s : ℂ) : ramifiedCpow k s *
    (3 : ℂ) ^ (-criticalParameter * (k : ℂ)) = (3 : ℂ) ^ (-s * (k : ℂ)) := by
  rw [ramifiedCpow, ← Complex.cpow_add _ _ (by norm_num)]
  congr 1
  ring

private theorem ramifiedCpow_analytic (k : ℕ) (s : ℂ) :
    AnalyticAt ℂ (ramifiedCpow k) s :=
  analyticAt_const_cpow (by norm_num)
    ((analyticAt_id.sub analyticAt_const).neg.mul analyticAt_const)

private theorem modeDirichlet_eq (ν : Character) (g : Group) (h : Integer) (s : ℂ)
    (hs : 2 < s.re) (w : Integerˣ → ℕ → Character → Integer → ℂ)
    (hw : ∀ (u : Integerˣ) (k : ℕ) (c : PrimaryModulus),
      (3 : ℂ) ^ (-criticalParameter * (k : ℂ)) *
          unfoldedModeWeight ν g ((u : Integer) * ramifiedInteger ^ k * c.val) h =
        (∑' ν' : Character, w u k ν' h * characterValue ν' c.val) * ZFourierSpec.gaussSum h c) :
    modeDirichlet ν g h s = ∑ k ∈ Finset.range (ramifiedCutoff h), ∑' u : Integerˣ,
      ∑' χ : Character, ramifiedCpow k s * w u k χ h * dirichletSeries χ h s := by
  let := finite_character
  let := Fintype.ofFinite Character
  unfold modeDirichlet
  apply Finset.sum_congr rfl
  intro k _
  apply tsum_congr
  intro u
  have hp (c : PrimaryModulus) :
      (3 : ℂ) ^ (-s * (k : ℂ)) *
            (unfoldedModeWeight ν g ((u : Integer) * ramifiedInteger ^ k * c.val) h *
              (elementNorm c.val : ℂ) ^ (-s)) =
        ∑ χ : Character, (ramifiedCpow k s * w u k χ h) * dirichletTerm χ h s c := by
    rw [← ramifiedCpow_mul, mul_assoc, ← mul_assoc ((3 : ℂ) ^ _) , hw u k c, tsum_fintype]
    simp only [Finset.sum_mul, Finset.mul_sum, dirichletTerm]
    apply Finset.sum_congr rfl
    intro χ _
    ring
  rw [← tsum_mul_left]
  simp_rw [hp]
  rw [Summable.tsum_finsetSum (fun χ _ => (summable_dirichletTerm χ h s hs).mul_left _),
    tsum_fintype]
  simp only [dirichletSeries, tsum_mul_left]

/-- Scalar meromorphic continuation for the translated Dirichlet factors,
with their residues normalized by the original q_h^(1/6). -/
theorem translated_mode_continuation
    (hsupp : ZRecursionSpec.supportStatement) (hres : ZRecursionSpec.residueStatement) :
    ∃ C ≥ (0 : ℝ), ∀ (ν : Character) (g : Group),
      ∃ a : Integer → ℂ, CoefficientBound C a ∧ DerivativesSummable a ∧
        ∀ h : NonzeroIndex, ∃ F : ℂ → ℂ,
          MeromorphicOn F ZContinuationSpec.continuationDomain ∧
          EqOn F (fun s => ((elementNorm h.val ^ (1 / 6 : ℝ) : ℝ) : ℂ) *
            modeDirichlet ν g h.val s) ZContinuationSpec.convergenceDomain ∧
          WeakSpec.HasResidue F (a h.val) := by
  let := finite_units
  let := finite_character
  let := Fintype.ofFinite Integerˣ
  let := Fintype.ofFinite Character
  obtain ⟨C, hC, hwt⟩ := assembled_coefficients_bound hsupp
  refine ⟨C, hC, fun ν g => ?_⟩
  obtain ⟨w, hw, hcoef⟩ := hwt ν g
  refine ⟨_, hcoef, derivativesSummable_of_coefficientBound C hC _ hcoef, ?_⟩
  intro h
  have hcont (χ : Character) :
      ZRecursionSpec.IsDirichletResidue (dirichletSeries χ h.val) (ZRecursionSpec.A χ h.val) :=
    (hres.1 χ h.val h.property _).mpr rfl
  choose D hD using hcont
  let q : ℂ := (elementNorm h.val ^ (1 / 6 : ℝ) : ℝ)
  let f (k : ℕ) (u : Integerˣ) (χ : Character) (s : ℂ) :=
    (q * ramifiedCpow k s * w u k χ h.val) * D χ s
  let F (s : ℂ) := ∑ k ∈ Finset.range (ramifiedCutoff h.val), ∑ u : Integerˣ, ∑ χ : Character,
    f k u χ s
  refine ⟨F, ?_, ?_, ?_⟩
  · apply MeromorphicOn.fun_sum
    intro k _
    apply MeromorphicOn.fun_sum
    intro u _
    apply MeromorphicOn.fun_sum
    intro χ _
    have hm : AnalyticOnNhd ℂ (fun s => q * ramifiedCpow k s * w u k χ h.val)
        ZContinuationSpec.continuationDomain := fun s _ =>
      (analyticAt_const.mul (ramifiedCpow_analytic k s)).mul analyticAt_const
    exact hm.meromorphicOn.mul (hD χ).1
  · intro s hs
    dsimp only [F, f]
    rw [modeDirichlet_eq ν g h.val s hs w (fun u k c => hw u k h.val c)]
    simp only [tsum_fintype, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro χ _
    rw [(hD χ).2.1 hs]
    ring
  · have ht (k : ℕ) (u : Integerˣ) (χ : Character) :
        Tendsto (fun s => (s - criticalParameter) * f k u χ s) (𝓝[≠] criticalParameter)
          (𝓝 (w u k χ h.val * ZRecursionSpec.d χ h.val)) := by
      have he : Tendsto (fun s => q * ramifiedCpow k s * w u k χ h.val)
          (𝓝[≠] criticalParameter) (𝓝 (q * w u k χ h.val)) := by
        have hg := (((ramifiedCpow_analytic k criticalParameter).continuousAt.const_mul q).mul_const
          (w u k χ h.val)).continuousWithinAt (s := ({criticalParameter} : Set ℂ)ᶜ)
        simpa [ContinuousWithinAt, ramifiedCpow] using hg
      have hj := he.mul (show WeakSpec.HasResidue (D χ) (ZRecursionSpec.A χ h.val)
        from (hD χ).2.2.2)
      convert hj using 1
      · ext s
        dsimp [f, smul_eq_mul]
        ring
      · simp only [ZRecursionSpec.d, q]
        ring_nf
    change Tendsto (fun s => (s - criticalParameter) * F s) _ _
    simp only [F, Finset.mul_sum, tsum_fintype]
    exact tendsto_finsetSum _ (fun k _ =>
      tendsto_finsetSum _ (fun u _ => tendsto_finsetSum _ (fun χ _ => ht k u χ)))

private theorem phase_continuous : Continuous phase := by
  unfold phase trace additivePhase
  fun_prop

private theorem star_phase (z : ℂ) : star (phase z) = phase (-z) := by
  unfold phase additivePhase
  simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, neg_div, trace, star_neg, ← neg_add, Complex.neg_re]
  congr 1
  push_cast
  ring

private def radialKernel (y : ℝ) (s : ℂ) (z : ℂ) : ℂ :=
  (y : ℂ) ^ s / ((normSquared z + y ^ 2 : ℝ) : ℂ) ^ s

private theorem radialKernel_continuous (y : ℝ) (s : ℂ) (hy : 0 < y) :
    Continuous (radialKernel y s) := by
  have hn (z : ℂ) : 0 < normSquared z + y ^ 2 := by unfold normSquared; positivity
  have hc : Continuous (fun z => ((normSquared z + y ^ 2 : ℝ) : ℂ) ^ s) :=
    Continuous.cpow (by unfold normSquared; fun_prop) continuous_const
      (fun z => Complex.ofReal_mem_slitPlane.mpr (hn z))
  unfold radialKernel
  exact continuous_const.div hc (fun z => Complex.cpow_ne_zero_iff.mpr
    (Or.inl (Complex.ofReal_ne_zero.mpr (hn z).ne')))

private theorem weighted_affine_integral (A B w : ℂ) (y : ℝ) (s : ℂ) (hA : A ≠ 0) (hy : 0 < y) :
    (∫ x : ℝ × ℝ, radialKernel y s (affinePlane A B x) *
      star (phase (w * affinePlane A 0 x))) =
      (normSquared A : ℂ)⁻¹ * phase (w * B) * fourier (radialKernel y s) w := by
  let F (z : ℂ) := radialKernel y s z * fourierKernel z w
  have hF : Continuous F :=
    (radialKernel_continuous y s hy).mul (phase_continuous.comp ((continuous_id.mul continuous_const).neg))
  have he (x : ℝ × ℝ) :
      star (phase (w * affinePlane A 0 x)) =
        phase (w * B) * fourierKernel (affinePlane A B x) w := by
    rw [star_phase, fourierKernel, ← phase_add]
    congr 1
    unfold affinePlane
    ring
  simp_rw [he, show ∀ x, radialKernel y s (affinePlane A B x) *
      (phase (w * B) * fourierKernel (affinePlane A B x) w) =
        phase (w * B) * F (affinePlane A B x) from fun _ => by dsimp [F]; ring]
  have hm : Measure.map (affinePlane A B) volume = ENNReal.ofReal (normSquared A)⁻¹ • haar := by
    rw [map_affinePlane_volume A B hA, haar, smul_smul, ← ENNReal.ofReal_mul]
    · congr 2
      have ha : 0 < normSquared A := pow_pos (norm_pos_iff.mpr hA) _
      have hs : 0 < Real.sqrt 3 := by positivity
      field_simp
    · unfold normSquared
      positivity
  rw [integral_const_mul,
    ← integral_map (affinePlane_continuous A B).measurable.aemeasurable hF.aestronglyMeasurable,
    hm, integral_smul_measure, ENNReal.toReal_ofReal (by unfold normSquared; positivity),
    Complex.real_smul, Complex.ofReal_inv]
  unfold fourier
  ring

/-- The weighted Fourier integral of a single nonzero first row component
after unfolding the Cartesian period coordinates to the plane. -/
theorem row_plane_fourier (C D h : Integer) (hC : C ≠ 0) (hh : h ≠ 0)
    (y : ℝ) (hy : 0 < y) (s : ℂ) (hs : 2 < s.re) :
    (∫ t : ℝ × ℝ,
      (rowHeight (embedding C) (embedding D) (squareCoordinates level y t) : ℂ) ^ s *
        star (phase (frequency h * horizontal (squareCoordinates level y t)))) =
      (elementNorm C : ℂ) ^ (-s) / (elementNorm level : ℂ) *
        phase (embedding (h * D) / embedding (C * level)) *
        ZTranslatedPeriodTestSpec.planarFactor h y s := by
  let A := embedding level
  let B := embedding D / embedding C
  let w := frequency h
  have hA : A ≠ 0 := embedding_ne_zero (pow_ne_zero _ ramified_ne_zero)
  have hC₀ : embedding C ≠ 0 := embedding_ne_zero hC
  have hw : w ≠ 0 := div_ne_zero (embedding_ne_zero hh) hA
  have hz (t : ℝ × ℝ) : horizontal (squareCoordinates level y t) = affinePlane A 0 t := by
    simp [affinePlane, A, squareCoordinates]
    rfl
  have hrow (t : ℝ × ℝ) :
    (rowHeight (embedding C) (embedding D) (squareCoordinates level y t) : ℂ) ^ s =
      (elementNorm C : ℂ) ^ (-s) * radialKernel y s (affinePlane A B t) := by
    have hfactor : embedding C * horizontal (squareCoordinates level y t) + embedding D =
        embedding C * affinePlane A B t := by
      simp only [hz, affinePlane, add_zero, mul_add]
      have he : embedding C * B = embedding D := by
        change embedding C * (embedding D / embedding C) = embedding D
        rw [mul_comm, div_mul_cancel₀ _ hC₀]
      rw [he]
    have he (z : ℂ) : normSquared (embedding C * z) = elementNorm C * normSquared z := by
      simp [elementNorm, normSquared, mul_pow]
    have hq : 0 ≤ elementNorm C := by unfold elementNorm normSquared; positivity
    have hd : 0 ≤ normSquared (affinePlane A B t) + y ^ 2 := by unfold normSquared; positivity
    unfold rowHeight radialKernel
    rw [hfactor, he]
    change ((y / (elementNorm C * normSquared (affinePlane A B t) + elementNorm C * y ^ 2) : ℝ) : ℂ) ^ s = _
    rw [← mul_add, Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hy.le (mul_nonneg hq hd),
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hq hd, Complex.cpow_neg]
    ring
  have hmode (t : ℝ × ℝ) :
      (rowHeight (embedding C) (embedding D) (squareCoordinates level y t) : ℂ) ^ s *
        star (phase (frequency h * horizontal (squareCoordinates level y t))) =
      (elementNorm C : ℂ) ^ (-s) * (radialKernel y s (affinePlane A B t) *
        star (phase (w * affinePlane A 0 t))) := by rw [hrow, hz, mul_assoc]
  simp_rw [hmode]
  rw [integral_const_mul, weighted_affine_integral A B w y s hA hy]
  have he : w * B = embedding (h * D) / embedding (C * level) := by
    dsimp only [w, B, frequency]
    rw [map_mul, map_mul]
    field_simp [hC₀, hA]
  rw [he]
  have hb := (Bessel.fourier s y w hs hy hw).2
  change fourier (radialKernel y s) w = _ at hb
  rw [hb]
  change _ = (elementNorm C : ℂ) ^ (-s) / (normSquared A : ℂ) * _ *
    (BesselSpec.B s * (normSquared w : ℂ) ^ ((s - 1) / 2) *
      (y : ℂ) * BesselSpec.K (s - 1) (4 * Real.pi * ‖w / lambda‖ * y))
  ring

theorem unfoldedModeWeight_eq_zero_above_cutoff
    (ν : Character) (g : Group) (u : Integerˣ) (k : ℕ) (c : PrimaryModulus)
    (h : NonzeroIndex) (hk : ramifiedCutoff h.val ≤ k) :
    unfoldedModeWeight ν g ((u : Integer) * ramifiedInteger ^ k * c.val) h.val = 0 := by
  rw [unfoldedModeWeight_eq, ramified_sum_eq_zero_above_cutoff ν g u k c.val h.val
    c.property.1 h.property hk, zero_mul, zero_mul]

private def twistedRow (ν : Character) (g : Group) (h : Integer) (y : ℝ) (s : ℂ)
    (v : PrimitiveRow) : ℂ :=
  ∫ t in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1,
    CuspSpec.translatedWeight ν .base g v.val * kernelTerm v (squareCoordinates level y t) s *
      star (phase (frequency h * horizontal (squareCoordinates level y t)))

/-- Integrate the translated row series termwise on the compact period cell. -/
private theorem translated_square_coefficient_eq_tsum (ν : Character) (g : Group)
    (h : Integer) (y : ℝ) (s : ℂ) (hy : 0 < y) (hs : 2 < s.re) :
    Summable (twistedRow ν g h y s) ∧
    ZTranslatedPeriodTestSpec.squareCoefficient h (fun p => E ν (integralAction g p) s) y =
      ∑' v, twistedRow ν g h y s v := by
  let Q := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let U := Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1
  let p := squareCoordinates level y
  let P := fun t => integralAction g (p t)
  have hp t : p t ∈ upper := hy
  have hP t : P t ∈ upper := integralAction_upper g (p t) (hp t)
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t =>
    (Hyperbolic.Implementation.metricInvariance (embeddedSL g).val (p t)
      (embeddedSL g).property (hp t)).1.continuousAt.comp
        (squareCoordinates_continuous level y).continuousAt
  have hK : IsCompact (P '' Q) := (isCompact_Icc.prod isCompact_Icc).image hPc
  have hKU : P '' Q ⊆ upper := by rintro _ ⟨t, _, rfl⟩; exact hP t
  let ψ (t : ℝ × ℝ) := star (phase (frequency h * horizontal (p t)))
  have hψ : Continuous ψ := by
    have he (t : ℝ × ℝ) : horizontal (p t) =
        embedding level * ((t.1 : ℂ) + (t.2 : ℂ) * omega) := rfl
    dsimp only [ψ]
    simp_rw [he, star_phase]
    exact phase_continuous.comp (by fun_prop)
  have hψ₁ (t : ℝ × ℝ) : ‖ψ t‖ = 1 := by dsimp only [ψ]; rw [star_phase, norm_phase]
  let F (v : PrimitiveRow) (t : ℝ × ℝ) := summand (eWeight ν) s v (P t) * ψ t
  have hnormal := (ZSeries.normal_convergence.1 ν s hs).1
  obtain ⟨B, hB, hb⟩ := hnormal.2.1 (P '' Q) hK hKU 0
  have hUQ : U ⊆ Q := Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self
  have hFi (v : PrimitiveRow) : IntegrableOn (F v) U := by
    have hc : ContinuousOn (F v) Q :=
      ((hnormal.1 v).continuousOn.comp hPc.continuousOn (fun t _ => hP t)).mul hψ.continuousOn
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hUQ
  have hvol : (volume : Measure (ℝ × ℝ)).restrict U Set.univ = 1 := by
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod]
    dsimp only [U]
    rw [Measure.prod_prod, Real.volume_Ico]
    norm_num
  let : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict U) := ⟨by simp [hvol]⟩
  have hNorm (v : PrimitiveRow) : (∫ t in U, ‖F v t‖) ≤ B v := by
    have he : (∫ _ : ℝ × ℝ, B v ∂volume.restrict U) = B v := by simp [Measure.real, hvol]
    rw [← he]
    apply integral_mono_ae (hFi v).norm (integrable_const _)
    filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico :
      MeasurableSet U)] with t ht
    dsimp only [F]
    rw [norm_mul, hψ₁, mul_one]
    simpa only [norm_iteratedFDeriv_zero] using hb v (P t) ⟨t, hUQ ht, rfl⟩
  have hCount : Countable Integer := Function.Injective.countable
    (f := fun z : Integer => (z.re, z.im))
    (fun _ _ he => QuadraticAlgebra.ext (congrArg Prod.fst he) (congrArg Prod.snd he))
  let := hCount
  have hnorm : Summable (fun v => ∫ t in U, ‖F v t‖) :=
    hB.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hNorm
  have hrow (v : PrimitiveRow) :
      (∫ t in U, F (primitiveRowsPerm g⁻¹ v) t) = twistedRow ν g h y s v := by
    unfold twistedRow
    apply integral_congr_ae
    filter_upwards with t
    dsimp only [Function.comp_apply, F, P, summand, ψ]
    have he : primitiveRowsPerm g (primitiveRowsPerm g⁻¹ v) = v :=
      (primitiveRowsPerm g).right_inv v
    rw [kernelTerm_integralAction g _ (p t) (hp t), he]
    simp only [eWeight, CuspSpec.translatedWeight, CuspSpec.extra, mul_one, primitiveRowsPerm,
      Equiv.coe_fn_mk]
    rfl
  constructor
  · apply ((hnorm.of_norm_bounded fun v => norm_integral_le_integral_norm (F v)).comp_injective
      (primitiveRowsPerm g⁻¹).injective).congr hrow
  · change (∫ t in U, E ν (P t) s * ψ t) = _
    have hsum (t : ℝ × ℝ) : E ν (P t) s * ψ t = ∑' v, F v t := by
      unfold E series
      exact tsum_mul_right.symm
    simp_rw [hsum]
    rw [← integral_tsum_of_summable_integral_norm hFi hnorm, ← (primitiveRowsPerm g⁻¹).tsum_eq]
    exact tsum_congr hrow

private theorem square_phase_shift (h l : Integer) (y : ℝ) (t : ℝ × ℝ) :
    phase (frequency h * horizontal (squareCoordinates level y
      (t + ((l.re : ℝ), (l.im : ℝ))))) =
      phase (frequency h * horizontal (squareCoordinates level y t)) := by
  have hR : embedding level ≠ 0 := embedding_ne_zero (pow_ne_zero _ ramified_ne_zero)
  have hz : horizontal (squareCoordinates level y (t + ((l.re : ℝ), (l.im : ℝ)))) =
      horizontal (squareCoordinates level y t) + embedding level * embedding l := by
    change embedding level * (((t.1 + (l.re : ℝ) : ℝ) : ℂ) +
      ((t.2 + (l.im : ℝ) : ℝ) : ℂ) * omega) =
      embedding level * ((t.1 : ℂ) + (t.2 : ℂ) * omega) + embedding level * embedding l
    rw [embedding_apply l]
    push_cast
    ring
  rw [hz, mul_add, phase_add, ← mul_assoc, frequency, div_mul_cancel₀ _ hR,
    ← map_mul, phase_integral, mul_one]

private theorem sum_twisted_residue (ν : Character) (g : Group)
    (C D h : Integer) (hC : C ≠ 0) (hCD : IsCoprime C D) (hh : h ≠ 0)
    (y : ℝ) (hy : 0 < y) (s : ℂ) (hs : 2 < s.re) :
    (∑' l : Integer, twistedRow ν g h y s
      ⟨![C, D + C * level * l], by
        change IsCoprime C (D + C * level * l)
        rwa [mul_assoc, primitive_shift_iff]⟩) =
      CuspSpec.translatedWeight ν .base g ![C, D] *
        ((elementNorm C : ℂ) ^ (-s) / (elementNorm level : ℂ) *
          phase (embedding (h * D) / embedding (C * level)) *
          ZTranslatedPeriodTestSpec.planarFactor h y s) := by
  have hR : level ≠ 0 := pow_ne_zero _ ramified_ne_zero
  let G (t : ℝ × ℝ) :=
    (rowHeight (embedding C) (embedding D) (squareCoordinates level y t) : ℂ) ^ s
  let ψ (t : ℝ × ℝ) := star (phase (frequency h * horizontal (squareCoordinates level y t)))
  have hG : Integrable G := by
    by_contra hNot
    have he := rowPlane_integral C D level hC hR y hy s (by linarith)
    change (∫ t, G t) = _ at he
    rw [integral_undef hNot] at he
    exact (div_ne_zero
      (mul_ne_zero (planeFactor_ne_zero y s hy (by linarith))
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr
          (elementNorm_pos hC).ne'))))
      (Complex.ofReal_ne_zero.mpr (elementNorm_pos hR).ne')) he.symm
  have hψ : Continuous ψ := by
    dsimp [ψ]
    exact continuous_star.comp (phase_continuous.comp (continuous_const.mul
      (horizontal_continuous.comp (squareCoordinates_continuous level y))))
  have hF : Integrable (fun t => G t * ψ t) :=
    hG.mul_bdd hψ.aestronglyMeasurable
      (Eventually.of_forall fun t => by simp [ψ, star_phase, norm_phase] : ∀ᵐ t, ‖ψ t‖ ≤ (1 : ℝ))
  have hpart : (∑' l : Integer, ∫ t in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1,
      G (t + ((l.re : ℝ), (l.im : ℝ))) * ψ (t + ((l.re : ℝ), (l.im : ℝ)))) =
        ∫ t, G t * ψ t := by
    rw [← integerCoordinatesEquiv.symm.tsum_eq]
    exact integral_unit_squares hF
  have hplane := row_plane_fourier C D h hC hh y hy s hs
  change (∫ t, G t * ψ t) = _ at hplane
  rw [← hplane, ← hpart, ← tsum_mul_left]
  apply tsum_congr
  intro l
  unfold twistedRow
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have hw := translatedWeight_periodic ZSeries.base_normal_subgroup ZSeries.common_normal_subgroup
    ν .base g (⟨![C,D], hCD⟩ : PrimitiveRow) (level * l)
    (show CuspSpec.modulus .base ∣ level * l from dvd_mul_right level l)
  rw [rowMul_upperShear, ← mul_assoc] at hw
  change CuspSpec.translatedWeight ν .base g ![C, D + C * level * l] *
      (rowHeight (embedding C) (embedding (D + C * level * l))
        (squareCoordinates level y t) : ℂ) ^ s * ψ t =
    CuspSpec.translatedWeight ν .base g ![C,D] *
      (G (t + ((l.re : ℝ), (l.im : ℝ))) * ψ (t + ((l.re : ℝ), (l.im : ℝ))))
  rw [hw, square_rowHeight_shift, mul_assoc]
  simp only [ψ, G, square_phase_shift]

private theorem squareCoefficient_const_of_ne_zero
    (hmodel : ZTranslatedFourierRecoverySpec.modelCoefficientStatement)
    (h : Integer) (hh : h ≠ 0) (c : ℂ) (y : ℝ) (hy : 0 < y) :
    ZTranslatedPeriodTestSpec.squareCoefficient h (fun _ => c) y = 0 := by
  let A (j : Integer) (_ : ℝ) : ℂ := if j = 0 then c else 0
  have hs : Summable (fun j => ‖A j y‖) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro j hj
    simp [A, show j ≠ 0 by simpa using hj]
  have he : ZTranslatedFourierRecoverySpec.modelSeries A = fun _ => c := by
    funext p
    unfold ZTranslatedFourierRecoverySpec.modelSeries
    rw [tsum_eq_single 0]
    · simp [A, ZTranslatedPeriodTestSpec.frequency,
        show phase 0 = 1 by simpa using phase_integral (0 : Integer)]
    · intro j hj
      simp [A, hj]
  simpa only [he, A, ite_eq_right hh] using hmodel A y hy hs h

private theorem twistedRows_by_first
    (hmodel : ZTranslatedFourierRecoverySpec.modelCoefficientStatement)
    (ν : Character) (g : Group) (h : NonzeroIndex) (y : ℝ) (hy : 0 < y)
    (s : ℂ) (hs : 2 < s.re) :
    let F (C : NonzeroIndex) :=
      ZTranslatedPeriodTestSpec.planarFactor h.val y s *
        ((elementNorm C.val : ℂ) ^ (-s) * unfoldedModeWeight ν g C.val h.val)
    Summable F ∧
      ZTranslatedPeriodTestSpec.squareCoefficient h.val
        (fun p => E ν (integralAction g p) s) y = ∑' C, F C := by
  dsimp only
  let T := twistedRow ν g h.val y s
  obtain ⟨hT, hcoeff⟩ := translated_square_coefficient_eq_tsum ν g h.val y s hy hs
  let Φ (C : Integer) := ∑' D : {D : Integer // IsCoprime C D},
    T (primitiveRowsByFirst ⟨C,D⟩)
  have hS : Summable (fun CD : Σ C : Integer, {D : Integer // IsCoprime C D} =>
      T (primitiveRowsByFirst CD)) := hT.comp_injective primitiveRowsByFirst.injective
  have hΦ : Summable Φ := hS.sigma
  have hzero : Φ 0 = 0 := by
    refine (tsum_congr fun D => ?_).trans tsum_zero
    let v := primitiveRowsByFirst ⟨0, D⟩
    change T v = 0
    unfold T twistedRow
    simp_rw [kernelTerm_zero_row v (show v.val 0 = 0 from rfl)]
    exact squareCoefficient_const_of_ne_zero hmodel h.val h.property
      (CuspSpec.translatedWeight ν .base g v.val * (y : ℂ) ^ s) y hy
  have hpos (C : NonzeroIndex) : Φ C.val =
      ZTranslatedPeriodTestSpec.planarFactor h.val y s *
        ((elementNorm C.val : ℂ) ^ (-s) * unfoldedModeWeight ν g C.val h.val) := by
    let E := primitiveSecondEquiv C.val level C.property (pow_ne_zero _ ramified_ne_zero)
    have hSE : Summable (fun dl : primitiveSecondResidues C.val level × Integer =>
        T (primitiveRowsByFirst ⟨C.val, E dl⟩)) :=
      (hS.sigma_factor C.val).comp_injective E.injective
    unfold Φ unfoldedModeWeight
    rw [← E.tsum_eq, hSE.tsum_prod]
    let factor (d : Integer ⧸ principal (C.val * level)) :=
      phase (embedding (h.val * representative (C.val * level) d) / embedding (C.val * level))
    have hfixed (d : primitiveSecondResidues C.val level) :
        (∑' l : Integer, T (primitiveRowsByFirst ⟨C.val, E (d, l)⟩)) =
          ((elementNorm C.val : ℂ) ^ (-s) / (elementNorm level : ℂ) *
            ZTranslatedPeriodTestSpec.planarFactor h.val y s) *
            (CuspSpec.translatedWeight ν .base g ![C.val, representative (C.val * level) d.val] *
              factor d.val) := by
      calc
        _ = _ := sum_twisted_residue ν g C.val _ h.val C.property d.property h.property y hy s hs
        _ = _ := by unfold factor; ring
    simp_rw [hfixed, tsum_mul_left]
    have hweight :
        (∑' d : primitiveSecondResidues C.val level,
          CuspSpec.translatedWeight ν .base g ![C.val, representative (C.val * level) d.val] *
            factor d.val) =
          ∑' d : Integer ⧸ principal (C.val * level),
            (if Primitive ![C.val, representative (C.val * level) d] then
              KubSpec.J ![C.val, representative (C.val * level) d] *
                ZCuspScaleSpec.cuspFactor g (CuspSpec.cuspCharacter ν)
                  ![C.val, representative (C.val * level) d] else 0) * factor d := by
      change (∑' d : {d : Integer ⧸ principal (C.val * level) |
        IsCoprime C.val (representative (C.val * level) d)}, _) = _
      rw [tsum_subtype {d | IsCoprime C.val (representative (C.val * level) d)}
        (fun d => CuspSpec.translatedWeight ν .base g ![C.val, representative (C.val * level) d] *
          factor d)]
      apply tsum_congr
      intro d
      by_cases hd : IsCoprime C.val (representative (C.val * level) d)
      · have hw := translatedWeight_eq_cuspFactor ν .base g
          ⟨![C.val, representative (C.val * level) d], hd⟩
        simp only [CuspSpec.extra, mul_one] at hw
        simpa only [indicator_of_mem (show d ∈ {e | IsCoprime C.val
            (representative (C.val * level) e)} from hd),
          ite_eq_left (show Primitive ![C.val, representative (C.val * level) d] from hd)]
          using congrArg (fun x : ℂ => x * factor d) hw
      · simp [Set.indicator, KubSpec.Primitive, hd]
    rw [hweight]
    change _ = ZTranslatedPeriodTestSpec.planarFactor h.val y s *
      ((elementNorm C.val : ℂ) ^ (-s) * (_ / (elementNorm level : ℂ)))
    ring
  constructor
  · exact (hΦ.comp_injective Subtype.val_injective).congr hpos
  · rw [hcoeff, ← primitiveRowsByFirst.tsum_eq, hS.tsum_sigma,
      hΦ.tsum_eq_add_tsum_ite 0, hzero, zero_add]
    calc
      _ = ∑' C : {C : Integer | C ≠ 0}, Φ C.val := by
        rw [tsum_subtype {C : Integer | C ≠ 0} Φ]
        apply tsum_congr
        intro C
        by_cases hC : C = 0 <;> simp [Set.indicator, hC]
      _ = _ := tsum_congr hpos

private def factoredFirst : ℕ × (Integerˣ × PrimaryModulus) ≃ NonzeroIndex :=
  (Equiv.prodComm ℕ (Integerˣ × PrimaryModulus)).trans
    ((Equiv.prodCongr (Equiv.prodComm Integerˣ PrimaryModulus) (Equiv.refl ℕ)).trans
      ((Equiv.prodAssoc PrimaryModulus Integerˣ ℕ).trans
        ((Equiv.prodCongr (Equiv.subtypeEquivRight fun _ =>
            ⟨And.left, fun hc => ⟨hc, primary_nonzero hc⟩⟩) (Equiv.refl _)).trans ramifiedRow)))

private theorem translated_square_coefficient
    (hmodel : ZTranslatedFourierRecoverySpec.modelCoefficientStatement)
    (ν : Character) (g : Group) (h : NonzeroIndex)
    (s : ℂ) (hs : 2 < s.re) (y : ℝ) (hy : 0 < y) :
    ZTranslatedPeriodTestSpec.squareCoefficient h.val (fun p => E ν (integralAction g p) s) y =
      ZTranslatedPeriodTestSpec.planarFactor h.val y s * modeDirichlet ν g h.val s := by
  let P := ZTranslatedPeriodTestSpec.planarFactor h.val y s
  let F (C : NonzeroIndex) := P * ((elementNorm C.val : ℂ) ^ (-s) *
    unfoldedModeWeight ν g C.val h.val)
  let T (k : ℕ) (u : Integerˣ) (c : PrimaryModulus) :=
    unfoldedModeWeight ν g ((u : Integer) * ramifiedInteger ^ k * c.val) h.val *
      (elementNorm c.val : ℂ) ^ (-s)
  obtain ⟨hF, heq⟩ := twistedRows_by_first hmodel ν g h y hy s hs
  change Summable F at hF
  change _ = ∑' C, F C at heq
  have hterm (k : ℕ) (u : Integerˣ) (c : PrimaryModulus) :
      F (factoredFirst (k,u,c)) = P * ((3 : ℂ) ^ (-s * (k : ℂ)) * T k u c) := by
    change P * ((elementNorm ((u : Integer) * ramifiedInteger ^ k * c.val) : ℂ) ^ (-s) *
      unfoldedModeWeight ν g ((u : Integer) * ramifiedInteger ^ k * c.val) h.val) = _
    rw [cpow_ramified]
    unfold T
    ring
  have hS : Summable (fun x : ℕ × (Integerˣ × PrimaryModulus) => F (factoredFirst x)) :=
    hF.comp_injective factoredFirst.injective
  rw [heq, ← factoredFirst.tsum_eq F, hS.tsum_prod]
  have hprod (k : ℕ) :
      (∑' uc : Integerˣ × PrimaryModulus, F (factoredFirst (k, uc))) =
        P * (∑' u : Integerˣ, (3 : ℂ) ^ (-s * (k : ℂ)) * ∑' c, T k u c) := by
    rw [(hS.prod_factor k).tsum_prod]
    calc
      _ = ∑' u : Integerˣ, P * ((3 : ℂ) ^ (-s * (k : ℂ)) * ∑' c, T k u c) := by
        apply tsum_congr
        intro u
        simp_rw [hterm, tsum_mul_left]
      _ = _ := tsum_mul_left
  simp_rw [hprod]
  change (∑' k : ℕ, P * (∑' u : Integerˣ, (3 : ℂ) ^ (-s * (k : ℂ)) * ∑' c, T k u c)) =
    P * modeDirichlet ν g h.val s
  rw [tsum_mul_left, modeDirichlet]
  congr 1
  apply tsum_eq_sum
  intro k hk
  have hk' : ramifiedCutoff h.val ≤ k := Nat.le_of_not_gt (by simpa using hk)
  have hz (u : Integerˣ) (c : PrimaryModulus) : T k u c = 0 := by
    unfold T
    rw [unfoldedModeWeight_eq_zero_above_cutoff ν g u k c h hk', zero_mul]
  simp only [hz, tsum_zero, mul_zero]

open ZQuotientSpec ZEnergySpec ZContinuationSpec
open KubSpec (upperShear)
attribute [local instance] ZEnergySpec.orbitBorel

open private convergence_open from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFourier
open private integralAction_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cusp
open private translated_prism_cutoff from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZTranslatedPeriodTest

set_option maxHeartbeats 500000 in
private theorem initial_test_shift (ν : Character) (g : Group) (t h : Integer)
    (a b : ℝ) (ha : 0 < a) (φ : ℝ → ℂ) :
    EqOn (ZTranslatedPeriodTestSpec.initialTest ν (g * upperShear (level * t)) h a b φ)
      (ZTranslatedPeriodTestSpec.initialTest ν g h a b φ) convergenceDomain := by
  obtain ⟨ρ, H, _, _, _, _, _, hT, hInv⟩ := ZSeries.base_normal_subgroup ν
  let τ := g * upperShear (level * t) * g⁻¹
  have hτ : τ ∈ H := hT _ (dvd_mul_right level t) g
  intro s hs
  unfold ZTranslatedPeriodTestSpec.initialTest ZTranslatedPeriodTestSpec.heightPairing
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  dsimp only
  apply congrArg (fun z : ℂ => z * φ y)
  unfold ZTranslatedPeriodTestSpec.squareCoefficient
  apply integral_congr_ae
  filter_upwards with u
  let p := ZTranslatedPeriodTestSpec.squareCoordinates y u
  have hp : p ∈ upper := ha.trans_le hy.1
  have he : τ * g = g * upperShear (level * t) := by dsimp [τ]; group
  have hE : E ν (integralAction (g * upperShear (level * t)) p) s =
      E ν (integralAction g p) s := by
    calc
      _ = E ν (integralAction τ (integralAction g p)) s :=
        congrArg (fun q => E ν q s)
          ((congrArg (fun b => integralAction b p) he.symm).trans (integralAction_mul τ g p hp))
      _ = _ := hInv (E ν) (by simp) τ hτ s hs _ (integralAction_upper g p hp)
  exact congrArg (fun z : ℂ => z *
    star (phase (ZTranslatedPeriodTestSpec.frequency h * horizontal p))) hE

private def residueProfile (N : ℂ → ℂ) (a : Integer → ℂ) (h : Integer) (y : ℝ) : ℂ :=
  if h = 0 then N criticalParameter * (y : ℂ) ^ (2 - criticalParameter)
  else a h * ZTranslatedPeriodTestSpec.criticalProfile h y

private def residueModel (N : ℂ → ℂ) (a : Integer → ℂ) (p : Coordinates) : ℂ :=
  N criticalParameter * (p 2 : ℂ) ^ (2 - criticalParameter) +
    ∑' h : NonzeroIndex, a h.val * mode h.val p

private theorem residueModel_smooth (N : ℂ → ℂ) (a : Integer → ℂ)
    (ha : DerivativesSummable a) : ContDiffOn ℝ ∞ (residueModel N a) upper := by
  unfold residueModel
  refine (contDiffOn_const.mul ?_).add (smooth_series_of_derivative_majorants _ ha).1
  intro p hp
  have hc : AnalyticAt ℂ (fun z : ℂ => z ^ (2 - criticalParameter)) (p 2 : ℂ) :=
    analyticAt_id.cpow analyticAt_const (Complex.ofReal_mem_slitPlane.mpr hp)
  have hcc : ContDiffAt ℂ ∞ (fun z : ℂ => z ^ (2 - criticalParameter)) (p 2 : ℂ) :=
    hc.contDiffAt
  have hH : ContDiff ℝ ∞ (fun q : Coordinates => (q 2 : ℂ)) :=
    (Complex.ofRealCLM.comp heightLinear).contDiff
  exact ((hcc.restrict_scalars ℝ).comp p hH.contDiffAt).contDiffWithinAt

private theorem residueModel_periodic (N : ℂ → ℂ) (a : Integer → ℂ) (t : Integer)
    (p : Coordinates) : residueModel N a (translate (level * t) p) = residueModel N a p := by
  unfold residueModel
  rw [series_periodic]
  rfl

private theorem residueProfile_term (N : ℂ → ℂ) (a : Integer → ℂ)
    (h : NonzeroIndex) (p : Coordinates) :
    residueProfile N a h.val (p 2) * phase (frequency h.val * horizontal p) =
      a h.val * mode h.val p := by
  rw [residueProfile, ite_eq_right h.property, mode, ← mul_assoc]
  rfl

set_option maxHeartbeats 400000 in
private theorem residueProfile_summable (N : ℂ → ℂ) (a : Integer → ℂ)
    (ha : DerivativesSummable a) (y : ℝ) (hy : 0 < y) :
    Summable (fun h => ‖residueProfile N a h y‖) := by
  let p := CuspSpec.coordinatesAt 0 y
  obtain ⟨M, hM, hbound⟩ := ha y hy 0
  have hn : Summable (fun h : NonzeroIndex => ‖residueProfile N a h.val y‖) := by
    apply hM.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro h
    have hb := hbound h p (show y ≤ p 2 from le_rfl)
    rw [norm_iteratedFDeriv_zero, ← residueProfile_term N a h p,
      norm_mul, norm_phase, mul_one] at hb
    exact hb
  have hz : Summable (fun h : Integer => if h = 0 then ‖residueProfile N a 0 y‖ else 0) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro h hh
    simp [show h ≠ 0 by simpa using hh]
  have hne : Summable ({h : Integer | h ≠ 0}.indicator (fun h => ‖residueProfile N a h y‖)) :=
    summable_subtype_iff_indicator.mp hn
  refine (hne.add hz).congr ?_
  intro h
  by_cases hh : h = 0 <;> simp [Set.indicator, hh]

private theorem residueModel_eq_modelSeries (N : ℂ → ℂ) (a : Integer → ℂ)
    (ha : DerivativesSummable a) (p : Coordinates) (hp : p ∈ upper) :
    residueModel N a p = ZTranslatedFourierRecoverySpec.modelSeries (residueProfile N a) p := by
  let F (h : Integer) := residueProfile N a h (p 2) * phase (frequency h * horizontal p)
  have hS : Summable F := (residueProfile_summable N a ha (p 2) hp).of_norm_bounded fun h => by
    simp [F, norm_phase]
  change _ = ∑' h, F h
  rw [hS.tsum_eq_add_tsum_ite 0]
  have hz : F 0 = N criticalParameter * (p 2 : ℂ) ^ (2 - criticalParameter) := by
    simp [F, residueProfile, frequency, show phase 0 = 1 by simpa using phase_integral (0 : Integer)]
  rw [hz, residueModel]
  congr 1
  calc
    _ = ∑' h : {h : Integer | h ≠ 0}, F h.val := tsum_congr fun h =>
      (residueProfile_term N a h p).symm
    _ = _ := by
      rw [tsum_subtype {h : Integer | h ≠ 0} F]
      apply tsum_congr
      intro h
      by_cases hh : h = 0 <;> simp [Set.indicator, hh]

private theorem squareCoefficient_residueModel
    (hmodel : ZTranslatedFourierRecoverySpec.modelCoefficientStatement)
    (N : ℂ → ℂ) (a : Integer → ℂ) (ha : DerivativesSummable a)
    (y : ℝ) (hy : 0 < y) (h : Integer) :
    ZTranslatedPeriodTestSpec.squareCoefficient h (residueModel N a) y =
      residueProfile N a h y := by
  rw [← hmodel (residueProfile N a) y hy (residueProfile_summable N a ha y hy) h]
  unfold ZTranslatedPeriodTestSpec.squareCoefficient
  apply integral_congr_ae
  filter_upwards with t
  rw [residueModel_eq_modelSeries N a ha (ZTranslatedPeriodTestSpec.squareCoordinates y t) hy]

private def residueScale : ℂ :=
  BesselSpec.B criticalParameter * (elementNorm level : ℂ) ^ (-(1 / 6 : ℂ))

private theorem coefficientBound_mul (C : ℝ) (a : Integer → ℂ)
    (ha : CoefficientBound C a) (L : ℂ) :
    CoefficientBound (‖L‖ * C) (fun h => L * a h) := by
  refine ⟨?_, ?_⟩
  · intro h hh hnot
    change L * a h = 0
    rw [ha.1 h hh hnot, mul_zero]
  · intro u m n b hn hsf hb
    dsimp only
    rw [norm_mul]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (ha.2 u m n b hn hsf hb) (norm_nonneg L)

private theorem tested_model_residue
    (hmodel : ZTranslatedFourierRecoverySpec.modelCoefficientStatement)
    (ν : Character) (π : PrimaryPrime) (g : Group) (N : ℂ → ℂ)
    (hN : CuspSpec.IsMeanNumerator (CuspSpec.average ν .base g 1) N)
    (a : Integer → ℂ)
    (hcont : ∀ h : NonzeroIndex, ∃ F : ℂ → ℂ,
      MeromorphicOn F continuationDomain ∧
      EqOn F (fun s => ((elementNorm h.val ^ (1 / 6 : ℝ) : ℝ) : ℂ) *
        modeDirichlet ν g h.val s) convergenceDomain ∧ WeakSpec.HasResidue F (a h.val))
    (a₀ b₀ : ℝ) (ha : 0 < a₀) (hab : a₀ < b₀) (h : Integer)
    (φ : ℝ → ℂ) (hφ : HeightTest a₀ b₀ φ) :
    ∃ M, ZTranslatedPeriodTestSpec.ExtendsTest ν g h a₀ b₀ φ M ∧
      WeakSpec.HasResidue M (ZTranslatedPeriodTestSpec.heightPairing a₀ b₀ φ
        (residueProfile N (fun j => residueScale * a j) h)) := by
  by_cases hh : h = 0
  · subst h
    have hp : residueProfile N (fun j => residueScale * a j) 0 =
        (fun y : ℝ => N criticalParameter * (y : ℂ) ^ (2 - criticalParameter)) := by
      funext y
      simp [residueProfile]
    rw [hp]
    exact ZTranslatedPeriodTest.zero_comparison ν g a₀ b₀ ha hab φ hφ N hN
  · obtain ⟨D, hD, hD₀, hDA⟩ := hcont ⟨h, hh⟩
    have hagree : EqOn D
        (fun s => (elementNorm h : ℂ) ^ (1 / 6 : ℂ) * modeDirichlet ν g h s)
        convergenceDomain := by
      simpa only [Complex.ofReal_cpow (elementNorm_pos hh).le, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat] using hD₀
    obtain ⟨A, hA, htests⟩ := ZTranslatedPeriodTest.nonzero_meromorphic_comparison ν π g h hh
      (modeDirichlet ν g h) D hD hagree
      (fun s hs y hy => translated_square_coefficient hmodel ν g ⟨h, hh⟩ s hs y hy)
    have hAa : A = a h := tendsto_nhds_unique hA hDA
    obtain ⟨M, hM, hr⟩ := htests a₀ b₀ ha hab φ hφ
    refine ⟨M, hM, ?_⟩
    have hp : residueProfile N (fun j => residueScale * a j) h =
        (fun y => residueScale * a h * ZTranslatedPeriodTestSpec.criticalProfile h y) := by
      funext y
      simp [residueProfile, hh]
    rw [hp]
    simpa only [hAa, residueScale] using hr

/-- Assemble the translated coefficients and identify the smooth model with
the local energy residue by period testing and Fourier recovery. -/
theorem translated_expansion_conditional
    (hglue : ZTranslatedFourierRecoverySpec.glueModelsStatement)
    (hmodel : ZTranslatedFourierRecoverySpec.modelCoefficientStatement) :
    expansionStatement := by
  obtain ⟨C, hC, hcoeff⟩ :=
    translated_mode_continuation ZRecursion.coefficient_support ZRecursion.residue_spec
  let C' := ‖residueScale‖ * C
  have hC' : 0 ≤ C' := mul_nonneg (norm_nonneg _) hC
  refine ⟨C', hC', ?_⟩
  intro ν π H hg hInv d
  obtain ⟨r₀, hr₀⟩ := ZTranslatedPeriodTest.raw_residue ν π H hg hInv d
  choose a ha _ hcont using hcoeff ν
  choose N hN _ using translated_mean_residue ν
  let coeff (g : Group) (h : Integer) := residueScale * a g h
  have hbound (g : Group) : CoefficientBound C' (coeff g) :=
    coefficientBound_mul C (a g) (ha g) residueScale
  have hderiv (g : Group) : DerivativesSummable (coeff g) :=
    derivativesSummable_of_coefficientBound C' hC' _ (hbound g)
  let model (g : Group) := residueModel (N g) (coeff g)
  have hper (g : Group) (t : Integer) (p : Coordinates) :
      model g (translate (level * t) p) = model g p :=
    residueModel_periodic (N g) (coeff g) t p
  have hcompare (g : Group) (t : Integer) (a₀ b₀ : ℝ) (ha₀ : 0 < a₀) (hab : a₀ < b₀)
      (h : Integer) (φ : ℝ → ℂ) (hφ : HeightTest a₀ b₀ φ) :
      ZTranslatedPeriodTestSpec.heightPairing a₀ b₀ φ
        (ZTranslatedPeriodTestSpec.squareCoefficient h
          (r₀ ∘ translatedProjection H (g * upperShear (level * t)))) =
        ZTranslatedPeriodTestSpec.heightPairing a₀ b₀ φ
          (ZTranslatedPeriodTestSpec.squareCoefficient h (model g)) := by
    let g' := g * upperShear (level * t)
    obtain ⟨χ, hχ, hχ₁⟩ := translated_prism_cutoff hg g' (b := b₀) ha₀
    obtain ⟨M, hM, hR⟩ := tested_model_residue hmodel ν π g (N g) (hN g)
      (a g) (hcont g) a₀ b₀ ha₀ hab h φ hφ
    have hM' : ZTranslatedPeriodTestSpec.ExtendsTest ν g' h a₀ b₀ φ M := by
      refine ⟨hM.1, fun s hs => (hM.2 s hs).trans ?_⟩
      filter_upwards [nhdsWithin_le_nhds (convergence_open.mem_nhds hs)] with z hz
      exact (initial_test_shift ν g t h a₀ b₀ ha₀ φ hz).symm
    have hrawR := ZTranslatedPeriodTest.tested_translated_residue ν π H hg d r₀ hr₀
      g' a₀ b₀ ha₀ hab χ hχ hχ₁ h φ hφ M hM'
    calc
      _ = ZTranslatedPeriodTestSpec.heightPairing a₀ b₀ φ (residueProfile (N g) (coeff g) h) :=
        tendsto_nhds_unique hrawR hR
      _ = _ := by
        unfold ZTranslatedPeriodTestSpec.heightPairing
        apply setIntegral_congr_fun measurableSet_Icc
        intro y hy
        exact congrArg (fun z : ℂ => z * φ y)
          (squareCoefficient_residueModel hmodel (N g) (coeff g) (hderiv g) y
            (ha₀.trans_le hy.1) h).symm
  have hsmooth (g : Group) : ContDiffOn ℝ ∞ (model g) upper :=
    residueModel_smooth (N g) (coeff g) (hderiv g)
  obtain ⟨hInvar, htranslate, r, _, hr, hRep⟩ :=
    hglue ν π H hg d r₀ hr₀ model hsmooth (fun g t p _ => hper g t p) hcompare
  refine ⟨model 1, ?_, hsmooth 1, hInvar, ?_⟩
  · intro χ hχ
    obtain ⟨hExist, hAll⟩ := hRep χ hχ
    refine ⟨hExist, fun F hF => ?_⟩
    obtain ⟨R, hR, hRrep⟩ := hAll F hF
    exact ⟨R, hR, χ * r, hRrep, fun p =>
      congrArg (fun z => χ (project H p) * z) (hr p)⟩
  · intro g
    refine ⟨N g, coeff g, hN g, hbound g, hderiv g, ?_, htranslate g⟩
    intro p hp t
    exact (htranslate g _ (show translate (level * t) p ∈ upper from hp)).trans
      ((hper g t p).trans (htranslate g p hp).symm)

end
end LocalUniformity.Eisenstein.ZTranslates

theorem _root_.«LocalUniformity».«Eisenstein».«ZTranslates».«ramified_sum» : _root_.«LocalUniformity».«Eisenstein».«ZTranslatesSpec».«ramifiedStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZTranslates».«ramified_sum_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZTranslates».«translated_expansion» : _root_.«LocalUniformity».«Eisenstein».«ZTranslatesSpec».«expansionStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZTranslates».«translated_expansion_conditional» (@_root_.«LocalUniformity».«Eisenstein».«ZTranslatedFourierRecovery».«glue_models») (@_root_.«LocalUniformity».«Eisenstein».«ZTranslatedFourierRecovery».«model_coefficient»)
