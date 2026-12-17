import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BackgroundProjection
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.HighestDifference
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.DiffuseAverages
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.MeanProjection
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Fourier
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Batteries.Tactic.OpenPrivate

open Filter Function MeasureTheory Set
open scoped Topology BigOperators
open ComplexShiftLimits.MeanProjection (invariantField_le koopman)
open ComplexShiftLimits.EntropySpec (completedField)

namespace ArithmeticShiftLaws

universe u

noncomputable section

abbrev backgroundTest := @BackgroundProjectionSpec.backgroundTest

private theorem continuous_backgroundShift {I : Type*} :
    Continuous (@BackgroundSpec.backgroundShift I) :=
  ((continuous_id.add continuous_const).comp continuous_fst).prodMk
    (continuous_snd.fst.prodMk (ShiftLimits.continuous_shift.comp continuous_snd.snd))

open private circlePolish from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TaylorPaths

private theorem preserving_backgroundShift {I : Type*} [Countable I]
    (μ : BackgroundSpec.Law I) (h : BackgroundSpec.IsAllowedBackground μ) :
    MeasurePreserving BackgroundSpec.backgroundShift
      (μ : Measure (BackgroundSpec.Point I)) μ := by
  let : PolishSpace Circle := circlePolish
  obtain ⟨N, t, _, hlim⟩ := h
  have hmap := ComplexShiftLimits.BackgroundJoining.markedStationary
    (fun j n i => BackgroundSpec.frequencyPhase (t j i) n) N μ hlim
  exact ⟨continuous_backgroundShift.measurable,
    congrArg (fun ρ : BackgroundSpec.Law I => (ρ : Measure (BackgroundSpec.Point I))) hmap⟩

private def residueMultiplier (k : ℤ) (q : ℕ+) : Circle :=
  letI : NeZero q.val := ⟨q.ne_zero⟩
  ZMod.toCircle (k : ZMod q.val)

private theorem continuous_residueCharacter (k : ℤ) (q : ℕ+) :
    Continuous (residueCharacter k q) := by
  letI : NeZero q.val := ⟨q.ne_zero⟩
  exact (continuous_of_discreteTopology (f := fun r : ZMod q.val =>
    ZMod.toCircle ((k : ZMod q.val) * r))).comp
      (OrdinaryV89.ProfiniteInt.continuous_residue q.val)

private theorem residueCharacter_step (k : ℤ) (q : ℕ+) (z : ResidueSpecs.profiniteIntValue) :
    residueCharacter k q (ResidueSpecs.translateValue 1 z) =
      residueMultiplier k q * residueCharacter k q z := by
  letI : NeZero q.val := ⟨q.ne_zero⟩
  change ZMod.toCircle ((k : ZMod q.val) *
    ResidueSpecs.residueValue q.val (z + (1 : ResidueSpecs.profiniteIntValue))) = _
  simp only [map_add, map_one, mul_add, mul_one, AddChar.map_add_eq_mul]
  exact mul_comm _ _

private theorem residueCharacter_trivial (k : ℤ) (q : ℕ+) :
    (∀ z, residueCharacter k q z = 1) ↔ residueMultiplier k q = 1 := by
  letI : NeZero q.val := ⟨q.ne_zero⟩
  constructor
  · intro h
    simpa [residueCharacter, InvariantDataSpec.residueCharacter, residueMultiplier] using
      h (1 : ResidueSpecs.profiniteIntValue)
  · intro h z
    have hk : (k : ZMod q.val) = 0 := ZMod.injective_toCircle (h.trans
      (AddChar.map_zero_eq_one ZMod.toCircle).symm)
    change ZMod.toCircle ((k : ZMod q.val) * _) = _
    simp [hk]

private theorem measurable_backgroundTest {I : Type*} {b : ℝ → ℂ} (hb : Measurable b)
    (k : ℤ) (q : ℕ+) (a : MonomialExponents I) : Measurable (backgroundTest b k q a) :=
  ((hb.comp measurable_snd.fst).mul
    ((continuous_subtype_val.comp (continuous_residueCharacter k q)).measurable.comp
      measurable_fst)).mul (measurable_subtype_coe.comp (measurablePathMonomial a))

private theorem memLp_backgroundTest {I : Type*} (μ : BackgroundSpec.Law I)
    {b : ℝ → ℂ} (hb : Measurable b) (C : ℝ) (hC : ∀ u, ‖b u‖ ≤ C)
    (k : ℤ) (q : ℕ+) (a : MonomialExponents I) :
    MemLp (backgroundTest b k q a) 2 (μ : Measure (BackgroundSpec.Point I)) := by
  apply MemLp.of_bound (measurable_backgroundTest hb k q a).aestronglyMeasurable C
  exact Eventually.of_forall fun x => by
    simpa [backgroundTest, BackgroundProjectionSpec.backgroundTest, norm_mul, Circle.norm_coe]
      using hC x.2.1

open private coe_koopman_average from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.MeanProjection

private theorem norm_Lp_eq_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (F : Lp ℂ 2 P) :
    ‖F‖ = (∫ x, ‖F x‖ ^ 2 ∂P) ^ ((2 : ℝ)⁻¹) := by
  rw [Lp.norm_def, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) (Lp.aestronglyMeasurable F)]
  norm_num [Real.rpow_natCast]

private theorem condExp_invariant_test {I : Type*} [Countable I]
    (μ : BackgroundSpec.Law I) (h : BackgroundSpec.IsAllowedBackground μ)
    {b : ℝ → ℂ} (hb : Measurable b) (C : ℝ) (hC : ∀ u, ‖b u‖ ≤ C)
    (k : ℤ) (q : ℕ+) (a : MonomialExponents I) :
    let P := (μ : Measure (BackgroundSpec.Point I))
    let S := @BackgroundSpec.backgroundShift I
    let f := backgroundTest b k q a
    let keep := (∀ z, residueCharacter k q z = 1) ∧ pathMonomial a ∘ S =ᵐ[P] pathMonomial a
    (keep → P[f | invariantField P S] =ᵐ[P] f) ∧
    (¬ keep → P[f | invariantField P S] =ᵐ[P] 0) := by
  classical
  dsimp only
  let P := (μ : Measure (BackgroundSpec.Point I))
  let S := @BackgroundSpec.backgroundShift I
  let f := backgroundTest b k q a
  let M := pathMonomial a
  let χ : BackgroundSpec.Point I → Circle := fun x => residueCharacter k q x.1
  let c := residueMultiplier k q
  have hS := preserving_backgroundShift μ h
  have hχ : χ ∘ S = fun x => c * χ x := funext fun x => residueCharacter_step k q x.1
  have hf := memLp_backgroundTest μ hb C hC k q a
  have hfm := measurable_backgroundTest hb k q a
  have hm := invariantField_le (μ := P) (T := S)
  by_cases hM : M ∘ S =ᵐ[P] M
  · have heig : f ∘ S =ᵐ[P] fun x => (c : ℂ) * f x := by
      filter_upwards [hM] with x hx
      change M (S x) = M x at hx
      have hc := congrFun hχ x
      change χ (S x) = c * χ x at hc
      change b x.2.1 * (χ (S x) : ℂ) * (M (S x) : ℂ) = _
      rw [hx, hc, Circle.coe_mul]
      change _ = (c : ℂ) * (b x.2.1 * (χ x : ℂ) * (M x : ℂ))
      ring
    constructor
    · intro hk
      have hc : c = 1 := (residueCharacter_trivial k q).mp hk.1
      have hfi : f ∘ S =ᵐ[P] f := by simpa [hc] using heig
      have hmeas : Measurable[invariantField P S] f := by
        intro A hA
        refine ⟨hfm hA, ?_⟩
        filter_upwards [hfi] with x hx
        exact congrArg (fun y => y ∈ A) hx
      rw [condExp_of_stronglyMeasurable hm hmeas.stronglyMeasurable
        (hf.integrable (by norm_num))]
    · intro hk
      have hc : (c : ℂ) ≠ 1 := by
        intro hc
        exact hk ⟨(residueCharacter_trivial k q).mpr (Subtype.ext hc), hM⟩
      have hzero : ∀ A, MeasurableSet[invariantField P S] A → ∫ x in A, f x ∂P = 0 := by
        intro A hA
        have hAs : MeasurableSet A ∧ S ⁻¹' A =ᵐ[P] A := hA
        have hind : (A.indicator f) ∘ S =ᵐ[P] fun x => (c : ℂ) * A.indicator f x := by
          filter_upwards [hAs.2, heig] with x hx hfx
          change (S x ∈ A) = (x ∈ A) at hx
          change f (S x) = (c : ℂ) * f x at hfx
          change A.indicator f (S x) = _
          by_cases hxa : x ∈ A
          · have hsa : S x ∈ A := hx.mpr hxa
            simp [hxa, hsa, hfx]
          · have hsa : S x ∉ A := by simpa only [hx] using hxa
            simp [hxa, hsa]
        have hinteg : (∫ x, ((A.indicator f) ∘ S) x ∂P) = ∫ x, A.indicator f x ∂P := by
          have hmap := integral_map (μ := P) hS.measurable.aemeasurable
            ((hfm.indicator hAs.1).aestronglyMeasurable)
          rw [hS.map_eq] at hmap
          exact hmap.symm
        rw [integral_congr_ae hind, integral_const_mul, integral_indicator hAs.1] at hinteg
        exact (mul_eq_zero.mp (show ((c : ℂ) - 1) * (∫ x in A, f x ∂P) = 0 by
          rw [sub_mul, one_mul, hinteg, sub_self])).resolve_left (sub_ne_zero.mpr hc)
      refine (ae_eq_condExp_of_forall_setIntegral_eq hm (hf.integrable (by norm_num))
        (fun A hA _ => integrableOn_zero) (fun A hA _ => ?_)
        stronglyMeasurable_zero.aestronglyMeasurable).symm
      change (∫ x in A, (0 : ℂ) ∂P) = ∫ x in A, f x ∂P
      rw [hzero A hA, integral_zero]
  · obtain ⟨d, hd, hdiff⟩ := (highestDifference μ a h).resolve_left hM
    let V := M * χ
    have hV : Measurable V := (measurablePathMonomial a).mul
      ((continuous_residueCharacter k q).measurable.comp measurable_fst)
    have hdiffV := diffuseEigenphase S M χ c d hd hS
      (measurablePathMonomial a).aemeasurable (Eventually.of_forall (congrFun hχ)) hdiff
    have hlim := diffuseWeightedAverageL2 S V (fun x => b x.2.1) d hd hS hV.aemeasurable
      hdiffV (hb.comp measurable_snd.fst).aemeasurable EventuallyEq.rfl
      ⟨C, Eventually.of_forall fun x => hC x.2.1⟩
    let F := hf.toLp f
    let A := fun N => birkhoffAverage ℂ (koopman hS) id N F
    have hA (N : ℕ) : (A N : BackgroundSpec.Point I → ℂ) =ᵐ[P]
        birkhoffAverage ℂ S f N :=
      (coe_koopman_average hS F N).trans
        (hS.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℂ hf.coeFn_toLp N)
    obtain ⟨p, hp, hpcond⟩ := MeanProjection.koopmanMeanConditionalExpectation hS F
    have hnorm := (continuous_norm.tendsto p).comp hp
    have heq (N : ℕ) : ‖A N‖ =
        (∫ x, ‖(N : ℂ)⁻¹ * ∑ j ∈ Finset.range N,
          b (S^[j] x).2.1 * (V (S^[j] x) : ℂ)‖ ^ 2 ∂P) ^ ((2 : ℝ)⁻¹) := by
      rw [norm_Lp_eq_integral_sq]
      congr 1
      apply integral_congr_ae
      filter_upwards [hA N] with x hx
      rw [hx]
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
      apply congrArg (fun z : ℂ => ‖(N : ℂ)⁻¹ * z‖ ^ 2)
      apply Finset.sum_congr rfl
      intro j _
      simp only [f, backgroundTest, BackgroundProjectionSpec.backgroundTest, V, Pi.mul_apply,
        Circle.coe_mul, M, χ]
      ring
    have hnorm0 : Tendsto (fun N => ‖A N‖) atTop (𝓝 0) := by
      simp_rw [heq]
      have ht := (Real.continuousAt_rpow_const 0 ((2 : ℝ)⁻¹)
        (Or.inr (by norm_num))).tendsto.comp hlim
      simpa [Function.comp_def, Real.zero_rpow (show (2 : ℝ)⁻¹ ≠ 0 by norm_num)] using ht
    have hp0 : p = 0 := norm_eq_zero.mp (tendsto_nhds_unique hnorm hnorm0)
    have hcond := hpcond.trans (condExp_congr_ae hf.coeFn_toLp)
    rw [hp0] at hcond
    exact ⟨fun hk => (hM hk.2).elim, fun _ => hcond.symm.trans (Lp.coeFn_zero ℂ 2 P)⟩

private theorem residueCharacter_mul (k l : ℤ) (q r : ℕ+)
    (z : ResidueSpecs.profiniteIntValue) :
    residueCharacter k q z * residueCharacter l r z =
      residueCharacter (k * (r.val : ℤ) + l * (q.val : ℤ)) (q * r) z := by
  let Q := q * r
  letI : NeZero q.val := ⟨q.ne_zero⟩
  letI : NeZero r.val := ⟨r.ne_zero⟩
  letI : NeZero Q.val := ⟨Q.ne_zero⟩
  let n := (ResidueSpecs.residueValue Q.val z).val
  have hQ : ResidueSpecs.residueValue Q.val z = (n : ZMod Q.val) :=
    (ZMod.natCast_zmod_val _).symm
  have hq : ResidueSpecs.residueValue q.val z = (n : ZMod q.val) := by
    rw [← OrdinaryV89.ProfiniteInt.residue_compatible q.val Q.val (dvd_mul_right _ _) z]
    change ZMod.castHom _ _ (ResidueSpecs.residueValue Q.val z) = _
    rw [hQ, map_natCast]
  have hr : ResidueSpecs.residueValue r.val z = (n : ZMod r.val) := by
    rw [← OrdinaryV89.ProfiniteInt.residue_compatible r.val Q.val (dvd_mul_left _ _) z]
    change ZMod.castHom _ _ (ResidueSpecs.residueValue Q.val z) = _
    rw [hQ, map_natCast]
  apply Subtype.ext
  simp only [Circle.coe_mul, residueCharacter, InvariantDataSpec.residueCharacter]
  change (ZMod.toCircle ((k : ZMod q.val) * ResidueSpecs.residueValue q.val z) : ℂ) *
    (ZMod.toCircle ((l : ZMod r.val) * ResidueSpecs.residueValue r.val z) : ℂ) =
      (ZMod.toCircle (((k * (r.val : ℤ) + l * (q.val : ℤ) : ℤ) : ZMod Q.val) *
        ResidueSpecs.residueValue Q.val z) : ℂ)
  rw [hq, hr, hQ]
  simp only [← Int.cast_natCast (R := ZMod q.val) n,
    ← Int.cast_natCast (R := ZMod r.val) n, ← Int.cast_natCast (R := ZMod Q.val) n,
    ← Int.cast_mul, ZMod.toCircle_intCast, ← Complex.exp_add]
  congr 1
  have hqn : (q.val : ℂ) ≠ 0 := by exact_mod_cast q.ne_zero
  have hrn : (r.val : ℂ) ≠ 0 := by exact_mod_cast r.ne_zero
  have hqr : (Q.val : ℂ) = (q.val : ℂ) * (r.val : ℂ) := by
    change ((q.val * r.val : ℕ) : ℂ) = _
    push_cast
    rfl
  rw [hqr]
  push_cast
  field_simp

private theorem residueCharacter_one_zpow (q : ℕ+) (k : ℤ)
    (z : ResidueSpecs.profiniteIntValue) :
    residueCharacter 1 q z ^ k = residueCharacter k q z := by
  letI : NeZero q.val := ⟨q.ne_zero⟩
  change ZMod.toCircle (((1 : ℤ) : ZMod q.val) * _) ^ k = ZMod.toCircle _
  rw [← AddChar.map_zsmul_eq_zpow]
  congr 1
  simp [zsmul_eq_mul]

open private pathMonomial_add from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.HighestDifference

private theorem pathMonomial_single {I : Type*} (i : I × ℤ) (k : ℤ)
    (x : BackgroundSpec.Point I) :
    pathMonomial (Finsupp.single i k) x = x.2.2 i.2 i.1 ^ k :=
  Finsupp.prod_single_index (zpow_zero _)

private theorem backgroundTest_mul {I : Type*} (b d : ℝ → ℂ) (k l : ℤ) (q r : ℕ+)
    (a e : MonomialExponents I) (x : BackgroundSpec.Point I) :
    backgroundTest b k q a x * backgroundTest d l r e x =
      backgroundTest (b * d) (k * (r.val : ℤ) + l * (q.val : ℤ)) (q * r) (a + e) x := by
  simp only [backgroundTest, BackgroundProjectionSpec.backgroundTest, Pi.mul_apply,
    ← residueCharacter_mul, pathMonomial_add, Circle.coe_mul]
  ring

-- Embed the real position in an open half-circle to use the cylinder Fourier theorem.
private def positionCircle (u : ℝ) : Circle := Circle.exp (Real.arctan u)

private abbrev BackgroundCoordinate (I : Type*) := Option (ℕ+ ⊕ (I × ℤ))

private def readCoordinate {I : Type*} (x : BackgroundSpec.Point I) :
    BackgroundCoordinate I → Circle
  | none => positionCircle x.2.1
  | some (Sum.inl q) => residueCharacter 1 q x.1
  | some (Sum.inr ih) => x.2.2 ih.2 ih.1

private theorem continuous_readCoordinate {I : Type*} : Continuous (@readCoordinate I) := by
  refine continuous_pi fun j => ?_
  rcases j with _ | (q | ih)
  · exact Circle.exp.continuous.comp (Real.continuous_arctan.comp continuous_snd.fst)
  · exact (continuous_residueCharacter 1 q).comp continuous_fst
  · exact (continuous_apply ih.1).comp ((continuous_apply ih.2).comp continuous_snd.snd)

private theorem injective_readCoordinate {I : Type*} : Injective (@readCoordinate I) := by
  intro x y h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply OrdinaryV89.ProfiniteInt.ext_of_residue
    intro q hq
    let Q : ℕ+ := ⟨q, Nat.pos_of_ne_zero (NeZero.ne q)⟩
    have e := congrFun h (some (Sum.inl Q))
    apply ZMod.injective_toCircle
    change ZMod.toCircle (((1 : ℤ) : ZMod q) * ResidueSpecs.residueValue q x.1) =
      ZMod.toCircle (((1 : ℤ) : ZMod q) * ResidueSpecs.residueValue q y.1) at e
    rwa [Int.cast_one, one_mul, one_mul] at e
  · have e : Circle.exp (Real.arctan x.2.1) = Circle.exp (Real.arctan y.2.1) :=
      congrFun h none
    apply Real.arctan_injective
    apply Circle.exp_injOn_Icc (a := -(Real.pi / 2)) (b := Real.pi / 2)
      (by linarith [Real.pi_pos]) _ _ e
    all_goals exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  · exact funext fun h0 => funext fun i => congrFun h (some (Sum.inr (i,h0)))

private theorem coordinate_power_is_test {I : Type*} (j : BackgroundCoordinate I) (k : ℤ) :
    ∃ (b : ℝ → ℂ) (l : ℤ) (q : ℕ+) (a : MonomialExponents I),
      Measurable b ∧ (∃ C : ℝ, ∀ u, ‖b u‖ ≤ C) ∧
      ∀ x : BackgroundSpec.Point I, (readCoordinate x j : ℂ) ^ k = backgroundTest b l q a x := by
  have hz (q : ℕ+) (x : BackgroundSpec.Point I) : residueCharacter 0 q x.1 = 1 := by
    simp [residueCharacter, InvariantDataSpec.residueCharacter]
  rcases j with _ | (q | ih)
  · let b := fun u => (positionCircle u ^ k : Circle)
    refine ⟨fun u => (b u : ℂ), 0, 1, 0, ?_, ⟨1, fun u => (Circle.norm_coe _).le⟩, ?_⟩
    · exact measurable_subtype_coe.comp
        (((Circle.exp.continuous.comp Real.continuous_arctan).zpow k).measurable)
    · intro x
      simp [readCoordinate, b, backgroundTest, BackgroundProjectionSpec.backgroundTest,
        hz, InvariantDataSpec.pathMonomial, Circle.coe_zpow]
  · refine ⟨1, k, q, 0, measurable_const, ⟨1, by simp⟩, fun x => ?_⟩
    simp [readCoordinate, backgroundTest, BackgroundProjectionSpec.backgroundTest,
      InvariantDataSpec.pathMonomial, ← Circle.coe_zpow, residueCharacter_one_zpow]
  · refine ⟨1, 0, 1, Finsupp.single ih k, measurable_const, ⟨1, by simp⟩, fun x => ?_⟩
    simp [readCoordinate, backgroundTest, BackgroundProjectionSpec.backgroundTest,
      hz, pathMonomial_single, Circle.coe_zpow]

private theorem cylinder_is_backgroundTest {I : Type*}
    (H : Finset (BackgroundCoordinate I)) (e : BackgroundCoordinate I → ℤ) :
    ∃ (b : ℝ → ℂ) (k : ℤ) (q : ℕ+) (a : MonomialExponents I),
      Measurable b ∧ (∃ C : ℝ, ∀ u, ‖b u‖ ≤ C) ∧
      ∀ x : BackgroundSpec.Point I,
        ComplexShiftLimits.FourierTestsSpec.cylinderMonomial H e (readCoordinate x) =
          backgroundTest b k q a x := by
  classical
  change ∃ b k q a, Measurable b ∧ (∃ C : ℝ, ∀ u, ‖b u‖ ≤ C) ∧
    ∀ x, (∏ j ∈ H, (readCoordinate x j : ℂ) ^ e j) = backgroundTest b k q a x
  induction H using Finset.induction_on with
  | empty =>
      refine ⟨1, 0, 1, 0, measurable_const, ⟨1, by simp⟩, fun x => ?_⟩
      have hz : residueCharacter 0 1 x.1 = 1 :=
        (residueCharacter_trivial 0 1).mpr (by
          change ZMod.toCircle ((0 : ℤ) : ZMod 1) = 1
          rw [Int.cast_zero, AddChar.map_zero_eq_one]) x.1
      simp [backgroundTest, BackgroundProjectionSpec.backgroundTest, hz, InvariantDataSpec.pathMonomial]
  | insert j H hj ih =>
      obtain ⟨b, k, q, a, hb, ⟨B, hB⟩, hEq⟩ := coordinate_power_is_test (I := I) j (e j)
      obtain ⟨d, l, r, f, hd, ⟨D, hD⟩, hF⟩ := ih
      refine ⟨b * d, k * (r.val : ℤ) + l * (q.val : ℤ), q * r, a + f, hb.mul hd, ⟨B * D, fun u => ?_⟩, fun x => ?_⟩
      · simpa [Pi.mul_apply, norm_mul] using
          mul_le_mul (hB u) (hD u) (norm_nonneg _) ((norm_nonneg _).trans (hB u))
      · rw [Finset.prod_insert hj, hEq, hF, backgroundTest_mul]

theorem denseBackgroundTests : BackgroundProjectionSpec.denseBackgroundTests := by
  intro I _ μ
  classical
  let : PolishSpace Circle := circlePolish
  let P := (μ : Measure (BackgroundSpec.Point I))
  let X := @readCoordinate I
  have hX : MeasurableEmbedding X := continuous_readCoordinate.measurableEmbedding injective_readCoordinate
  let Q := P.map X
  let : IsFiniteMeasure Q := Measure.isFiniteMeasure_map _ _
  have hpres : MeasurePreserving X P Q := ⟨hX.measurable, rfl⟩
  let T := Lp.compMeasurePreservingₗᵢ ℂ X hpres (E := ℂ) (p := 2)
  have hsurj : Surjective T := by
    intro f
    let g := (f : BackgroundSpec.Point I → ℂ) ∘ hX.invFun
    have hg : g ∘ X = f := funext fun x => congrArg f (hX.leftInverse_invFun x)
    have hgLp : MemLp g 2 Q := hX.memLp_map_measure_iff.mpr (hg ▸ Lp.memLp f)
    refine ⟨hgLp.toLp g, Lp.ext ?_⟩
    exact (Lp.coeFn_compMeasurePreserving _ hpres).trans
      ((hpres.quasiMeasurePreserving.ae_eq_comp hgLp.coeFn_toLp).trans
        (Eventually.of_forall (congrFun hg)))
  have hd := Fourier.cylinderL2Density Q
  have hDense := hsurj.denseRange.dense_image T.continuous hd
  apply hDense.mono
  change (⇑T.toLinearMap) '' _ ⊆ _
  rw [← Submodule.map_coe, Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨_, ⟨⟨H, e⟩, rfl⟩, rfl⟩
  obtain ⟨b, k, q, a, hb, hC, hEq⟩ := cylinder_is_backgroundTest (I := I) H e
  exact ⟨b, k, q, a, hb, hC, (Lp.coeFn_compMeasurePreserving _ hpres).trans
    ((hpres.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp Q (𝕜 := ℂ)
      (ComplexShiftLimits.FourierTestsSpec.cylinderMonomial H e))).trans
      (Eventually.of_forall hEq))⟩

private theorem uncompletedData_le {I : Type*} [Countable I]
    (μ : BackgroundSpec.Law I) :
    let P := (μ : Measure (BackgroundSpec.Point I))
    MeasurableSpace.comap (invariantData P) inferInstance ≤
      invariantField P BackgroundSpec.backgroundShift := by
  intro P A hA
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  refine ⟨measurableInvariantData P hB, ?_⟩
  filter_upwards [aeInvariantDataShift P] with x hx
  exact congrArg (fun y => y ∈ B) hx

private theorem measurable_test_of_keep {I : Type*} {P : Measure (BackgroundSpec.Point I)}
    {b : ℝ → ℂ} (hb : Measurable b) (k : ℤ) (q : ℕ+) (a : MonomialExponents I)
    (hk : ∀ z, residueCharacter k q z = 1)
    (ha : pathMonomial a ∘ BackgroundSpec.backgroundShift =ᵐ[P] pathMonomial a) :
    Measurable[MeasurableSpace.comap (invariantData P) inferInstance]
      (backgroundTest b k q a) := by
  let j : InvariantMonomial P := ⟨a, ha⟩
  let g : ℝ × (InvariantMonomial P → Circle) → ℂ := fun y => b y.1 * (y.2 j : ℂ)
  have hg : Measurable g := (hb.comp measurable_fst).mul
    (measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_snd))
  have hgd : Measurable[MeasurableSpace.comap (invariantData P) inferInstance]
      (g ∘ invariantData P) := hg.comp (Measurable.of_comap_le le_rfl)
  convert hgd using 1
  funext x
  simp [backgroundTest, BackgroundProjectionSpec.backgroundTest, hk, g, j,
    invariantData, InvariantDataSpec.invariantData]

private theorem field_of_dense_tests (hdense : BackgroundProjectionSpec.denseBackgroundTests.{u}) :
    BackgroundProjectionSpec.backgroundInvariantField.{u} := by
  intro I _ μ h
  classical
  let P := (μ : Measure (BackgroundSpec.Point I))
  let S := @BackgroundSpec.backgroundShift I
  let F := invariantField P S
  let D := MeasurableSpace.comap (invariantData P) inferInstance
  letI : MeasurableSpace (BackgroundSpec.Point I) := Prod.instMeasurableSpace
  have hm : F ≤ (inferInstance : MeasurableSpace (BackgroundSpec.Point I)) :=
    invariantField_le (μ := P) (T := S)
  have hDF : D ≤ F := uncompletedData_le μ
  let E := lpMeas ℂ ℂ D 2 P
  let T : Lp ℂ 2 P →L[ℂ] Lp ℂ 2 P :=
    (lpMeas ℂ ℂ F 2 P).subtypeL.comp (condExpL2 ℂ ℂ hm)
  -- The preimage of the data subspace under invariant projection is closed.
  have hspan : ∀ f : Lp ℂ 2 P, T f ∈ E := by
    have hclosed : IsClosed (T ⁻¹' (E : Set (Lp ℂ 2 P))) := (isClosed_aestronglyMeasurable (F := ℂ) (p := 2) (μ := P) (hDF.trans hm)).preimage T.continuous
    have hsubset : ∀ f ∈ {f : Lp ℂ 2 P | ∃ (b : ℝ → ℂ) (k : ℤ) (q : ℕ+)
        (a : MonomialExponents I),
        Measurable b ∧ (∃ C : ℝ, ∀ u, ‖b u‖ ≤ C) ∧
          (f : BackgroundSpec.Point I → ℂ) =ᵐ[P] backgroundTest b k q a},
        f ∈ E.comap T.toLinearMap := by
      rintro f ⟨b, k, q, a, hb, ⟨C, hC⟩, hf⟩
      have hce := (Lp.memLp f).condExpL2_ae_eq_condExp (𝕜 := ℂ) hm
      rw [Lp.toLp_coeFn] at hce
      have ht : (T f : BackgroundSpec.Point I → ℂ) =ᵐ[P]
          P[backgroundTest b k q a | F] := hce.trans (condExp_congr_ae hf)
      have hr := condExp_invariant_test μ h hb C hC k q a
      change T f ∈ lpMeas ℂ ℂ D 2 P
      by_cases hk : (∀ z, residueCharacter k q z = 1) ∧ pathMonomial a ∘ S =ᵐ[P] pathMonomial a
      · exact mem_lpMeas_iff_aestronglyMeasurable.mpr
          ((measurable_test_of_keep hb k q a hk.1 hk.2).stronglyMeasurable.aestronglyMeasurable.congr
            (ht.trans (hr.1 hk)).symm)
      · have hz : T f = 0 := Lp.ext ((ht.trans (hr.2 hk)).trans (Lp.coeFn_zero ℂ 2 P).symm)
        change T f ∈ E
        rw [hz]
        exact E.zero_mem
    have hle := Submodule.span_le.mpr hsubset
    intro f
    apply closure_minimal hle hclosed
    exact hdense μ f
  apply le_antisymm
  · intro A hA
    obtain ⟨B, hB, hAB⟩ := hA
    -- Recover an event in the data field from a measurable version of its indicator.
    let f := indicatorConstLp 2 (hm B hB) (measure_ne_top P B) (1 : ℂ)
    have hfix : T f = f := condExpL2_indicator_of_measurable hm hB (measure_ne_top P B) 1
    obtain ⟨g, hg, hfg⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp
      (show f ∈ lpMeas ℂ ℂ D 2 P from hfix ▸ hspan f)
    have hcoe : (f : BackgroundSpec.Point I → ℂ) =ᵐ[P] B.indicator (fun _ => (1 : ℂ)) :=
      indicatorConstLp_coeFn
    have heq := hcoe.symm.trans hfg
    refine ⟨g ⁻¹' {0}ᶜ, hg.measurable (measurableSet_singleton _).compl, hAB.trans ?_⟩
    filter_upwards [heq] with x hx
    change B.indicator (fun _ => (1 : ℂ)) x = g x at hx
    change (x ∈ B) = (g x ∈ ({0} : Set ℂ)ᶜ)
    by_cases hxb : x ∈ B
    · rw [indicator_of_mem hxb] at hx
      simp [hxb, ← hx]
    · rw [indicator_of_notMem hxb] at hx
      simp [hxb, ← hx]
  · intro A hA
    obtain ⟨B, hB, hAB⟩ := hA
    exact ⟨B, hDF B hB, hAB⟩

private theorem ambient_invariantDataField {I : Type u} [Countable I]
    (μ : BackgroundSpec.Law I) (h : BackgroundSpec.IsAllowedBackground μ)
    (he : BackgroundProjectionSpec.backgroundInvariantField.{u}) :
    invariantDataField (μ : Measure (BackgroundSpec.Point I)) ⊓ inferInstance =
      invariantField (μ : Measure (BackgroundSpec.Point I)) BackgroundSpec.backgroundShift := by
  have heq : completedField (μ : Measure (BackgroundSpec.Point I))
      (invariantField (μ : Measure (BackgroundSpec.Point I)) BackgroundSpec.backgroundShift) =
      invariantDataField (μ : Measure (BackgroundSpec.Point I)) := he μ h
  rw [← heq]
  let P := (μ : Measure (BackgroundSpec.Point I))
  let S := @BackgroundSpec.backgroundShift I
  have hS := preserving_backgroundShift μ h
  apply le_antisymm
  · intro A hA
    obtain ⟨hAs, hAm⟩ := hA
    obtain ⟨B, hB, hAB⟩ := hAs
    have hBinv : MeasurableSet B ∧ S ⁻¹' B =ᵐ[P] B := hB
    exact ⟨hAm, ((hS.quasiMeasurePreserving.ae_eq_comp hAB : _)).trans
      (hBinv.2.trans hAB.symm)⟩
  · apply le_inf
    · intro A hA
      exact ⟨A, hA, EventuallyEq.rfl⟩
    · exact invariantField_le

private theorem conditional_of_field (he : BackgroundProjectionSpec.backgroundInvariantField.{u}) :
    BackgroundProjectionSpec.backgroundConditionalExpectation.{u} := by
  intro I _ μ h b k q a hb hC
  dsimp only
  rw [ambient_invariantDataField μ h he]
  obtain ⟨C, hC⟩ := hC
  exact condExp_invariant_test μ h hb C hC k q a

theorem backgroundInvariantField : BackgroundProjectionSpec.backgroundInvariantField.{u} :=
  field_of_dense_tests (denseBackgroundTests.{u})

theorem backgroundConditionalExpectation : BackgroundProjectionSpec.backgroundConditionalExpectation.{u} :=
  conditional_of_field (backgroundInvariantField.{u})

end

end ArithmeticShiftLaws
