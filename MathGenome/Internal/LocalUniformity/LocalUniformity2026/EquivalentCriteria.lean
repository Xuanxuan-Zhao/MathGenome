import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.EquivalentCriteria
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Dual
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalInverse
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.TaylorConverse
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.OriginalTwist
open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace LocalUniformity.EquivalentCriteria

noncomputable section

open EquivalentCriteriaSpec

private theorem parity_character {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero (2 * q)] (n : ℕ) :
    characterSequence (χ.changeLevel (dvd_mul_left q 2)) n =
      if 2 ∣ n then 0 else characterSequence χ n := by
  have hunit : IsUnit (n : ZMod (2 * q)) ↔ ¬ 2 ∣ n ∧ IsUnit (n : ZMod q) := by
    simp only [ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_right]
    rw [Nat.coprime_comm (n := n) (m := 2), Nat.prime_two.coprime_iff_not_dvd]
  by_cases h : 2 ∣ n
  · rw [ite_eq_left h]
    exact MulChar.map_nonunit _ (fun hu => (hunit.mp hu).1 h)
  rw [ite_eq_right h]
  by_cases hn : IsUnit (n : ZMod q)
  · have hc' := Nat.isCoprime_iff_coprime.mpr
      ((ZMod.isUnit_iff_coprime n (2 * q)).mp (hunit.mpr ⟨h, hn⟩))
    simpa [characterSequence] using χ.changeLevel_eq_cast_of_dvd' (dvd_mul_left q 2) hc'
  · exact (MulChar.map_nonunit _ (fun hu => hn (hunit.mp hu).2)).trans
      (MulChar.map_nonunit _ hn).symm

private theorem induced_mean {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero (2 * q)] (τ : ℝ) (f : ArithmeticSequence) (X : ℝ) :
    twistMagnitude (χ.changeLevel (dvd_mul_left q 2)) τ f X =
      ‖(∑ n ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => ¬ 2 ∣ n),
        f n * conjugate (characterSequence χ n) * archimedeanTwist (-τ) n) /
           (X : ℂ)‖ := by
  unfold twistMagnitude LongProductSpec.dyadicMean
  rw [Finset.sum_filter]
  congr 2
  apply Finset.sum_congr rfl
  intro n hn
  dsimp only
  rw [parity_character]
  by_cases h : 2 ∣ n <;> simp [h, conjugate]

theorem fixedTests_conditional.{u,v}
    (originalTwist : OriginalTwistSpec.originalTwistStatement.{u,v}) :
    fixedTestsStatement.{u,v} := by
  intro j hj f X H had primitiveOnly hcomplete hvan k hk N M d B F hF
  obtain ⟨hf, hmul, hX, hH, hshort⟩ := had
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hshort] with m hm
    have hpos : 0 < X m * H m := mul_pos (hm.1.trans_le hm.2) hm.1
    exact ha.trans_le (div_nonneg
      (integral_nonneg (fun x => Real.iSup_nonneg (fun _ => norm_nonneg _))) hpos.le)
  · intro η hη
    obtain ⟨X₀, H₀, Q, D, C, c, _, _, hQ, _, hC, hc, htwist⟩ := originalTwist B F hF η hη
    have hQ' : (1 : ℝ) ≤ (2 * Q : ℕ) := by exact_mod_cast (show 1 ≤ 2 * Q by omega)
    filter_upwards [hshort, (tendsto_atTop.1 hX) X₀, (tendsto_atTop.1 hH) H₀,
      hvan (2 * Q : ℕ) (max 1 C) hQ' (le_max_left _ _) c hc]
      with m hm hmX hmH hsmall
    by_contra! hlarge
    have hx : 0 < X m := hm.1.trans_le hm.2
    obtain ⟨ξ, τ, hξ, _, hτ, hodd, hall⟩ :=
      htwist (X m) (H m) (f m) hmX hmH hm.2 (hf m) (hmul m)
        (by simpa only [mul_assoc] using (le_div_iff₀ (mul_pos hx hm.1)).mp hlarge)
    have hq : (ξ.level : ℕ) ≤ Q := ξ.primitive.symm.trans_le hξ
    have hr : 1 ≤ X m / H m := (le_div_iff₀ hm.1).2 (by simpa using hm.2)
    have ht : |τ| ≤ max 1 C * (X m / H m) ^ j :=
      hτ.trans (mul_le_mul (le_max_right _ _)
        (pow_le_pow_right₀ hr (by omega)) (by positivity) (by positivity))
    cases primitiveOnly with
    | false =>
        let : NeZero (2 * (ξ.level : ℕ)) := ⟨mul_ne_zero (by decide) (NeZero.ne _)⟩
        have hs := hsmall (2 * (ξ.level : ℕ)) (by exact_mod_cast (Nat.mul_le_mul_left 2 hq))
          (ξ.character.changeLevel (dvd_mul_left (ξ.level : ℕ) 2)) (by simp) τ ht
        rw [induced_mean] at hs
        exact (not_lt_of_ge hodd) hs
    | true =>
        have hq' : (ξ.level : ℝ) ≤ (2 * Q : ℕ) := by
          exact_mod_cast (show (ξ.level : ℕ) ≤ 2 * Q by omega)
        exact (not_lt_of_ge (hall (hcomplete rfl m)))
          (hsmall (ξ.level : ℕ) hq' ξ.character (fun _ => ξ.primitive) τ ht)

private theorem dyadic_sum (a : ArithmeticSequence) {X : ℝ} (hx : 0 ≤ X) :
    ∑ n ∈ (ShortInterval.mk X X).integers, zeroExtend a n =
      ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, a n := by
  have hfloor : 0 ≤ ⌊X⌋ := Int.floor_nonneg.mpr hx
  have hs : (ShortInterval.mk X X).integers =
      (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).map ⟨Int.ofNat, Int.ofNat_injective⟩ := by
    ext n
    simp only [ShortInterval.integers, Finset.mem_Ioc, Finset.mem_map, Function.Embedding.coeFn_mk]
    rw [← two_mul, ← Int.natCast_floor_eq_floor hx,
      ← Int.natCast_floor_eq_floor (show 0 ≤ 2 * X by positivity)]
    constructor
    · intro hn
      have hn₀ : 0 ≤ n := by omega
      exact ⟨n.toNat, ⟨by omega, by omega⟩, Int.toNat_of_nonneg hn₀⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨Int.ofNat_lt.mpr hm.1, Int.ofNat_le.mpr hm.2⟩
  rw [hs, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro n hn
  have hn₀ : 0 < n := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hn).1
  simp [zeroExtend, hn₀]


private theorem polynomial_to_twists {j : ℕ} (hj : 2 ≤ j)
    {f : ℕ → ArithmeticSequence} {X H : ℕ → ℝ} (had : Admissible f X H)
    (hpoly : PolynomialVanishing j f X H) (primitiveOnly : Bool) :
    TwistVanishing primitiveOnly j f X H := by
  intro Q C hQ hC ε hε
  obtain ⟨η, H₀, hη, hH₀, htaylor⟩ := TaylorConverse.taylorConverse j hj ε C Q hε hC hQ
  filter_upwards [had.2.2.2.2, (tendsto_atTop.1 had.2.2.2.1) H₀,
    (tendsto_order.1 hpoly).2 η hη] with m hm hmH hsmall
  intro q _ hq χ _ τ ht
  by_contra! hlarge
  have hx : 0 < X m := hm.1.trans_le hm.2
  apply (not_lt_of_ge (htaylor (X m) (H m) hmH hm.2 (f m) (had.1 m)
    q hq χ τ ht ?_)) hsmall
  let a := fun n => f m n * conjugate (characterSequence χ n) * archimedeanTwist (-τ) n
  have he (n : ℤ) : zeroExtend (f m) n * conjugate (characterSequence χ n.toNat) *
      archimedeanTwist (-τ) n.toNat = zeroExtend a n := by
    by_cases h : 0 < n <;> simp [zeroExtend, a, h]
  simp_rw [he, dyadic_sum a hx.le]
  change ε ≤ ‖(∑ n ∈ Finset.Ioc ⌊X m⌋₊ ⌊2 * X m⌋₊, a n) / (X m : ℂ)‖ at hlarge
  rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le, le_div_iff₀ hx] at hlarge

private theorem tests_to_polynomial {j : ℕ} (hj : 2 ≤ j)
    {f : ℕ → ArithmeticSequence} {X H : ℕ → ℝ} (had : Admissible f X H)
    (htest : NilsequenceVanishing.{0,0} j f X H) : PolynomialVanishing j f X H := by
  obtain ⟨S, F, hF, _, hc⟩ := Circle.polynomialCircle j hj
  apply (htest _ le_rfl _ S.manifold _ S.basis F hF).congr'
  filter_upwards [had.2.2.2.2] with m hm
  rw [((hc (f m)).2.2 (X m) (H m) hm.1 hm.2).2]
  ring


open private card_div_length_le_two from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Dual
open private gowers_nonneg gowers_le_one gowers_measurable from MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalInverse

private theorem gowers_to_polynomial {j : ℕ} (hj : 2 ≤ j)
    {f : ℕ → ArithmeticSequence} {X H : ℕ → ℝ} (had : Admissible f X H)
    (hg : GowersVanishing j f X H) : PolynomialVanishing j f X H := by
  have hk : 1 ≤ j - 1 := by omega
  obtain ⟨S, hheight⟩ := CircleModel.circle (j - 1) hk
  obtain ⟨F, hF, _, hphase⟩ := CircleModel.polynomialPhase (j - 1) hk S
  obtain ⟨L, hL, hLip⟩ := hF.2.1
  let M₀ := 1 + L
  have hM₀ : 1 ≤ M₀ := by dsimp [M₀]; linarith
  have hnorm : S.basis.lipschitzNorm F ≤ M₀ :=
    add_le_add (ciSup_le hF.2.2)
      (csInf_le ⟨0, fun _ hc => hc.1⟩ ⟨hL, hLip⟩)
  have htest (g : S.manifold.AdaptedPolynomial) :
      ControlledSpec.HasTestBounds.{0,0} (j - 1) 1 M₀ M₀ (AtomSpec.nilsequence F g) :=
    ⟨_, _, le_rfl, _, _, S.basis, F, by norm_num,
      fun i l k => by
        obtain ⟨a, ha, hb⟩ := hheight i l k
        exact ⟨a, ha, hb.trans hM₀⟩,
      hnorm, hF.2.1, hF.2.2, g, rfl⟩
  obtain ⟨S', F', _, _, hcircle⟩ := Circle.polynomialCircle j hj
  have hb (m : ℕ) (n : ℤ) : ‖zeroExtend (f m) n‖ ≤ 1 := by
    by_cases h : 0 < n
    · rw [zeroExtend, ite_eq_left h]
      exact had.1 m _ (Int.pos_iff_toNat_pos.mp h)
    · simp [zeroExtend, h]
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [had.2.2.2.2] with m hm
    have he := ((hcircle (f m)).2.2 (X m) (H m) hm.1 hm.2).2
    rw [he]
    apply ha.trans_le
    exact mul_nonneg (by positivity [hm.1.trans_le hm.2, hm.1])
      (integral_nonneg (fun x => Real.iSup_nonneg (fun _ => norm_nonneg _)))
  · intro ε hε
    let ζ := min (ε / 4) (1 / 2)
    have hz : 0 < ζ := lt_min (by positivity) (by norm_num)
    have hz₁ : ζ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hzε : 2 * ζ < ε := by
      have h := min_le_left (ε / 4) (1 / 2 : ℝ)
      dsimp [ζ]
      linarith
    obtain ⟨C, _, hdual⟩ := Dual.quantitative.{0,0} (j - 1)
    obtain ⟨Q, _, _, hQ⟩ := hdual 1 M₀ ζ zero_le_one hM₀ hz hz₁
    have hR : Tendsto (fun m => 2 * ζ + Q *
        ((∫ x in Icc (X m) (2 * X m), CubeSpec.intervalGowers j
          ⟨x, H m⟩ (zeroExtend (f m)) ∂volume) / X m)) atTop (𝓝 (2 * ζ)) := by
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul hg)
    filter_upwards [had.2.2.2.2, (tendsto_atTop.1 had.2.2.2.1) 2,
      (tendsto_order.1 hR).2 ε hzε] with m hm hmH hsmall
    have hx : 0 < X m := hm.1.trans_le hm.2
    let μ := volume.restrict (Icc (X m) (2 * X m))
    let U (x : ℝ) := CubeSpec.intervalGowers j ⟨x, H m⟩ (zeroExtend (f m))
    let P (x : ℝ) := CircleSpec.localPolynomialCorrelation j (f m) x (H m)
    have hP : Integrable P μ := ((hcircle (f m)).2.2 (X m) (H m) hm.1 hm.2).1
    have hU : Integrable U μ := by
      apply IntegrableOn.of_bound (C := 1) measure_Icc_lt_top
        (gowers_measurable j (H m) (zeroExtend (f m))).aestronglyMeasurable
      exact Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (gowers_nonneg j (by omega) _ _)]
        exact gowers_le_one j (by omega) _ _ (hb m))
    have hpoint (x : ℝ) : P x / H m ≤ 2 * ζ + Q * U x := by
      let I : ShortInterval := ⟨x, H m⟩
      let : Nonempty {p : Polynomial ℝ // p.natDegree ≤ j - 1} :=
        ⟨⟨0, by simp⟩⟩
      apply (div_le_iff₀ hm.1).2
      unfold P CircleSpec.localPolynomialCorrelation
      apply ciSup_le
      rintro ⟨p, hp⟩
      obtain ⟨g, _, hg'⟩ := hphase p hp
      have he := (hQ _ (htest g)).1 I (zeroExtend (f m)) hmH
      have hj' : max 2 (j - 1 + 1) = j := by omega
      simp only [ShortInterval.average, Complex.ofReal_one, one_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (show 0 ≤ I.length from hm.1.le), hj', hg'] at he
      have hs : (∑ n ∈ I.integers, ‖zeroExtend (f m) n‖) / I.length ≤ 2 := by
        apply le_trans _ (card_div_length_le_two I hmH)
        apply div_le_div_of_nonneg_right _ hm.1.le
        simpa using Finset.sum_le_sum (s := I.integers) (fun n _ => hb m n)
      apply (div_le_iff₀ hm.1).1
      exact he.trans (add_le_add ((mul_le_mul_of_nonneg_left hs hz.le).trans_eq
        (mul_comm ζ 2)) le_rfl)
    have hvol : μ.real univ = X m := by
      dsimp [μ, Measure.real]
      rw [Measure.restrict_apply_univ]
      change volume.real (Icc (X m) (2 * X m)) = X m
      rw [Real.volume_real_Icc_of_le (by linarith)]
      ring
    have hcmp := integral_mono (hP.div_const (H m))
      ((integrable_const (2 * ζ)).add (hU.const_mul Q)) hpoint
    change (∫ x, P x / H m ∂μ) ≤ (∫ x, 2 * ζ + Q * U x ∂μ) at hcmp
    rw [integral_div, integral_add (integrable_const _) (hU.const_mul Q),
      integral_const_mul Q U, integral_const, hvol, smul_eq_mul] at hcmp
    apply lt_of_le_of_lt _ hsmall
    change (1 / (X m * H m)) * (∫ x, P x ∂μ) ≤
      2 * ζ + Q * ((∫ x, U x ∂μ) / X m)
    calc
      _ = ((∫ x, P x ∂μ) / H m) / X m := by ring
      _ ≤ _ := (div_le_iff₀ hx).2 (by
        calc
          _ = X m * (2 * ζ) + Q * (∫ x, U x ∂μ) := by field_simp [hx.ne']
          _ ≥ _ := hcmp)


theorem equivalentCriteria_conditional
    (originalTwist : OriginalTwistSpec.originalTwistStatement.{0,0}) :
    equivalentCriteriaStatement := by
  intro j hj f X H had
  have htf := fixedTests_conditional originalTwist j hj f X H had false (by simp)
  have htg : NilsequenceVanishing.{0,0} j f X H → GowersVanishing j f X H :=
    LocalInverse.meanGowers j hj f X H (fun m n hn => (had.1 m n hn).trans (by norm_num))
      had.2.2.1 had.2.2.2.1 had.2.2.2.2
  have hgp := gowers_to_polynomial hj had
  have hpt := polynomial_to_twists hj had
  exact ⟨⟨fun hg => htf (hpt (hgp hg) false), htg⟩,
    ⟨hgp, fun hp => htg (htf (hpt hp false))⟩,
    ⟨fun hg => hpt (hgp hg) false, fun ht => htg (htf ht)⟩,
    fun hc => ⟨fun hg => hpt (hgp hg) true,
      fun ht => htg (fixedTests_conditional originalTwist j hj f X H had true (fun _ => hc) ht)⟩⟩

end

end LocalUniformity.EquivalentCriteria

universe v8_closure_da4a9fa9c81fd73e_u0 v8_closure_da4a9fa9c81fd73e_u1
theorem _root_.«LocalUniformity».«EquivalentCriteria».«equivalentCriteria» : _root_.«LocalUniformity».«EquivalentCriteriaSpec».«equivalentCriteriaStatement» :=
  @_root_.«LocalUniformity».«EquivalentCriteria».«equivalentCriteria_conditional» (@_root_.«LocalUniformity».«OriginalTwist».«originalTwist».{0, 0})
theorem _root_.«LocalUniformity».«EquivalentCriteria».«fixedTests» : _root_.«LocalUniformity».«EquivalentCriteriaSpec».«fixedTestsStatement».{v8_closure_da4a9fa9c81fd73e_u0, v8_closure_da4a9fa9c81fd73e_u1} :=
  @_root_.«LocalUniformity».«EquivalentCriteria».«fixedTests_conditional».{v8_closure_da4a9fa9c81fd73e_u0, v8_closure_da4a9fa9c81fd73e_u1} (@_root_.«LocalUniformity».«OriginalTwist».«originalTwist».{v8_closure_da4a9fa9c81fd73e_u0, v8_closure_da4a9fa9c81fd73e_u1})
