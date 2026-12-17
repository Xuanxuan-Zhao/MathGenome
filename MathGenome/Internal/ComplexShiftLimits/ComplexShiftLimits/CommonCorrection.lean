import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CommonCorrection
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointTests
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CommonLive
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralRadius
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace ComplexShiftLimits.CommonCorrection

open ShiftSpec ResidueSpec PowerCorrectionSpec CorrectionLimitSpec CommonCorrectionSpec

open private probability_map_comp residue_marginal from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private adjoin_correction from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralModulus

noncomputable section
open Classical

abbrev liveProduct := @CommonCorrectionSpec.liveProduct
abbrev multiplier := @CommonCorrectionSpec.multiplier
abbrev residueMultiplier := @CommonCorrectionSpec.residueMultiplier
abbrev multiplierTable := @CommonCorrectionSpec.multiplierTable
abbrev RetainedModulusWords := @CommonCorrectionSpec.RetainedModulusWords

theorem retainedModulusWords {s : ℕ} (f : Fin s → Positive → ℂ) (hf : FullModulusWords f) :
    RetainedModulusWords (retainedTuple f) := by
  intro i
  exact ⟨hf i.val, (mem_retainedCoordinates f i.val).mp i.property⟩

private theorem unitPart_one : CommonLiveSpec.unitPart 1 = 1 := by
  apply Subtype.ext
  simp [CommonLiveSpec.unitPart]

private theorem unitPart_mul {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    CommonLiveSpec.unitPart (x * y) =
      CommonLiveSpec.unitPart x * CommonLiveSpec.unitPart y := by
  apply Subtype.ext
  change ((CommonLiveSpec.unitPart (x * y) : Circle) : ℂ) =
    (CommonLiveSpec.unitPart x : ℂ) * (CommonLiveSpec.unitPart y : ℂ)
  simp [CommonLiveSpec.unitPart, hx, hy, mul_ne_zero hx hy, div_mul_div_comm]

private theorem unitPart_phase (c : Circle) : CommonLiveSpec.unitPart (c : ℂ) = c := by
  apply Subtype.ext
  simp [CommonLiveSpec.unitPart, Circle.coe_ne_zero]

private theorem unitPart_pos {r : ℝ} (hr : 0 < r) : CommonLiveSpec.unitPart (r : ℂ) = 1 := by
  apply Subtype.ext
  simp [CommonLiveSpec.unitPart, hr.ne', Complex.norm_real, abs_of_pos hr]

@[simp] theorem liveProduct_ne_zero_iff {ι : Type*} [Fintype ι]
    (v : ι → ℤ) (x : ι → ℂ) : liveProduct v x ≠ 0 ↔ ∀ i, x i ≠ 0 := by
  by_cases h : ∀ i, x i ≠ 0 <;> simp [liveProduct, CommonCorrectionSpec.liveProduct, h]

private theorem liveProduct_one {ι : Type*} [Fintype ι] (v : ι → ℤ) :
    liveProduct v (fun _ => 1) = 1 := by
  simp [liveProduct, CommonCorrectionSpec.liveProduct, unitPart_one]

theorem liveProduct_mul {ι : Type*} [Fintype ι] (v : ι → ℤ) (x y : ι → ℂ) :
    liveProduct v (fun i => x i * y i) = liveProduct v x * liveProduct v y := by
  by_cases hx : ∀ i, x i ≠ 0
  · by_cases hy : ∀ i, y i ≠ 0
    · have hxy : ∀ i, x i * y i ≠ 0 := fun i => mul_ne_zero (hx i) (hy i)
      simp [liveProduct, CommonCorrectionSpec.liveProduct, hx, hy, hxy,
        unitPart_mul (hx _) (hy _), mul_zpow, Finset.prod_mul_distrib]
    · have hxy : ¬ ∀ i, x i * y i ≠ 0 := fun h => hy fun i hi => h i (by simp [hi])
      simp only [liveProduct, CommonCorrectionSpec.liveProduct, ite_eq_left hx, ite_eq_right hy, ite_eq_right hxy, mul_zero]
  · have hxy : ¬ ∀ i, x i * y i ≠ 0 := fun h => hx fun i hi => h i (by simp [hi])
    simp only [liveProduct, CommonCorrectionSpec.liveProduct, ite_eq_right hx, ite_eq_right hxy, zero_mul]

private theorem liveProduct_prod {ι P : Type*} [Fintype ι]
    (v : ι → ℤ) (S : Finset P) (x : P → ι → ℂ) :
    liveProduct v (fun i => ∏ p ∈ S, x p i) = ∏ p ∈ S, liveProduct v (x p) := by
  induction S using Finset.induction_on with
  | empty => simpa using liveProduct_one v
  | insert p S hp ih => simp only [Finset.prod_insert hp, liveProduct_mul, ih]

private theorem maskedCharacter_eq {ι : Type*} [Fintype ι]
    (f : ι → Positive → ℂ) (v : ι → ℤ) (n : Positive) :
    maskedCharacter f v n = liveProduct v (fun i => f i n) := by
  rfl

private theorem retained_admissible (f : Positive → ℂ) (hm : IsMultiplicative f)
    (hf : (∃ μ, IsFullShiftLimit (ShiftSpec.extend (fun n => ‖f n‖)) μ) ∧
      ¬ ModulusWordTendsToZero f) :
    f 1 = 1 ∧ GeneralModulusSpec.admissibleModulus f := by
  obtain ⟨⟨μ, hμ⟩, hne⟩ := hf
  let g (n : Positive) : ℂ := (‖f n‖ : ℂ)
  let ofReal (x : Path ℝ) : Path ℂ := fun h => (x h : ℂ)
  let N (j : ℕ) : Positive := ⟨j + 1, Nat.succ_pos j⟩
  have hN : Tendsto (fun j => (N j : ℕ)) atTop atTop := by
    exact tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hNP : Tendsto N atTop atTop := by
    exact tendsto_atTop.mpr fun p => tendsto_atTop.mp hN (p : ℕ)
  have hcont : Continuous ofReal := continuous_pi fun h =>
    Complex.continuous_ofReal.comp (continuous_apply h)
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (hμ.comp hNP) hcont
  have hrow :
      ofReal ∘ ShiftLimits.ProcessSpec.shiftedRow (ShiftSpec.extend (fun n => ‖f n‖)) =
        ShiftLimits.ProcessSpec.shiftedRow (ShiftSpec.extend g) := by
    funext j h
    by_cases hp : 0 < (j : ℤ) + h <;>
      simp [ofReal, g, ShiftLimits.ProcessSpec.shiftedRow, ShiftSpec.extend, hp]
  have hge : IsOrdinaryShiftLimitAlong g N (μ.map ofReal) := by
    refine ⟨hN, ?_⟩
    simpa only [ShiftLimits.ProcessSpec.WeakConverges, ShiftLimits.ProcessSpec.empiricalLaw,
      Function.comp_apply, probability_map_comp _ (measurable_of_countable _) hcont.measurable,
      hrow] using hlim
  have hnz : μ.map ofReal ≠ BadPrimesSpec.zeroLaw := by
    intro he
    let re (x : Path ℂ) : Path ℝ := fun h => (x h).re
    have hre : Measurable re := (continuous_pi fun h =>
      Complex.continuous_re.comp (continuous_apply h)).measurable
    have hh := congrArg (fun m : ProcessLaw ℂ => m.map re) he
    rw [probability_map_comp _ hcont.measurable hre, show re ∘ ofReal = id by
      funext x h
      exact Complex.ofReal_re _] at hh
    have hx : μ = ⟨Measure.dirac (0 : Path ℝ), Measure.dirac.isProbabilityMeasure⟩ := by
      apply Subtype.ext
      change (μ : Measure (Path ℝ)) = Measure.dirac (0 : Path ℝ)
      have hh' := congrArg ProbabilityMeasure.toMeasure hh
      change Measure.map id (μ : Measure (Path ℝ)) = Measure.map re (Measure.dirac 0) at hh'
      have hre0 : re 0 = 0 := by
        funext h
        exact Complex.zero_re
      simpa only [Measure.map_id, Measure.map_dirac' hre, hre0] using hh'
    apply hne
    unfold ModulusWordTendsToZero JointTestSpec.ModulusWordTendsToZero
    rwa [hx] at hμ
  have hgm : IsMultiplicative g := by
    intro a b hab
    simp [g, hm a b hab]
  obtain ⟨hg, ha⟩ := GeneralRadius.admissibility g N (μ.map ofReal) hgm hge hnz
  have hnorm : ∀ n, ‖g n‖ = ‖f n‖ := fun n => by simp [g]
  have hbad : PowerCorrectionSpec.badPrimes g = PowerCorrectionSpec.badPrimes f := by
    ext p
    simp [PowerCorrectionSpec.badPrimes, g]
  refine ⟨?_, ?_⟩
  · rcases mul_eq_zero.mp (show f 1 * (f 1 - 1) = 0 by
      rw [mul_sub, mul_one, ← hm 1 1 (by simp), one_mul, sub_self]) with hz | ho
    · simp [g, hz] at hg
    · exact sub_eq_zero.mp ho
  · let weights (w : Positive → ℂ) (p : Nat.Primes) :=
      Real.log ‖w ⟨p.val, p.property.pos⟩‖
    have hw : weights g = weights f := funext fun p => congrArg Real.log (hnorm ⟨p.val, p.property.pos⟩)
    change RadialSpec.AdmissibleRadial (PowerCorrectionSpec.badPrimes g)
      (fun p => weights g p.val) at ha
    change RadialSpec.AdmissibleRadial (PowerCorrectionSpec.badPrimes f) (fun p => weights f p.val)
    rw [hbad, hw] at ha
    exact ha

private theorem phase_pow (g : Phase) (p : ℕ) (hp : 0 < p) (k : ℕ) :
    g (p ^ k) = g p ^ k := by
  induction k with
  | zero => simp
  | succ k hk => rw [pow_succ, g.map_mul (pow_pos hp k) hp, hk, pow_succ]

private theorem multiplicative_extension (F : Positive → ℂ)
    (hF : IsMultiplicative F) (hone : F 1 = 1) :
    F = extendPrimePowers (fun p k => F ((⟨p.val, p.property.pos⟩ : Positive) ^ k)) := by
  let G (n : ℕ) := if hn : 0 < n then F ⟨n, hn⟩ else 0
  have hG (n : Positive) : G n.val = F n := dite_eq_left n.pos
  have hmul (m n : ℕ) (hmn : m.Coprime n) : G (m * n) = G m * G n := by
    obtain rfl | hm := m.eq_zero_or_pos
    · simp [G]
    obtain rfl | hn := n.eq_zero_or_pos
    · simp [G]
    exact (hG (⟨m, hm⟩ * ⟨n, hn⟩)).trans
      ((hF ⟨m, hm⟩ ⟨n, hn⟩ hmn).trans (congrArg₂ (· * ·) (hG ⟨m, hm⟩) (hG ⟨n, hn⟩)).symm)
  funext n
  rw [← hG n, Nat.multiplicative_factorization G hmul ((hG 1).trans hone) n.ne_zero]
  apply Finsupp.prod_congr
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  rw [dite_eq_left hp']
  exact hG ((⟨p, hp'.pos⟩ : Positive) ^ n.val.factorization p)

private theorem multiplier_eq_extend {ι : Type*} [Fintype ι]
    (f : ι → Positive → ℂ) (v : ι → ℤ) :
    multiplier f v = extendPrimePowers (multiplierTable f v) := by
  funext n
  simp only [multiplier, CommonCorrectionSpec.multiplier, PowerCorrectionSpec.extendPrimePowers,
    Finsupp.prod, liveProduct_prod]
  apply Finset.prod_congr rfl
  intro p _
  by_cases hp : p.Prime
  · simp [hp, multiplierTable, CommonCorrectionSpec.multiplierTable]
  · simp [hp, liveProduct_one]

theorem factorization : factorizationStatement := by
  intro ι _ f hm hf v
  have h1 (i : ι) := (retained_admissible (f i) (hm i) (hf i)).1
  have hq : IsMultiplicative (maskedCharacter f v) := by
    intro m n hmn
    simp only [maskedCharacter_eq, fun i => hm i m n hmn, liveProduct_mul]
  let g := phaseCharacter (fun i => canonicalPhase (f i)) v
  let C := multiplier f v
  let rhs (n : Positive) := C n * (g n.val : ℂ)
  have hC : IsMultiplicative C := by
    rw [show C = extendPrimePowers (multiplierTable f v) from multiplier_eq_extend f v]
    exact extendPrimePowersMultiplicative _
  have hrhs : IsMultiplicative rhs := by
    intro a b hab
    simp only [rhs, hC a b hab, PNat.mul_coe, g.map_mul a.pos b.pos, Circle.coe_mul]
    ac_rfl
  have hq1 : maskedCharacter f v 1 = 1 := by simp [maskedCharacter_eq, h1, liveProduct_one]
  have hr1 : rhs 1 = 1 := by
    change C 1 * (g (1 : ℕ) : ℂ) = 1
    rw [g.one_apply, Circle.coe_one, mul_one]
    exact (congrFun (multiplier_eq_extend f v) 1).trans (extendPrimePowersOne _)
  refine ⟨hq, ?_⟩
  change ∀ n, maskedCharacter f v n = rhs n
  suffices he : maskedCharacter f v = rhs from congrFun he
  rw [multiplicative_extension _ hq hq1, multiplicative_extension _ hrhs hr1]
  congr 1
  funext p k
  let m : ShiftSpec.Positive := (⟨p.val, p.property.pos⟩ : ShiftSpec.Positive) ^ k
  let J i := canonicalCorrection (f i) p k
  let R i := Real.exp ((k : ℝ) * canonicalLogWeight (f i) p)
  let P i := canonicalPhase (f i) p.val ^ k
  have hj (i : ι) : extendPrimePowers (canonicalCorrection (f i)) m = J i :=
    extendPrimePowersAt _ p k ((canonicalCorrectionConditions _ (h1 i)).1 p)
  have hprod (i : ι) : f i m = J i * ((R i : ℂ) * (P i : ℂ)) := by
    have h := congrFun (primePowerReconstruction (f i) (h1 i) (hm i)) m
    refine h.trans ((extendPrimePowersAt _ p k ?_).trans ?_)
    · simp [PowerCorrectionSpec.radialPhasePower,
        (canonicalCorrectionConditions _ (h1 i)).1 p]
    · simp only [J, R, P, PowerCorrectionSpec.radialPhasePower, Circle.coe_pow]
  change maskedCharacter f v m = rhs m
  rw [maskedCharacter_eq]
  simp only [hprod, liveProduct_mul]
  have hR : liveProduct v (fun i => (R i : ℂ)) = 1 := by
    have hpos (i : ι) : 0 < R i := Real.exp_pos _
    have hne (i : ι) : (R i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos i).ne'
    simp only [liveProduct, CommonCorrectionSpec.liveProduct, ite_eq_left hne,
      fun i => unitPart_pos (hpos i), one_zpow, Finset.prod_const_one, Circle.coe_one]
  have hP : liveProduct v (fun i => (P i : ℂ)) = (g m.val : ℂ) := by
    unfold liveProduct CommonCorrectionSpec.liveProduct
    rw [ite_eq_left (fun i => Circle.coe_ne_zero (P i))]
    simp only [unitPart_phase]
    apply congrArg (fun a : Circle => (a : ℂ))
    change (∏ i, P i ^ v i) = phaseCharacter (fun i => canonicalPhase (f i)) v (p.val ^ k)
    rw [phaseCharacter_apply]
    exact Finset.prod_congr rfl fun i _ => congrArg (fun a : Circle => a ^ v i)
      (phase_pow (canonicalPhase (f i)) _ p.property.pos k).symm
  rw [hR, one_mul, hP]
  simp only [rhs, C, multiplier, CommonCorrectionSpec.multiplier, hj]

private def unionBad {ι : Type*} (f : ι → Positive → ℂ) : Set Nat.Primes :=
  {p | ∃ i, p ∈ badPrimes (f i)}

open private summable_union from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CommonLive

private theorem table_conditions {ι : Type*} [Fintype ι] (f : ι → Positive → ℂ)
    (v : ι → ℤ) (hm : ∀ i, IsMultiplicative (f i)) (hf : RetainedModulusWords f) :
    IsPowerCorrection (unionBad f) (multiplierTable f v) ∧
      Summable (fun p : unionBad f => 1 / (p.val.val : ℝ)) := by
  have ha (i : ι) := retained_admissible (f i) (hm i) (hf i)
  have hJ (i : ι) := canonicalCorrectionConditions (f i) (ha i).1
  constructor
  · constructor
    · intro p
      simp [multiplierTable, CommonCorrectionSpec.multiplierTable, fun i => (hJ i).1 p, liveProduct_one]
    · intro p
      change liveProduct v (fun i => canonicalCorrection (f i) p 1) = _
      by_cases hp : p ∈ unionBad f
      · rw [ite_eq_left hp]
        by_contra hc
        obtain ⟨i, hi⟩ := hp
        exact (liveProduct_ne_zero_iff _ _).mp hc i ((hJ i).2 p |>.trans (ite_eq_left hi))
      · rw [ite_eq_right hp]
        have h (i : ι) : canonicalCorrection (f i) p 1 = 1 :=
          ((hJ i).2 p).trans (ite_eq_right fun hi => hp ⟨i, hi⟩)
        simp [h, liveProduct_one]
  · let e := Fintype.equivFin ι
    have hs := summable_union (fun i => badPrimes (f (e.symm i))) (fun i => (ha (e.symm i)).2.1)
    have he : {p : Nat.Primes | ∃ i, p ∈ badPrimes (f (e.symm i))} = unionBad f := by
      ext p
      exact ⟨fun ⟨i, hi⟩ => ⟨e.symm i, hi⟩, fun ⟨i, hi⟩ => ⟨e i, by simpa using hi⟩⟩
    rwa [he] at hs

private theorem residueMultiplier_eq_ae {ι : Type*} [Fintype ι]
    (f : ι → Positive → ℂ) (hm : ∀ i, IsMultiplicative (f i))
    (hf : RetainedModulusWords f) (v : ι → ℤ) :
    ∀ᵐ z ∂residueHaar, ∀ h : ℤ, residueMultiplier f v (translate h z) =
      residueCorrection (multiplierTable f v) (translate h z) := by
  have ha (i : ι) := retained_admissible (f i) (hm i) (hf i)
  have he := ae_all_iff.mpr fun i => CorrectionLimit.finiteProduct
    (badPrimes (f i)) (canonicalCorrection (f i))
    (canonicalCorrectionConditions _ (ha i).1) (ha i).2.1
  filter_upwards [he] with z hz h
  let x (p : Nat.Primes) (i : ι) := canonicalCorrection (f i) p (valuation p (translate h z))
  choose S hS _ using fun i => hz i h
  let U := Finset.univ.biUnion S
  have hU {i : ι} {p : Nat.Primes} (hp : p ∉ U) : x p i = 1 :=
    hS i p (fun hp' => hp (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp'⟩))
  have hlarge (i : ι) :
      residueCorrection (canonicalCorrection (f i)) (translate h z) = ∏ p ∈ U, x p i := by
    unfold residueCorrection
    exact tprod_eq_prod (fun p hp => hU hp)
  calc
    residueMultiplier f v (translate h z) = liveProduct v (fun i => ∏ p ∈ U, x p i) :=
      congrArg (liveProduct v) (funext hlarge)
    _ = ∏ p ∈ U, liveProduct v (x p) := liveProduct_prod _ _ _
    _ = residueCorrection (multiplierTable f v) (translate h z) := by
      symm
      unfold residueCorrection
      apply tprod_eq_prod
      intro p hp
      change liveProduct v (x p) = 1
      simpa only [show x p = (fun _ => 1) from funext fun _ => hU hp] using liveProduct_one v

theorem approximation : approximationStatement := by
  intro ι _ f hm hf v H ε hε
  let J := multiplierTable f v
  obtain ⟨hJ, hB⟩ := table_conditions f v hm hf
  obtain ⟨D₀, hD₀⟩ := CorrectionLimit.jointApproximation (unionBad f) J hJ hB H hε
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨K₀, hK₀⟩ := hD₀ D hD
  refine ⟨K₀, fun K hK => ?_⟩
  obtain ⟨hn, hz⟩ := hK₀ K hK
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨F, hF⟩ := CorrectionLimit.cappedCorrectionReading J D K
    let (p : primesThrough D) : NeZero (p.val.val ^ K) :=
      ⟨pow_ne_zero _ p.val.property.ne_zero⟩
    refine ⟨fun r h => observation (F (fun p => r p + h)), fun z h => ?_⟩
    have he (p : primesThrough D) :
        residue (p.val.val ^ K) z + h = residue (p.val.val ^ K) (translate h z) := by
      change residue (p.val.val ^ K) z + h =
        residue (p.val.val ^ K) (z + (h : ProfiniteInt))
      rw [map_add, map_intCast]
    simp only [he, hF, J]
  · simpa only [multiplier_eq_extend, shiftedCorrection] using hn
  · convert hz using 1
    rw [measureReal_def, measureReal_def]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [residueMultiplier_eq_ae f hm hf v] with z he
    simp only [he, J]

theorem density : densityStatement := by
  intro ι _ f hm hf v
  obtain ⟨hJ, hB⟩ := table_conditions f v hm hf
  obtain ⟨hpos, hd⟩ := CorrectionLimit.liveDensity _ _ hJ hB
  refine ⟨_, hpos, fun h => ⟨?_, ?_⟩⟩
  · rw [← (hd h).1, measureReal_def, measureReal_def]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [residueMultiplier_eq_ae f hm hf v] with z he
    apply propext
    change (∀ i, residueCorrection (canonicalCorrection (f i)) (translate h z) ≠ 0) ↔
      residueCorrection (multiplierTable f v) (translate h z) ≠ 0
    rw [← he h, residueMultiplier, CommonCorrectionSpec.residueMultiplier, liveProduct_ne_zero_iff]
  · have he (n : ℕ) :
        extend (maskedCharacter f v) ((n : ℤ) + h) ≠ 0 ↔
          shiftedCorrection (multiplierTable f v) h n ≠ 0 := by
      unfold shiftedCorrection
      by_cases hp : 0 < (n : ℤ) + h
      · simp only [ShiftSpec.extend, dite_eq_left hp]
        let m : ShiftSpec.Positive := ⟨((n : ℤ) + h).toNat, by omega⟩
        change JointTestSpec.maskedCharacter f v m ≠ 0 ↔
          extendPrimePowers (multiplierTable f v) m ≠ 0
        rw [(factorization f hm hf v).2 m]
        exact (mul_ne_zero_iff.trans (and_iff_left
          (Circle.coe_ne_zero (JointTestSpec.phaseCharacter
            (fun i => PowerCorrectionSpec.canonicalPhase (f i)) v m.val)))).trans
          (Iff.of_eq (congrArg (fun c : ℂ => c ≠ 0) (congrFun (multiplier_eq_extend f v) m)))
      · simp [ShiftSpec.extend, hp]
    simpa only [he] using (hd h).2

theorem adjoin : adjoinStatement := by
  intro ι _ f hm hf v A _ _ _ _ N x μ hN hx
  obtain ⟨hJ, hB⟩ := table_conditions f v hm hf
  let J := multiplierTable f v
  have hc := adjoin_correction N x μ (unionBad f) J hJ hB hN hx
  have hμ := residue_marginal N x μ hN hx
  have ha := residueMultiplier_eq_ae f hm hf v
  change ∀ᵐ z ∂ResidueSpec.residueHaar, ∀ h : ℤ, _ at ha
  rw [← hμ] at ha
  have hμae := ae_of_ae_map (μ := (μ : Measure (A × ProfiniteInt)))
    measurable_snd.aemeasurable ha
  have hmap : (μ.map fun y => (y, fun h : ℤ =>
        let c := residueMultiplier f v (translate h y.2)
        (c, if c = 0 then (0 : ℝ) else 1))) =
      μ.map (fun y => (y, fun h : ℤ =>
        let c := residueCorrection J (translate h y.2)
        (c, if c = 0 then (0 : ℝ) else 1))) := by
    apply Subtype.ext
    apply Measure.map_congr
    filter_upwards [hμae] with y hy
    simp only [hy, J]
  rw [hmap]
  change Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ =>
    ((x j n, (n : ProfiniteInt)), fun h : ℤ =>
      let c := ShiftSpec.extend (multiplier f v) ((n : ℤ) + h)
      (c, if c = 0 then (0 : ℝ) else 1)))) atTop _
  rw [multiplier_eq_extend]
  exact hc

theorem maskedLimit : maskedLimitStatement := by
  intro ι _ f hm hf v A _ _ _ _ N x μ F hN hx
  let : PolishSpace Circle :=
    (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace
  let x' j n := (x j n, ShiftLimits.ProcessSpec.shiftedRow F.circleExtend n)
  have h := adjoin f hm hf v N x' μ hN hx
  let read (y : ((A × Path Circle) × ProfiniteInt) × Path (ℂ × ℝ)) :
      (A × ProfiniteInt) × Path ℂ :=
    ((y.1.1.1, y.1.2), fun h => (y.2 h).1 * (y.1.1.2 h : ℂ))
  have hc : Continuous read := by
    refine ((continuous_fst.fst.fst).prodMk continuous_fst.snd).prodMk (continuous_pi fun i => ?_)
    exact (((continuous_apply i).comp continuous_snd).fst).mul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst.fst.snd))
  have he (m : ℤ) :
      ShiftSpec.extend (maskedCharacter f v) m = ShiftSpec.extend (multiplier f v) m * (F.circleExtend m : ℂ) := by
    by_cases hp : 0 < m
    · simp only [ShiftSpec.extend, dite_eq_left hp, ShiftLimits.Phase.circleExtend]
      exact (factorization f hm hf v).2 ⟨m.toNat, by omega⟩
    · simp [ShiftSpec.extend, hp, ShiftLimits.Phase.circleExtend, Int.toNat_eq_zero.mpr (le_of_not_gt hp)]
  have hmres : Measurable (residueMultiplier f v) := by
    have hunit : Measurable (fun c : ℂ => (CommonLiveSpec.unitPart c : ℂ)) := by
      have hh : (fun c : ℂ => (CommonLiveSpec.unitPart c : ℂ)) =
          (fun c : ℂ => if c = 0 then 1 else c / (‖c‖ : ℂ)) := by
        funext c
        by_cases hz : c = 0 <;> simp [CommonLiveSpec.unitPart, hz]
      rw [hh]
      exact Measurable.ite (measurableSet_singleton _) measurable_const
        (measurable_id.div (Complex.continuous_ofReal.measurable.comp measurable_norm))
    have hprod : Measurable (fun z : ProfiniteInt => ∏ i,
        (CommonLiveSpec.unitPart (residueCorrection (canonicalCorrection (f i)) z) : ℂ) ^ v i) :=
      Finset.measurable_prod _ fun i _ =>
        (hunit.comp (measurableResidueCorrection _)).pow measurable_const
    have hmset : MeasurableSet {z : ProfiniteInt | ∀ i,
        residueCorrection (canonicalCorrection (f i)) z ≠ 0} := by
      rw [show {z : ProfiniteInt | ∀ i, residueCorrection (canonicalCorrection (f i)) z ≠ 0} =
          ⋂ i : ι, {z | residueCorrection (canonicalCorrection (f i)) z ≠ 0} by
        ext z
        simp]
      exact MeasurableSet.iInter fun i =>
        ((measurableResidueCorrection _) (measurableSet_singleton _)).compl
    have hh (z : ProfiniteInt) :
        residueMultiplier f v z =
          if ∀ i, residueCorrection (canonicalCorrection (f i)) z ≠ 0 then
            ∏ i, (CommonLiveSpec.unitPart (residueCorrection (canonicalCorrection (f i)) z) : ℂ) ^ v i
          else 0 := by
      unfold residueMultiplier CommonCorrectionSpec.residueMultiplier CommonCorrectionSpec.liveProduct
      split
      · exact (map_prod Circle.coeHom _ _).trans (Finset.prod_congr rfl (fun _ _ => Circle.coe_zpow _ _))
      · rfl
    have heq := funext hh
    change Measurable (fun z => residueMultiplier f v z)
    rw [heq]
    exact Measurable.ite hmset hprod measurable_const
  have hmodel : Measurable (fun y : (A × Path Circle) × ProfiniteInt =>
      (y, fun h : ℤ =>
        let c := residueMultiplier f v (translate h y.2)
        (c, if c = 0 then (0 : ℝ) else 1))) := by
    refine measurable_id.prodMk (Measurable.of_eval fun i => ?_)
    have hi : Measurable (fun y : (A × Path Circle) × ProfiniteInt =>
        residueMultiplier f v (translate i y.2)) :=
      hmres.comp ((continuous_id.add continuous_const).measurable.comp measurable_snd)
    exact hi.prodMk (Measurable.ite (hi (measurableSet_singleton _))
      measurable_const measurable_const)
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hc
  rw [probability_map_comp _ hmodel hc.measurable] at ht
  change Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ =>
    ((x j n, (n : ProfiniteInt)), fun h : ℤ => ShiftSpec.extend (maskedCharacter f v) ((n : ℤ) + h))))
    atTop (𝓝 (μ.map fun y =>
      ((y.1.1, y.2), fun h : ℤ => residueMultiplier f v (translate h y.2) * (y.1.2 h : ℂ))))
  simpa only [probability_map_comp _ (measurable_of_countable _) hc.measurable,
    Function.comp_def, read, x', ShiftLimits.ProcessSpec.shiftedRow, ← he] using ht

end
end ComplexShiftLimits.CommonCorrection
