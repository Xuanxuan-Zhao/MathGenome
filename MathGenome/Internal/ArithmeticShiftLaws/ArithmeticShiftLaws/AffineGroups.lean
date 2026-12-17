import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.AffineGroups
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoverDilates
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ApproxB
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PhaseTransfer
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Residues
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BlockCondition
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.GroupDescent
import Mathlib.MeasureTheory.Measure.Portmanteau

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace ArithmeticShiftLaws.AffineGroups

set_option linter.style.haveILetI false
set_option synthInstance.maxSize 1024

open CoreSpec ShiftLawSpec PhaseClassSpec AffineGroupsSpec

theorem translateAffine : translateAffineStatement := by
  intro a b
  let A : ℤ := (a : ℕ)
  have hA : 0 < A := by
    change (0 : ℤ) < (a : ℕ)
    exact_mod_cast a.pos
  have hn := Int.emod_nonneg b hA.ne'
  have hl := Int.emod_lt_of_pos b hA
  let c : Fin (a : ℕ) := ⟨(b % A).toNat, by omega⟩
  have hc : ((c : ℕ) : ℤ) = b % A := Int.toNat_of_nonneg hn
  have he := Int.emod_add_mul_ediv b A
  have harg (z : ℤ) : ShiftLawSpec.affineArgument ⟨a, c⟩ (z + b / A) = (a : ℕ) * z + b := by
    change A * (z + b / A) + (c : ℕ) = A * z + b
    rw [hc, mul_add]
    omega
  refine ⟨b / A, ⟨a, c⟩, rfl, harg, ?_, ?_⟩
  · intro j
    have hcast := congrArg (fun x : ℤ => (x : ℚ)) he
    push_cast at hcast ⊢
    have hc' := congrArg (fun x : ℤ => (x : ℚ)) hc
    push_cast at hc'
    have hne : ((a : ℕ) : ℚ) ≠ 0 := by exact_mod_cast a.ne_zero
    change ((j + b / A : ℤ) : ℚ) + (c : ℕ) / (a : ℕ) = (j : ℚ) + (b : ℚ) / (a : ℕ)
    rw [Int.cast_add, hc']
    field_simp
    change ((b % A : ℤ) : ℚ) + (a : ℕ) * ((b / A : ℤ) : ℚ) = (b : ℚ) at hcast
    nlinarith only [hcast]
  · intro E hE fallback F d z
    change signedExtension fallback (divisibilityLift d F) _ = _
    rw [harg]

theorem rationalPosition_eq_iff : rationalPositionEqStatement := by
  intro j k a b
  have bounds (c : AffineForm) : 0 ≤ fraction c ∧ fraction c < 1 := by
    have hpos : (0 : ℚ) < (c.1 : ℕ) := by exact_mod_cast c.1.pos
    have hlt : ((c.2 : ℕ) : ℚ) < (c.1 : ℕ) := by exact_mod_cast c.2.isLt
    unfold fraction ShiftLawSpec.rationalPosition
    simp only [Int.cast_zero, zero_add]
    exact ⟨div_nonneg (by positivity) hpos.le, (div_lt_one hpos).mpr hlt⟩
  have hpos (i : ℤ) (c : AffineForm) : ShiftLawSpec.rationalPosition i c = (i : ℚ) + fraction c := by
    simp [fraction, ShiftLawSpec.rationalPosition]
  rw [hpos, hpos]
  constructor
  · intro h
    have hjk : j = k := by
      rcases lt_trichotomy j k with hjk | hjk | hjk
      · have he : ((j + 1 : ℤ) : ℚ) ≤ k := by exact_mod_cast (Int.add_one_le_iff.mpr hjk)
        push_cast at he
        linarith [(bounds a).2, (bounds b).1]
      · exact hjk
      · have he : ((k + 1 : ℤ) : ℚ) ≤ j := by exact_mod_cast (Int.add_one_le_iff.mpr hjk)
        push_cast at he
        linarith [(bounds b).2, (bounds a).1]
    subst k
    exact ⟨rfl, add_left_cancel h⟩
  · rintro ⟨rfl, he⟩
    rw [he]

theorem affinePositionsExamples : affinePositionsExamplesStatement := by
  intro j
  refine ⟨?_, ?_, by intros; rfl⟩
  · norm_num [ShiftLawSpec.rationalPosition]
  · intro h
    have he := ((rationalPosition_eq_iff j (j + 1) _ _).mp h).1
    omega

private theorem scaledLift {E : Type*} [Zero E] (c d : ℕ+) (F : ℕ → E) (n : ℕ) :
    divisibilityLift (c * d) F ((c : ℕ) * n) = divisibilityLift d F n := by
  have he : (c : ℕ) * (d : ℕ) ∣ (c : ℕ) * n ↔ (d : ℕ) ∣ n :=
    ⟨Nat.dvd_of_mul_dvd_mul_left c.pos, mul_dvd_mul_left _⟩
  change (if (c : ℕ) * (d : ℕ) ∣ (c : ℕ) * n then
    F ((c : ℕ) * n / ((c : ℕ) * (d : ℕ))) else 0) = divisibilityLift d F n
  simp only [he, Nat.mul_div_mul_left _ _ c.pos, ShiftLawSpec.divisibilityLift]

private theorem scaledSignedLift {E : Type*} [Zero E] (c d : ℕ+) (δ : E)
    (F : ℕ → E) (z : ℤ) :
    signedExtension δ (divisibilityLift (c * d) F) ((c : ℕ) * z) =
      signedExtension δ (divisibilityLift d F) z := by
  have hp : (0 : ℤ) < (c : ℕ) := by exact_mod_cast c.pos
  by_cases hz : 0 < z
  · have hcz : 0 < (c : ℕ) * z := mul_pos hp hz
    simp only [CoreSpec.signedExtension, ite_eq_left hz, ite_eq_left hcz]
    rw [Int.toNat_mul hp.le hz.le]
    simpa using scaledLift c d F z.toNat
  · have hcz : ¬ (0 < (c : ℕ) * z) := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hp.le
      (le_of_not_gt hz))
    simp [CoreSpec.signedExtension, hz, hcz]

private def scaledOffset (a : AffineForm) (c : ℕ+) : Fin ((c * a.1 : ℕ+) : ℕ) :=
  ⟨(c : ℕ) * (a.2 : ℕ), Nat.mul_lt_mul_of_pos_left a.2.isLt c.pos⟩

private theorem scaledOffset_fraction (a : AffineForm) (c : ℕ+) :
    ((scaledOffset a c : ℕ) : ℚ) / ((c * a.1 : ℕ+) : ℕ) = fraction a := by
  have hc : ((c : ℕ) : ℚ) ≠ 0 := by exact_mod_cast c.ne_zero
  have ha : ((a.1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast a.1.ne_zero
  simp only [scaledOffset, fraction, ShiftLawSpec.rationalPosition, Int.cast_zero, zero_add,
    PNat.mul_coe, Nat.cast_mul]
  field_simp

private theorem blockedAffineReading {E : Type*} [Zero E] (a : AffineForm) (c d : ℕ+)
    (δ : E) (F : ℕ → E) (z : ℤ) :
    signedExtension δ (divisibilityLift (c * d) F)
      (((c * a.1 : ℕ+) : ℕ) * z + (scaledOffset a c : ℕ)) =
    affineReading δ F a d z := by
  have he : (((c * a.1 : ℕ+) : ℕ) : ℤ) * z + (scaledOffset a c : ℕ) =
      ((c : ℕ) : ℤ) * affineArgument a z := by
    simp only [PNat.mul_coe, scaledOffset, ShiftLawSpec.affineArgument, Nat.cast_mul]
    ring
  rw [he]
  exact scaledSignedLift c d δ F _

private theorem enlargedPhaseClass.{u} (hPhase : ApproxBSpec.phaseApproximationStatement.{u})
    {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A) (hV : IsMultiplicative V)
    (r : ℕ) (N : ℕ → ℕ+) (hN : IsCutoffSequence (fun t => (N t : ℕ)))
    (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (ht : IsTight _ hN (fun t => observe V (L t))) (q : ℕ+)
    (hq : IsCutoffSequence (fun t => ((q * N t : ℕ+) : ℕ))) :
    InPhaseApproximationClass _ hq (fun t => observe V (L t)) := by
  have hqr : (1 : ℝ) ≤ (q : ℕ) := by exact_mod_cast q.pos
  have he (t : ℕ) : ⌊(q : ℕ) * ((N t : ℕ) : ℝ)⌋₊ = ((q * N t : ℕ+) : ℕ) := by
    rw [← Nat.cast_mul, Nat.floor_natCast, PNat.mul_coe]
  have ht' := ArithmeticShiftLaws.tight_enlargedPrefix V hV _ hN L ht (q : ℕ) hqr
  have htq : IsTight _ hq (fun t => observe V (L t)) := by
    unfold IsTight at ht' ⊢
    simpa only [he] using ht'
  exact ⟨htq, hPhase V hV r _ hq L htq⟩

/-- A clopen conditioning event of the same positive mass in every law can
be imposed before passing to the weak limit. -/
private theorem weakLimitConditioned {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] {s : Set Ω} (hs : IsClopen s)
    {p : ℕ → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω}
    (h : Tendsto p atTop (𝓝 μ)) (hμ : (μ : Measure Ω) s ≠ 0)
    (hp : ∀ n, (p n : Measure Ω) s = (μ : Measure Ω) s) :
    Tendsto (fun n => BlockConditionSpecs.conditioned (p n) s (by rw [hp]; exact hμ))
      atTop (𝓝 (BlockConditionSpecs.conditioned μ s hμ)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at h ⊢
  intro f
  let g : BoundedContinuousFunction Ω ℝ := BoundedContinuousFunction.indicator s hs * f
  have hg (x : Ω) : g x = s.indicator f x := by
    by_cases hx : x ∈ s <;> simp [g, BoundedContinuousFunction.indicator, hx]
  have hi (ν : ProbabilityMeasure Ω) (hn : (ν : Measure Ω) s ≠ 0) :
      ∫ x, f x ∂(BlockConditionSpecs.conditioned ν s hn : Measure Ω) =
        (((ν : Measure Ω) s)⁻¹).toReal * ∫ x, g x ∂(ν : Measure Ω) := by
    change ∫ x, f x ∂(ProbabilityTheory.cond (ν : Measure Ω) s) = _
    rw [ProbabilityTheory.cond, integral_smul_measure, ← integral_indicator hs.isOpen.measurableSet]
    simp only [hg, smul_eq_mul]
  have hh := (h g).const_mul (((μ : Measure Ω) s)⁻¹).toReal
  simpa only [hi, hp] using hh

private theorem existsCommonCutoff {ι : Type*} [Fintype ι] (a : ι → AffineForm) :
    ∃ (q : ℕ+) (c : ι → ℕ+), ∀ i, c i * (a i).1 = q := by
  classical
  let v (i : ι) : ℕ := ((a i).1 : ℕ)
  let Q := ∏ i, v i
  have hQ : 0 < Q := Finset.prod_pos fun i _ => (a i).1.pos
  have hh (i : ι) : ∃ k : ℕ+, k * (a i).1 = ⟨Q, hQ⟩ := by
    obtain ⟨l, hl⟩ := Finset.dvd_prod_of_mem v (Finset.mem_univ i)
    change Q = v i * l at hl
    have hlp : 0 < l := Nat.pos_of_ne_zero fun hz => by simp [hz, Nat.ne_of_gt hQ] at hl
    refine ⟨⟨l, hlp⟩, Subtype.ext ?_⟩
    change l * v i = Q
    rw [mul_comm, ← hl]
  exact ⟨⟨Q, hQ⟩, fun i => (hh i).choose, fun i => (hh i).choose_spec⟩

private def liftOffset (q : ℕ+) (a : AffineForm) (c : ℕ+) (hc : c * a.1 = q) :
    Fin (q : ℕ) :=
  ⟨(scaledOffset a c : ℕ), hc ▸ (scaledOffset a c).isLt⟩

private theorem liftOffset_eq_iff (q : ℕ+) (a b : AffineForm) (c e : ℕ+)
    (hc : c * a.1 = q) (he : e * b.1 = q) :
    liftOffset q a c hc = liftOffset q b e he ↔ fraction a = fraction b := by
  have hv (ab : AffineForm) (k : ℕ+) (hk : k * ab.1 = q) :
      ((liftOffset q ab k hk : ℕ) : ℚ) / (q : ℕ) = fraction ab := by
    have hval : (liftOffset q ab k hk : ℕ) = (scaledOffset ab k : ℕ) := rfl
    rw [hval, ← hk]
    exact scaledOffset_fraction ab k
  rw [← hv a c hc, ← hv b e he]
  constructor
  · rintro h
    rw [h]
  · intro h
    have hq : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast q.ne_zero
    have hcast := (div_left_inj' hq).mp h
    exact Fin.ext (by exact_mod_cast hcast)

private theorem multiplesInPrefix (q N : ℕ+) :
    Icc 1 ((q * N : ℕ+) : ℕ) ∩ {n | (q : ℕ) ∣ n} =
      (fun n : ℕ => (q : ℕ) * n) '' Icc 1 (N : ℕ) := by
  ext n
  constructor
  · rintro ⟨⟨h₁, h₂⟩, ⟨k, rfl⟩⟩
    refine ⟨k, ⟨?_, Nat.le_of_mul_le_mul_left h₂ q.pos⟩, rfl⟩
    by_contra! hk
    have hk0 : k = 0 := by omega
    simp [hk0] at h₁
  · rintro ⟨k, ⟨hk₁, hk₂⟩, rfl⟩
    exact ⟨⟨Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero q.ne_zero (by omega)), Nat.mul_le_mul_left _ hk₂⟩, dvd_mul_right _ _⟩

private theorem prefixCount (N : ℕ+) : (Measure.count : Measure ℕ) (Icc 1 (N : ℕ)) = N := by
  rw [show Icc 1 (N : ℕ) = ((Finset.Icc 1 (N : ℕ)) : Set ℕ) by simp,
    Measure.count_apply_finset]
  simp

private theorem multiplesMass (q N : ℕ+) :
    (ShiftLimits.ProcessSpec.uniformPrefix (q * N) : Measure ℕ) {n | (q : ℕ) ∣ n} =
      ((q : ℕ) : ℝ≥0∞)⁻¹ := by
  change uniformOn (Icc 1 ((q * N : ℕ+) : ℕ)) {n | (q : ℕ) ∣ n} = _
  rw [uniformOn, cond_apply (measurableSet_Icc), multiplesInPrefix,
    Measure.count_injective_image (f := fun n : ℕ => (q : ℕ) * n)
      (fun _ _ => Nat.mul_left_cancel q.pos), prefixCount, prefixCount]
  push_cast
  rw [ENNReal.mul_inv (by simp) (by simp), mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast N.ne_zero) (ENNReal.natCast_ne_top _), mul_one]

private theorem conditionedPrefix (q N : ℕ+) :
    ProbabilityTheory.cond (ShiftLimits.ProcessSpec.uniformPrefix (q * N) : Measure ℕ)
        {n | (q : ℕ) ∣ n} =
      Measure.map (fun n : ℕ => (q : ℕ) * n) (ShiftLimits.ProcessSpec.uniformPrefix N : Measure ℕ) := by
  rw [ProbabilityTheory.cond, multiplesMass, inv_inv]
  change ((q : ℕ) : ℝ≥0∞) •
      (uniformOn (Icc 1 ((q * N : ℕ+) : ℕ))).restrict {n | (q : ℕ) ∣ n} = _
  have hi : Function.Injective (fun n : ℕ => (q : ℕ) * n) := fun _ _ => Nat.mul_left_cancel q.pos
  ext t ht
  rw [Measure.smul_apply, Measure.restrict_apply ht,
    Measure.map_apply (Measurable.of_discrete) ht]
  change ((q : ℕ) : ℝ≥0∞) * uniformOn (Icc 1 ((q * N : ℕ+) : ℕ))
      (t ∩ {n | (q : ℕ) ∣ n}) =
    uniformOn (Icc 1 (N : ℕ)) ((fun n : ℕ => (q : ℕ) * n) ⁻¹' t)
  rw [uniformOn, uniformOn, cond_apply measurableSet_Icc, cond_apply measurableSet_Icc,
    prefixCount, prefixCount]
  have he : Icc 1 ((q * N : ℕ+) : ℕ) ∩ (t ∩ {n | (q : ℕ) ∣ n}) =
      (fun n : ℕ => (q : ℕ) * n) '' (Icc 1 (N : ℕ) ∩ (fun n : ℕ => (q : ℕ) * n) ⁻¹' t) := by
    rw [image_inter_preimage, ← multiplesInPrefix]
    ext n
    simp only [mem_inter_iff]
    tauto
  rw [he, Measure.count_injective_image hi]
  push_cast
  rw [ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast q.ne_zero) (ENNReal.natCast_ne_top _), one_mul]

open ResidueSpecs
open ShiftLimits.ProcessSpec (empiricalLaw shiftedRow pairPaths secondProcessMarginal)

private def residueZero {E : Type*} (q : ℕ+) :
    Set (Path (profiniteIntValue × ℝ × E)) :=
  letI : NeZero (q : ℕ) := ⟨q.ne_zero⟩
  {x | residueValue (q : ℕ) (x 0).1 = 0}

private theorem residueZero_clopen {E : Type*} [TopologicalSpace E] (q : ℕ+) :
    IsClopen (residueZero (E := E) q) := by
  let : NeZero (q : ℕ) := ⟨q.ne_zero⟩
  exact (OrdinaryV89.ProfiniteInt.isClopen_residue_fiber (q : ℕ) 0).preimage
    (continuous_fst.comp (continuous_apply 0))

private def readBlocks {ι : Type*} {E : ι → Type*} (q : ℕ+) (o : ι → Fin (q : ℕ))
    (x : Path (profiniteIntValue × ℝ × ((i : ι) → E i))) : Path ((i : ι) → E i) :=
  fun j i => (x ((q : ℕ) * j + (o i : ℕ))).2.2 i

private theorem continuous_readBlocks {ι : Type*} {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
    (q : ℕ+) (o : ι → Fin (q : ℕ)) : Continuous (readBlocks (E := E) q o) :=
  continuous_pi fun _ => continuous_pi fun i =>
    (continuous_apply i).comp (continuous_snd.snd.comp (continuous_apply _))

private theorem cond_map_preimage {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) {f : Ω → Ω'} (hf : Measurable f) {s : Set Ω'} (hs : MeasurableSet s) :
    ProbabilityTheory.cond (μ.map f) s = (ProbabilityTheory.cond μ (f ⁻¹' s)).map f := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul _ hf.aemeasurable,
    Measure.restrict_map hf hs, Measure.map_apply hf hs]

private theorem empiricalAffineConditioning {ι : Type*} [Countable ι] {E : ι → Type*}
    [∀ i, Zero (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, SecondCountableTopology (E i)]
    [∀ i, MeasurableSpace (E i)]
    [∀ i, BorelSpace (E i)]
    (N q : ℕ+) (a : ι → AffineForm) (c d : ι → ℕ+) (hc : ∀ i, c i * (a i).1 = q)
    (δ : (i : ι) → E i) (F : (i : ι) → ℕ → E i) :
    let rows := fun n i => divisibilityLift (c i * d i) (F i) n
    let p := expandedMarkedEmpiricalLaw δ rows (q * N)
    p.toMeasure (residueZero q) = ((q : ℕ) : ℝ≥0∞)⁻¹ ∧
      (ProbabilityTheory.cond p.toMeasure (residueZero q)).map
          (readBlocks q (fun i => liftOffset q (a i) (c i) (hc i))) =
        ((empiricalLaw (fun z i => affineReading (δ i) (F i) (a i) (d i) z) N :
          ProcessLaw ((i : ι) → E i)) : Measure (Path ((i : ι) → E i))) := by
  intro rows p
  let X (z : ℤ) := (diagonalValue z, (z : ℝ) / ((q * N : ℕ+) : ℕ), signedExtension δ rows z)
  let S := residueZero (E := (i : ι) → E i) q
  let R := readBlocks (E := E) q (fun i => liftOffset q (a i) (c i) (hc i))
  let U := (ShiftLimits.ProcessSpec.uniformPrefix (q * N) : Measure ℕ)
  have hR : Measurable R := (continuous_readBlocks _ _).measurable
  have hX : Measurable (shiftedRow X) := Measurable.of_discrete
  have hS : MeasurableSet S := (residueZero_clopen q).isOpen.measurableSet
  have hpre : shiftedRow X ⁻¹' S = {n | (q : ℕ) ∣ n} := by
    letI : NeZero (q : ℕ) := ⟨q.ne_zero⟩
    ext n
    change residueValue (q : ℕ) (diagonalValue ((n : ℤ) + 0)) = 0 ↔ (q : ℕ) ∣ n
    rw [add_zero]
    change ArithmeticShiftLaws.residue (q : ℕ) (ArithmeticShiftLaws.diagonal (n : ℤ)) = 0 ↔ _
    rw [ArithmeticShiftLaws.residueDiagonal, Int.cast_natCast, ZMod.natCast_eq_zero_iff]
  change (U.map (shiftedRow X)) S = _ ∧
    (ProbabilityTheory.cond (U.map (shiftedRow X)) S).map R = _
  refine ⟨by rw [Measure.map_apply hX hS, hpre]; exact multiplesMass q N, ?_⟩
  rw [cond_map_preimage U hX hS, hpre]
  change ((ProbabilityTheory.cond (ShiftLimits.ProcessSpec.uniformPrefix (q * N) : Measure ℕ)
    {n | (q : ℕ) ∣ n}).map (shiftedRow X)).map R = _
  rw [conditionedPrefix, Measure.map_map hX Measurable.of_discrete,
    Measure.map_map hR Measurable.of_discrete]
  congr 1
  funext n j i
  let z : ℤ := (n : ℤ) + j
  change signedExtension δ rows (((q : ℕ) * n : ℕ) + ((q : ℕ) * j +
      (liftOffset q (a i) (c i) (hc i) : ℕ))) i =
    affineReading (δ i) (F i) (a i) (d i) z
  have hz : ((((q : ℕ) * n : ℕ) : ℤ) + ((q : ℕ) * j +
      (liftOffset q (a i) (c i) (hc i) : ℕ))) =
      (q : ℕ) * z + (scaledOffset (a i) (c i) : ℕ) := by
    simp only [liftOffset, Nat.cast_mul, z]
    ring
  rw [hz]
  have hq := congrArg (fun k : ℕ+ => (k : ℕ)) (hc i)
  rw [← hq]
  rw [show ∀ w : ℤ, signedExtension δ rows w i =
      signedExtension (δ i) (divisibilityLift (c i * d i) (F i)) w by
        intro w; by_cases hw : 0 < w <;> simp [CoreSpec.signedExtension, rows, hw]]
  exact blockedAffineReading (a i) (c i) (d i) (δ i) (F i) z

private theorem affineLimitFromMarked {ι : Type*} [Countable ι] {E : ι → Type*}
    [∀ i, Zero (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, PolishSpace (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (N : ℕ → ℕ+) (q : ℕ+) (a : ι → AffineForm) (c d : ι → ℕ+)
    (hc : ∀ i, c i * (a i).1 = q) (δ : (i : ι) → E i)
    (F : ℕ → (i : ι) → ℕ → E i) (ν : ProcessLaw ((i : ι) → E i))
    (μ : ProcessLaw (profiniteIntValue × ℝ × ((i : ι) → E i)))
    (hν : Tendsto (fun t => empiricalLaw
      (fun z i => affineReading (δ i) (F t i) (a i) (d i) z) (N t)) atTop (𝓝 ν))
    (hμ : IsExpandedMarkedShiftLimit δ
      (fun t n i => divisibilityLift (c i * d i) (F t i) n) (fun t => q * N t) μ) :
    ∃ hm : μ.toMeasure (residueZero q) = ((q : ℕ) : ℝ≥0∞)⁻¹,
      (BlockConditionSpecs.conditioned μ (residueZero q) (by simp [hm])).map
        (readBlocks q (fun i => liftOffset q (a i) (c i) (hc i))) = ν := by
  let P (t : ℕ) := expandedMarkedEmpiricalLaw δ
    (fun n i => divisibilityLift (c i * d i) (F t i) n) (q * N t)
  let S := residueZero (E := (i : ι) → E i) q
  let R := readBlocks (E := E) q (fun i => liftOffset q (a i) (c i) (hc i))
  obtain ⟨φ, hφ, _, hp⟩ := hμ
  change Tendsto (P ∘ φ) atTop (𝓝 μ) at hp
  have hS : IsClopen S := residueZero_clopen q
  have he (t : ℕ) := empiricalAffineConditioning (N t) q a c d hc δ (F t)
  have hm : μ.toMeasure S = ((q : ℕ) : ℝ≥0∞)⁻¹ := by
    have hh := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hp
      (show μ.toMeasure (frontier S) = 0 by simp [hS])
    exact tendsto_nhds_unique hh (tendsto_const_nhds.congr fun t => (he (φ t)).1.symm)
  have hm' : μ.toMeasure S ≠ 0 := by simp [hm]
  refine ⟨hm, ?_⟩
  have hw := weakLimitConditioned hS hp hm'
    (fun t => (he (φ t)).1.trans hm.symm)
  have hr := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hw
    (continuous_readBlocks q (fun i => liftOffset q (a i) (c i) (hc i)))
  apply tendsto_nhds_unique hr
  apply (hν.comp hφ.tendsto_atTop).congr
  intro t
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  exact (he (φ t)).2.symm

private theorem cutoffMul (N : ℕ → ℕ+) (hN : IsCutoffSequence (fun t => (N t : ℕ)))
    (q : ℕ+) : IsCutoffSequence (fun t => ((q * N t : ℕ+) : ℕ)) := by
  refine ⟨fun t => (q * N t).pos, tendsto_atTop_mono (fun t => ?_) hN.2⟩
  change (N t : ℕ) ≤ (q : ℕ) * (N t : ℕ)
  simpa only [one_mul] using Nat.mul_le_mul_right (N t : ℕ) (show 1 ≤ (q : ℕ) from q.pos)

private theorem extractMarkedLifts {ι : Type} [Countable ι] {E : ι → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, FiniteDimensional ℂ (E i)] [∀ i, PolishSpace (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (Q : ℕ → ℕ+) (hQ : IsCutoffSequence (fun t => (Q t : ℕ)))
    (F : ℕ → (i : ι) → ℕ → E i) (d : ι → ℕ+) (δ : (i : ι) → E i)
    (ht : ∀ i, IsTight _ hQ (fun t => F t i)) :
    ∃ μ, IsExpandedMarkedShiftLimit δ (fun t n i => divisibilityLift (d i) (F t i) n) Q μ := by
  let G (t : ℕ) (i : ι) := divisibilityLift (d i) (F t i)
  have hg (i : ι) : IsTight _ hQ (fun t => G t i) :=
    ArithmeticShiftLaws.divisibilityLiftTight Q hQ.2 (fun t => F t i) (d i) (ht i)
  have hc (i : ι) : ExtractSpec.TightLaws (fun t =>
      ShiftLimits.ProcessSpec.marginal 0 (ordinaryEmpiricalLaw (δ i) (G t i) (Q t))) :=
    (Extract.tightNormTails Q (δ i) (fun t => G t i) hQ.2).mp (hg i)
  obtain ⟨_, ν, hν⟩ := Extract.jointExtraction Q δ G hQ.2 hc
  have hv : IsOrdinaryShiftLimit δ (fun t n i => G t i n) Q ν := hν
  obtain ⟨μ, hμ, _⟩ := Extract.markedExtraction δ (fun t n i => G t i n) Q ν hv
  exact ⟨μ.map ExtractSpec.expandMarks, Extract.markedExpansion δ (fun t n i => G t i n) Q μ hμ⟩

private theorem residueZero_invariant {E : Type} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] (d : E) (F : ℕ → ℕ → E) (N : ℕ → ℕ+)
    (μ : ProcessLaw (profiniteIntValue × ℝ × E)) (q : ℕ+)
    (hμ : IsExpandedMarkedShiftLimit d F N μ) :
    (BlockConditionSpecs.advance q ⁻¹' residueZero q) =ᵐ[μ.toMeasure] residueZero q := by
  let : NeZero (q : ℕ) := ⟨q.ne_zero⟩
  filter_upwards [(Extract.expandedCollapse d F N μ hμ).2.2.2] with x hx
  apply propext
  change residueValue (q : ℕ) (x (0 + (q : ℕ))).1 = 0 ↔
    residueValue (q : ℕ) (x 0).1 = 0
  rw [zero_add, (hx (q : ℕ)).1]
  change ArithmeticShiftLaws.residue (q : ℕ) (ArithmeticShiftLaws.translate (q : ℕ) (x 0).1) = 0 ↔
    ArithmeticShiftLaws.residue (q : ℕ) (x 0).1 = 0
  rw [ArithmeticShiftLaws.residueTranslate, Int.cast_natCast, ZMod.natCast_self, add_zero]

open ComplexShiftLimits.EntropySpec
open private conditionalLaw_map from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
open BlockConditionSpecs (group ungroup blockBackground)
open GroupDescentSpecs

private def blockSite (q : ℕ+) (jr : ℤ × Fin (q : ℕ)) : ℤ :=
  (q : ℕ) * jr.1 + (jr.2 : ℕ)

private theorem blockSite_injective (q : ℕ+) : Function.Injective (blockSite q) := by
  intro ⟨j, r⟩ ⟨k, s⟩ h
  have hq : (0 : ℤ) < (q : ℕ) := by exact_mod_cast q.pos
  have hd (j : ℤ) (r : Fin (q : ℕ)) :
      blockSite q (j, r) / (q : ℕ) = j ∧ blockSite q (j, r) % (q : ℕ) = (r : ℕ) :=
    (Int.ediv_emod_unique hq).2 ⟨by simp [blockSite, add_comm], by positivity,
      by exact_mod_cast r.isLt⟩
  exact Prod.ext ((hd j r).1.symm.trans (h ▸ (hd k s).1))
    (Fin.ext (by exact_mod_cast ((hd j r).2.symm.trans (h ▸ (hd k s).2))))

private noncomputable def blockKernel {D : Type*} [MeasurableSpace D] (q : ℕ+)
    (p : Path (ProbabilityMeasure D)) (j : ℤ) : ProbabilityMeasure (Fin (q : ℕ) → D) :=
  ⟨Measure.pi (fun r => (p (blockSite q (j, r)) : Measure D)), inferInstance⟩

private theorem blockPathProduct {D : Type*} [MeasurableSpace D]
    (q : ℕ+) (p : Path (ProbabilityMeasure D)) (J : Finset ℤ) :
    (Measure.infinitePi fun i : ℤ => (p i : Measure D)).map
        (fun x (j : J) (r : Fin (q : ℕ)) => x (blockSite q (j, r))) =
      Measure.pi (fun j : J => (blockKernel q p j : Measure (Fin (q : ℕ) → D))) := by
  let f (z : J × Fin (q : ℕ)) := blockSite q (z.1, z.2)
  have hf : Function.Injective f := by
    intro z w h
    have hh := blockSite_injective q h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (congrArg (fun z : ℤ × Fin (q : ℕ) => z.2) hh)
  let M := Measure.infinitePi fun i : ℤ => (p i : Measure D)
  let e : ((J × Fin (q : ℕ)) → D) ≃ᵐ (J → Fin (q : ℕ) → D) :=
    MeasurableEquiv.curry J (Fin (q : ℕ)) D
  have hproj : Measurable (fun (x : Path D) z => x (f z)) :=
    measurable_pi_iff.mpr fun z => measurable_pi_apply (f z)
  change M.map (e ∘ fun x z => x (f z)) = _
  rw [← Measure.map_map e.measurable hproj]
  change ((Measure.infinitePi fun i : ℤ => (p i : Measure D)).map
    (fun x z => x (f z))).map e = _
  rw [Measure.map_infinitePi_infinitePi_of_inj hf]
  change (Measure.infinitePi fun z : J × Fin (q : ℕ) => (p (f z) : Measure D)).map
    (MeasurableEquiv.curry J (Fin (q : ℕ)) D) = _
  rw [Measure.infinitePi_map_curry (fun (j : J) (r : Fin (q : ℕ)) =>
    (p (f (j, r)) : Measure D)), Measure.infinitePi_eq_pi]
  congr 1
  funext j
  exact Measure.infinitePi_eq_pi _

private theorem blockSiteLaw {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    (q : ℕ+) (p : ProcessLaw (Fin (q : ℕ) → A × D))
    (K : Path (A × D) → Path (ProbabilityMeasure D))
    (h : ∀ I : Finset ℤ,
      IsConditionalLaw p.toMeasure (observedField p.toMeasure (blockBackground (q := q)) univ)
        (fun x (i : I) => (ungroup q x i).2) (finiteKernelProduct (K ∘ ungroup q) I))
    (J : Finset ℤ) :
    IsConditionalLaw p.toMeasure (observedField p.toMeasure (blockBackground (q := q)) univ)
      (fun x (j : J) (r : Fin (q : ℕ)) => (x j r).2)
      (finiteKernelProduct (fun x => blockKernel q (K (ungroup q x))) J) := by
  classical
  let I := (J ×ˢ (Finset.univ : Finset (Fin (q : ℕ)))).image (blockSite q)
  let sel (j : J) (r : Fin (q : ℕ)) : I :=
    ⟨blockSite q (j, r), Finset.mem_image.mpr ⟨(j, r), by simp [j.property], rfl⟩⟩
  let proj (y : I → D) (j : J) (r : Fin (q : ℕ)) := y (sel j r)
  have hproj : Measurable proj :=
    measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun r => measurable_pi_apply (sel j r)
  have hf (x : Path (Fin (q : ℕ) → A × D)) :
      proj (fun (i : I) => (ungroup q x i).2) = fun (j : J) r => (x j r).2 := by
    funext j r
    exact congrArg (fun y : Path (Fin (q : ℕ) → A × D) => (y j r).2)
      (BlockCondition.group_ungroup q x)
  have hk (x : Path (Fin (q : ℕ) → A × D)) :
      (finiteKernelProduct (fun x => K (ungroup q x)) I x).map proj =
        finiteKernelProduct (fun x => blockKernel q (K (ungroup q x))) J x := by
    apply ProbabilityMeasure.toMeasure_injective
    let k := K (ungroup q x)
    have he := Measure.infinitePi_map_restrict (I := I) (fun i => (k i : Measure D))
    change (Measure.pi (fun i : I => (k i : Measure D))).map proj = _
    rw [← he, Measure.map_map hproj (measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℤ))]
    exact blockPathProduct q k J
  simpa only [Function.comp_def, hf, hk] using
    conditionalLaw_map (h I) hproj

private theorem residueZero_in_remotePast {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (X : Ω → Path (profiniteIntValue × ℝ × E)) (q : ℕ+)
    (hmark : ∀ᵐ ω ∂P, ∀ j : ℤ, (X ω j).1 = translateValue j (X ω 0).1) :
    MeasurableSet[remotePast P X] (X ⁻¹' residueZero q) := by
  let : NeZero (q : ℕ) := ⟨q.ne_zero⟩
  change MeasurableSet[⨅ n : ℕ+, observedField P X {i | i ≤ -((n : ℕ) : ℤ)}]
    (X ⁻¹' residueZero q)
  rw [MeasurableSpace.measurableSet_iInf]
  intro n
  let I : Set ℤ := {i | i ≤ -((n : ℕ) : ℤ)}
  let j : I := ⟨-((n : ℕ) : ℤ), by change (-((n : ℕ) : ℤ)) ≤ -((n : ℕ) : ℤ); exact le_rfl⟩
  let U (y : I → profiniteIntValue × ℝ × E) :=
    ArithmeticShiftLaws.residue (q : ℕ) (y j).1
  have hU : Measurable U :=
    ((OrdinaryV89.ProfiniteInt.continuous_residue (q : ℕ)).measurable.comp measurable_fst).comp
      (measurable_pi_apply j)
  let T : Set (I → profiniteIntValue × ℝ × E) :=
    U ⁻¹' {((j : ℤ) : ZMod (q : ℕ))}
  have hT : MeasurableSet T := hU (measurableSet_singleton _)
  let B (x : Ω) (i : I) := X x i
  have he : (X ⁻¹' residueZero q) =ᵐ[P] (B ⁻¹' T) := by
    filter_upwards [hmark] with x hx
    apply propext
    change ArithmeticShiftLaws.residue (q : ℕ) (X x 0).1 = 0 ↔
      ArithmeticShiftLaws.residue (q : ℕ) (X x j).1 = ((j : ℤ) : ZMod (q : ℕ))
    rw [hx j]
    change ArithmeticShiftLaws.residue (q : ℕ) (X x 0).1 = 0 ↔
      ArithmeticShiftLaws.residue (q : ℕ) (ArithmeticShiftLaws.translate j (X x 0).1) = _
    rw [ArithmeticShiftLaws.residueTranslate, add_eq_right]
  exact ⟨_, ⟨T, hT, rfl⟩, he⟩

open private kernel_le_background from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
open private measurable_pairPaths probMap_comp stationary_map from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy

private theorem conditionMarkedJoining {A E : Type}
    [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSpace E] [StandardBorelSpace E]
    (ρ : ProcessLaw (A × (profiniteIntValue × ℝ × E)))
    (K : Path (A × (profiniteIntValue × ℝ × E)) →
      Path (ProbabilityMeasure (profiniteIntValue × ℝ × E)))
    (q : ℕ+) (hprod : ConditionalLawSpec.isConditionalProductJoiningValue ρ K)
    (hm : (secondProcessMarginal ρ).toMeasure (residueZero q) = ((q : ℕ) : ℝ≥0∞)⁻¹)
    (hmark : ∀ᵐ x ∂(secondProcessMarginal ρ).toMeasure, ∀ j : ℤ,
      (x j).1 = translateValue j (x 0).1)
    (hInv : (BlockConditionSpecs.advance q ⁻¹' residueZero q) =ᵐ[
      (secondProcessMarginal ρ).toMeasure] residueZero q) :
    let X (x : Path (A × (profiniteIntValue × ℝ × E))) (j : ℤ) := (x j).2
    let s := X ⁻¹' residueZero q
    ∃ hmass : ρ.toMeasure s = ((q : ℕ) : ℝ≥0∞)⁻¹,
      let p := (BlockConditionSpecs.conditioned ρ s (by simp [hmass])).map (group q)
      let B := blockBackground (A := A) (E := profiniteIntValue × ℝ × E) (q := q)
      let Y (x : Path (Fin (q : ℕ) → A × (profiniteIntValue × ℝ × E))) (j : ℤ)
          (r : Fin (q : ℕ)) := (x j r).2
      Stationary p ∧ processEntropy (p.map B) = 0 ∧
        RecoveryBridgeSpecs.RealizationProduct p.toMeasure B Y
          (fun x => blockKernel q (K (ungroup q x))) := by
  classical
  intro X s
  let B (x : Path (A × (profiniteIntValue × ℝ × E))) (j : ℤ) := (x j).1
  have hB : Measurable B := measurable_pi_iff.mpr fun j =>
    measurable_fst.comp (measurable_pi_apply j)
  have hX : Measurable X := measurable_pi_iff.mpr fun j =>
    measurable_snd.comp (measurable_pi_apply j)
  have hpair : (fun x => pairPaths (B x) (X x)) = id := rfl
  have hstat : Stationary (ρ.map (fun x => pairPaths (B x) (X x))) := by
    rw [hpair, show ρ.map id = ρ from ProbabilityMeasure.toMeasure_injective Measure.map_id]
    exact hprod.1
  have hzero : processEntropy (ρ.map B) = 0 := hprod.2.1
  have hreal : RecoveryBridgeSpecs.RealizationProduct ρ.toMeasure B X K := hprod.2.2
  obtain ⟨_, _, _, hfield, _, _, _, _, _⟩ :=
    KernelRecovery.realizedRecovery ρ B X hB hX hstat hzero K hreal
  have hf : MeasurePreserving X ρ.toMeasure (secondProcessMarginal ρ).toMeasure := ⟨hX, rfl⟩
  have hMeas : MeasurableSet (residueZero (E := E) q) :=
    by
      let : NeZero (q : ℕ) := ⟨q.ne_zero⟩
      have h0 : Measurable (fun x : Path (profiniteIntValue × ℝ × E) => (x 0).1) :=
        measurable_fst.comp (measurable_pi_apply (0 : ℤ))
      exact h0 (OrdinaryV89.ProfiniteInt.isClopen_residue_fiber (q : ℕ) 0).isOpen.measurableSet
  have hmass : ρ.toMeasure s = ((q : ℕ) : ℝ≥0∞)⁻¹ :=
    (hf.measure_preimage hMeas.nullMeasurableSet).trans hm
  have hinv' : (BlockConditionSpecs.advance q ⁻¹' s) =ᵐ[ρ.toMeasure] s :=
    hf.quasiMeasurePreserving.ae hInv
  have hmem : MeasurableSet[observedField ρ.toMeasure B univ] s :=
    kernel_le_background ρ K ((RecoveryBridge.joiningRecovery ρ K).mp hprod) s (by
      change @MeasurableSet _ (kernelField ρ.toMeasure K) s
      rw [hfield]
      exact residueZero_in_remotePast ρ.toMeasure X q (hf.quasiMeasurePreserving.ae hmark))
  refine ⟨hmass, ?_⟩
  have hb := BlockCondition.completedConditionalProducts ρ K q s hmem hmass hinv' hprod
  refine ⟨hb.1, hb.2.1, ?_, fun J => blockSiteLaw q _ K hb.2.2 J⟩
  intro j
  let J : Finset ℤ := {j}
  let a : J := ⟨j, by simp [J]⟩
  have hj := blockSiteLaw q _ K hb.2.2 J
  have hk (x : Path (Fin (q : ℕ) → A × (profiniteIntValue × ℝ × E))) :
      (finiteKernelProduct (fun x => blockKernel q (K (ungroup q x))) J x).map
          (fun z => z a) = blockKernel q (K (ungroup q x)) j := by
    apply ProbabilityMeasure.toMeasure_injective
    change (Measure.pi (fun i : J => (blockKernel q (K (ungroup q x)) i).toMeasure)).map
      (Function.eval a) = _
    rw [Measure.pi_map_eval]
    simp [a]
  simpa only [Function.comp_def, hk, a] using
    conditionalLaw_map hj (measurable_pi_apply a)

private def blockLetter {D : Type*} {ι : Type*} {E : ι → Type*} {q : ℕ+}
    (o : ι → Fin (q : ℕ)) (b : (i : ι) → D → E i)
    (x : Fin (q : ℕ) → D) (i : ι) : E i :=
  b i (x (o i))

open private independent_map_iff from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.GroupDescent

private theorem blockLetterIndependent {D ι G : Type*} {E : ι → Type*}
    [MeasurableSpace D] [∀ i, MeasurableSpace (E i)]
    (q : ℕ+) (o : ι → Fin (q : ℕ)) (lab : ι → G)
    (ho : ∀ i j, o i = o j ↔ lab i = lab j)
    (b : (i : ι) → D → E i) (hb : ∀ i, Measurable (b i))
    (L : Fin (q : ℕ) → ProbabilityMeasure D) :
    let p : ProbabilityMeasure (Fin (q : ℕ) → D) :=
      ⟨Measure.pi (fun r => (L r : Measure D)), inferInstance⟩
    iIndepFun (groupProjection lab) (p.map (blockLetter o b)).toMeasure := by
  classical
  intro p
  have hread : Measurable (blockLetter o b) :=
    measurable_pi_iff.mpr fun i => (hb i).comp (measurable_pi_apply (o i))
  apply (independent_map_iff p hread (b := groupProjection lab) (fun g => measurable_pi_iff.mpr
    fun i => measurable_pi_apply (i : ι))).mpr
  let F (g : G) (x : Fin (q : ℕ) → D) := groupProjection lab g (blockLetter o b x)
  change iIndepFun F p.toMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let I := S.filter fun g => g ∈ Set.range lab
  by_cases hbad : ∃ g ∈ S, F g ⁻¹' sets g = ∅
  · obtain ⟨g, hg, he⟩ := hbad
    have hInter : (⋂ i ∈ S, F i ⁻¹' sets i) = ∅ :=
      subset_empty_iff.mp (he ▸ iInter₂_subset g hg)
    rw [hInter, measure_empty, Finset.prod_eq_zero hg (by rw [he, measure_empty])]
  have hout (g : G) (hg : g ∈ S) (hgi : g ∉ I) : F g ⁻¹' sets g = univ := by
    have hr : g ∉ Set.range lab := fun hh => hgi (Finset.mem_filter.mpr ⟨hg, hh⟩)
    haveI : IsEmpty {i // lab i = g} := ⟨fun i => hr ⟨i, i.property⟩⟩
    apply Set.eq_univ_of_forall
    intro x
    by_contra hx
    apply hbad
    refine ⟨g, hg, Set.eq_empty_iff_forall_notMem.mpr fun y hy => hx ?_⟩
    change F g x ∈ sets g
    change F g y ∈ sets g at hy
    convert hy
  have hInt : (⋂ g ∈ S, F g ⁻¹' sets g) = ⋂ g : I, F g ⁻¹' sets g := by
    ext x
    simp only [Set.mem_iInter]
    exact ⟨fun h g => h g (Finset.mem_filter.mp g.property).1,
      fun h g hg => by
        by_cases hi : g ∈ I
        · exact h ⟨g, hi⟩
        · simp [hout g hg hi]⟩
  have hProd : (∏ g ∈ I, p.toMeasure (F g ⁻¹' sets g)) =
      ∏ g ∈ S, p.toMeasure (F g ⁻¹' sets g) :=
    Finset.prod_filter_of_ne (p := fun g => g ∈ Set.range lab) fun g hg hne => by
      by_contra hn
      exact hne (by rw [hout g hg (fun hi => hn (Finset.mem_filter.mp hi).2), measure_univ])
  rw [hInt, ← hProd, ← Finset.prod_coe_sort I]
  let idx (g : I) : ι := ((Finset.mem_filter.mp g.property).2 : g.val ∈ Set.range lab).choose
  have hidx (g : I) : lab (idx g) = g := ((Finset.mem_filter.mp g.property).2 :
    g.val ∈ Set.range lab).choose_spec
  let atOffset (g : I) := o (idx g)
  have hinj : Function.Injective atOffset := fun g h he =>
    Subtype.ext ((hidx g).symm.trans (((ho _ _).mp he).trans (hidx h)))
  have hind : iIndepFun (fun (r : Fin (q : ℕ)) (x : Fin (q : ℕ) → D) => x r)
      p.toMeasure := iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  let read (g : I) (v : D) (i : {i // lab i = g.val}) := b i v
  have hr (g : I) : Measurable (read g) := measurable_pi_iff.mpr fun i => hb i
  have he (g : I) : read g ∘ (fun (x : Fin (q : ℕ) → D) => x (atOffset g)) = F g := by
    funext x i
    have hi := (ho i (idx g)).mpr (i.property.trans (hidx g).symm)
    change b i (x (o (idx g))) = b i (x (o i))
    rw [hi]
  have hi := (hind.precomp hinj).comp read hr
  simp only [he] at hi
  simpa using hi.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun (g : I) => sets g) (fun g _ => hsets g (Finset.mem_filter.mp g.property).1)

open ShiftLimits.EntropySpec (symbolCoding)
open private empiricalMap measurableCode continuousCode from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.VaryingPhases

private theorem markedPhaseProduct {ι : Type} [Countable ι] [Nonempty ι] {E : ι → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, FiniteDimensional ℂ (E i)] [∀ i, PolishSpace (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (hP : FixedProblemSpec.fixedPhaseProductValue) (N : ℕ → ℕ+)
    (hN : IsCutoffSequence (fun t => (N t : ℕ))) (F : ℕ → (i : ι) → ℕ → E i)
    (d : ι → ℕ+) (δ : (i : ι) → E i)
    (hF : ∀ i, InPhaseApproximationClass _ hN (fun t => F t i))
    (μ : ProcessLaw (profiniteIntValue × ℝ × ((i : ι) → E i)))
    (hμ : IsExpandedMarkedShiftLimit δ (fun t n i => divisibilityLift (d i) (F t i) n) N μ) :
    ConditionalLawSpec.hasConditionalProductValue.{0, 0} μ := by
  classical
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  let g (i : ι) := (hf i).choose
  have hg (i : ι) : f (g i) = i := (hf i).choose_spec
  let L := profiniteIntValue × ℝ × ((i : ι) → E i)
  let R := profiniteIntValue × ℝ × ((k : ℕ) → ℕ+ → E (f k))
  let B (x : L) : R := (x.1, x.2.1, fun k _ => x.2.2 (f k))
  let U (y : R) : L := (y.1, y.2.1, fun i => cast (congrArg E (hg i)) (y.2.2 (g i) 1))
  have hB : Continuous B :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_pi fun k =>
      continuous_pi fun _ => (continuous_apply (f k)).comp continuous_snd.snd))
  have ht {i j : ι} (h : i = j) : Continuous (cast (congrArg E h) : E i → E j) := by
    subst j
    exact continuous_id
  have hU : Continuous U :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_pi fun i =>
      (ht (hg i)).comp ((continuous_apply 1).comp ((continuous_apply (g i)).comp continuous_snd.snd))))
  have hUB : U ∘ B = id := by
    have hh (v : (i : ι) → E i) {i j : ι} (h : i = j) :
        cast (congrArg E h) (v i) = v j := by subst j; rfl
    funext x
    exact Prod.ext rfl (Prod.ext rfl (funext fun i => hh x.2.2 (hg i)))
  letI (k : ℕ) : BorelSpace (E (f k)) := inferInstance
  letI (k : ℕ) : SecondCountableTopology (E (f k)) := inferInstance
  haveI : BorelSpace (Path R) := by
    dsimp [R]
    infer_instance
  let μ₁ := μ.map (symbolCoding B)
  have hμ₁ : IsExpandedMarkedShiftLimit (fun k (_ : ℕ+) => δ (f k))
      (fun t n k (_ : ℕ+) => divisibilityLift (d (f k)) (F t (f k)) n) N μ₁ := by
    obtain ⟨φ, hφ, hNφ, hw⟩ := hμ
    refine ⟨φ, hφ, hNφ, ?_⟩
    apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hw
      (continuousCode hB)).congr
    intro t
    let W (z : ℤ) : L := (diagonalValue z, (z : ℝ) / (N (φ t) : ℕ),
      signedExtension δ (fun n i => divisibilityLift (d i) (F (φ t) i) n) z)
    let W' (z : ℤ) : R := (diagonalValue z, (z : ℝ) / (N (φ t) : ℕ),
      signedExtension (fun k (_ : ℕ+) => δ (f k))
        (fun n k (_ : ℕ+) => divisibilityLift (d (f k)) (F (φ t) (f k)) n) z)
    change (empiricalLaw W (N (φ t))).map (symbolCoding B) = empiricalLaw W' (N (φ t))
    rw [empiricalMap _ hB.measurable]
    congr 1
    funext z
    by_cases hz : 0 < z <;> simp [B, W, W', CoreSpec.signedExtension, hz]
  have hp := ArithmeticShiftLaws.phaseTransfer hP N hN.2 (fun t k => F t (f k))
    (fun k _ => d (f k)) (fun k => hF (f k)) (fun k _ => δ (f k)) μ₁ hμ₁
  have hc : μ₁.map (symbolCoding U) = μ := by
    rw [probMap_comp μ (measurableCode hB.measurable) (measurableCode hU.measurable)]
    have he : symbolCoding U ∘ symbolCoding B = id := by
      funext x j
      exact congrFun hUB (x j)
    rw [he]
    exact ProbabilityMeasure.toMeasure_injective Measure.map_id
  rw [← hc]
  exact KernelRecovery.siteMap μ₁ U hU.measurable hp

open private mapProduct from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrefixProduct
open private measurableSet_independent measurable_groupProjection from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.GroupDescent
open private ae_of_map from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrefixProduct
open private preserving_probMap from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy

private def GroupedWitness {ι : Type} {E : ι → Type} [∀ i, MeasurableSpace (E i)]
    [StandardBorelSpace ((i : ι) → E i)]
    (label : ι → ℚ) (ν : ProcessLaw ((i : ι) → E i)) : Prop :=
  ∃ (A : Type) (mA : MeasurableSpace A) (_ : @StandardBorelSpace A mA)
    (ρ : ProcessLaw (A × ((i : ι) → E i)))
    (K : Path (A × ((i : ι) → E i)) → Path (ProbabilityMeasure ((i : ι) → E i))),
    secondProcessMarginal ρ = ν ∧ ConditionalLawSpec.isConditionalProductJoiningValue ρ K ∧
    ∀ᵐ x ∂ρ.toMeasure, ∀ j, iIndepFun (groupProjection label) (K x j).toMeasure

private theorem blockAffineWitness {ι : Type} {E : ι → Type} [Countable ι]
    [∀ i, TopologicalSpace (E i)] [∀ i, PolishSpace (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (q : ℕ+) (o : ι → Fin (q : ℕ)) (label : ι → ℚ)
    (ho : ∀ i j, o i = o j ↔ label i = label j)
    (μ : ProcessLaw (profiniteIntValue × ℝ × ((i : ι) → E i)))
    (hprod : ConditionalLawSpec.hasConditionalProductValue.{0, 0} μ)
    (hm : μ.toMeasure (residueZero q) = ((q : ℕ) : ℝ≥0∞)⁻¹)
    (hmark : ∀ᵐ x ∂μ.toMeasure, ∀ j : ℤ, (x j).1 = translateValue j (x 0).1)
    (hInv : (BlockConditionSpecs.advance q ⁻¹' residueZero q) =ᵐ[μ.toMeasure] residueZero q) :
    GroupedWitness label ((BlockConditionSpecs.conditioned μ (residueZero q) (by simp [hm])).map
      (readBlocks q o)) := by
  let D := profiniteIntValue × ℝ × ((i : ι) → E i)
  obtain ⟨A, mA, hA, ρ, K, hρ, hK⟩ := hprod
  letI := mA
  letI := hA
  let X (x : Path (A × D)) (j : ℤ) := (x j).2
  let s := X ⁻¹' residueZero q
  have hX : Measurable X := measurable_pi_iff.mpr fun j =>
    measurable_snd.comp (measurable_pi_apply j)
  obtain ⟨hs, hstat, hzero, hp⟩ :=
    conditionMarkedJoining ρ K q hK (by simpa only [hρ] using hm)
      (by simpa only [hρ] using hmark) (by simpa only [hρ] using hInv)
  have hmass : ρ.toMeasure s = ((q : ℕ) : ℝ≥0∞)⁻¹ := hs
  let p := (BlockConditionSpecs.conditioned ρ s (by simp [hmass])).map (group q)
  let B := blockBackground (A := A) (E := D) (q := q)
  let b (i : ι) (y : D) := y.2.2 i
  have hb (i : ι) : Measurable (b i) :=
    (measurable_pi_apply i).comp measurable_snd.snd
  let b₀ := blockLetter o b
  have hb₀ : Measurable b₀ :=
    measurable_pi_iff.mpr fun i => (hb i).comp (measurable_pi_apply (o i))
  let Y₀ (x : Path (Fin (q : ℕ) → A × D)) (j : ℤ) (r : Fin (q : ℕ)) := (x j r).2
  let Y := symbolCoding b₀ ∘ Y₀
  let L (x : Path (Fin (q : ℕ) → A × D)) (j : ℤ) :=
    (blockKernel q (K (ungroup q x)) j).map b₀
  have hB : Measurable B :=
    measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun r =>
      measurable_fst.comp ((measurable_pi_apply r).comp (measurable_pi_apply j))
  have hY₀ : Measurable Y₀ :=
    measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun r =>
      measurable_snd.comp ((measurable_pi_apply r).comp (measurable_pi_apply j))
  have hY : Measurable Y := (measurableCode hb₀).comp hY₀
  let T := fun x => pairPaths (B x) (Y x)
  have hT : Measurable T := measurable_pairPaths hB hY
  have hstat' : Stationary (p.map T) := stationary_map hstat hT (Eventually.of_forall fun _ => rfl)
  have hp' : RecoveryBridgeSpecs.RealizationProduct p.toMeasure B Y L := mapProduct hb₀ hp
  obtain ⟨k, hk, he, hr⟩ :=
    (RecoveryBridge.realizationRecovery p B Y hB hY L).mp ⟨hstat', hzero, hp'⟩
  let W := p.map T
  let k' (x : Path ((Fin (q : ℕ) → A) × ((i : ι) → E i))) := k (symbolCoding Prod.fst x)
  have h₁ : secondProcessMarginal W = p.map Y :=
    probMap_comp p hT (measurableCode measurable_snd)
  have h₂ : p.map Y = (BlockConditionSpecs.conditioned μ (residueZero q) (by simp [hm])).map
      (readBlocks q o) := by
    rw [probMap_comp _ (BlockCondition.measurableGroup q) hY]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    change (ProbabilityTheory.cond ρ.toMeasure s).map
      (readBlocks q o ∘ X) = (ProbabilityTheory.cond μ.toMeasure (residueZero q)).map (readBlocks q o)
    have hs' : MeasurableSet (residueZero (E := (i : ι) → E i) q) :=
      (residueZero_clopen q).isOpen.measurableSet
    rw [← Measure.map_map (continuous_readBlocks q o).measurable hX,
      ← cond_map_preimage ρ.toMeasure hX hs']
    have he' : ρ.toMeasure.map X = μ.toMeasure := congrArg ProbabilityMeasure.toMeasure hρ
    rw [he']
  refine ⟨_, inferInstance, inferInstance, W, k', h₁.trans h₂,
    (RecoveryBridge.joiningRecovery W k').mpr hr, ?_⟩
  refine ae_all_iff.mpr fun j => ae_of_map (preserving_probMap p hT)
    (measurableSet_independent ((hk.comp (measurableCode measurable_fst)).eval (a := j))
      (measurable_groupProjection label)) ?_
  filter_upwards [he] with x hx
  change iIndepFun (groupProjection label) (k (B x) j).toMeasure
  have hx' : L x j = k (B x) j := congrFun hx j
  rw [← hx']
  exact blockLetterIndependent q o label ho b hb (fun r => K (ungroup q x) (blockSite q (j, r)))

private theorem finiteAffineWitness.{u} (hPhase : ApproxBSpec.phaseApproximationStatement.{u})
    (hP : FixedProblemSpec.fixedPhaseProductValue)
    {ι : Type} [Fintype ι] [Nonempty ι] {A : ι → Type u}
    [∀ i, CommRing (A i)] [∀ i, Algebra ℂ (A i)] [∀ i, FiniteDimensional ℂ (A i)]
    (V : (i : ι) → ℕ → A i) (hV : ∀ i, IsMultiplicative (V i))
    (r : ι → ℕ) (N : ℕ → ℕ+) (hN : IsCutoffSequence (fun t => (N t : ℕ)))
    (L : (i : ι) → ℕ → A i →ₗ[ℂ] (Fin (r i) → ℂ))
    (ht : ∀ i, IsTight _ hN (fun t => observe (V i) (L i t)))
    (a : ι → AffineForm) (d : ι → ℕ+) (δ : (i : ι) → Fin (r i) → ℂ)
    (ν : ProcessLaw ((i : ι) → Fin (r i) → ℂ))
    (hν : Tendsto (fun t => empiricalLaw
      (fun z i => affineReading (δ i) (observe (V i) (L i t)) (a i) (d i) z) (N t)) atTop (𝓝 ν)) :
    GroupedWitness (fraction ∘ a) ν := by
  obtain ⟨q, c, hc⟩ := existsCommonCutoff a
  let o i := liftOffset q (a i) (c i) (hc i)
  have ho i j : o i = o j ↔ fraction (a i) = fraction (a j) :=
    liftOffset_eq_iff q (a i) (a j) (c i) (c j) (hc i) (hc j)
  let Q t := q * N t
  let F t i := observe (V i) (L i t)
  have hQ : IsCutoffSequence (fun t => (Q t : ℕ)) := cutoffMul N hN q
  have hf i : InPhaseApproximationClass _ hQ (fun t => F t i) :=
    enlargedPhaseClass hPhase (V i) (hV i) (r i) N hN (L i) (ht i) q hQ
  obtain ⟨μ, hμ⟩ := extractMarkedLifts Q hQ F (fun i => c i * d i) δ (fun i => (hf i).1)
  have hprod := markedPhaseProduct hP Q hQ F (fun i => c i * d i) δ hf μ hμ
  have hmark := (Extract.expandedCollapse δ _ Q μ hμ).2.2.2.mono fun _ h j => (h j).1
  have hinv := residueZero_invariant δ _ Q μ q hμ
  obtain ⟨hm, h⟩ := affineLimitFromMarked N q a c d hc δ F ν μ hν hμ
  rw [← h]
  exact blockAffineWitness q o (fraction ∘ a) ho μ hprod hm hmark hinv

open private mapEmpiricalLimit from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.VaryingPhases
open private independent_map_iff groupProduct_of_site from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.GroupDescent
open private intrinsicKernel from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrefixProduct
open ShiftLimits.ProcessSpec (firstProcessMarginal)
open ComplexShiftLimits.ConditionOnKernel.Specs (pathProduct)

private theorem subsingletonMeasure {E : Type*} [MeasurableSpace E] [Subsingleton E]
    (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q] : p = q := by
  ext s hs
  by_cases h : s.Nonempty
  · obtain ⟨x, hx⟩ := h
    have he : s = univ := eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
    simp [he]
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

private theorem subsingletonProbability {E : Type*} [MeasurableSpace E] [Subsingleton E]
    (p q : ProbabilityMeasure E) : p = q :=
  ProbabilityMeasure.toMeasure_injective (subsingletonMeasure p.toMeasure q.toMeasure)

private theorem constantConditionalLaw {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    (P : Measure Ω) (G : MeasurableSpace Ω) (e : E) :
    @IsConditionalLaw Ω E mΩ mE P G (fun _ => e) (fun _ => ⟨Measure.dirac e, inferInstance⟩) := by
  refine ⟨measurable_const, ?_⟩
  intro s hs t _
  letI := mΩ
  let T : Set (NullMeasurableSpace Ω P) := t
  change (∫⁻ _ in T, Measure.dirac e s ∂P.completion) =
    P.completion (T ∩ (fun _ : NullMeasurableSpace Ω P => e) ⁻¹' s)
  by_cases h : e ∈ s
  · rw [Set.preimage_const_of_mem h, Measure.dirac_apply' _ hs, indicator_of_mem h,
      lintegral_const, Pi.one_apply, one_mul, Measure.restrict_apply_univ, inter_univ]
  · rw [Set.preimage_const_of_notMem h, Measure.dirac_apply' _ hs, indicator_of_notMem h,
      lintegral_zero, inter_empty, measure_empty]

private theorem emptyGroupedWitness {ι : Type} [IsEmpty ι] {E : ι → Type}
    [∀ i, MeasurableSpace (E i)] [StandardBorelSpace ((i : ι) → E i)]
    (label : ι → ℚ) (ν : ProcessLaw ((i : ι) → E i)) :
    GroupedWitness label ν := by
  let D := (i : ι) → E i
  let e : D := isEmptyElim
  let p : ProbabilityMeasure D := ⟨Measure.dirac e, inferInstance⟩
  let ρ := ν.map (fun x => pairPaths x x)
  let K (_ : Path (D × D)) (_ : ℤ) := p
  have hs : Stationary ρ := by
    change ρ.map ShiftLimits.ProcessSpec.shift = ρ
    exact subsingletonProbability _ _
  have hz : processEntropy (firstProcessMarginal ρ) = 0 := by
    rw [show firstProcessMarginal ρ = p.map (fun z _ => z) from subsingletonProbability _ _]
    exact EntropyRates.constantRateZero p
  let P : Measure (Path (D × D)) := ρ
  let G := observedField P (fun x j => (x j).1) univ
  refine ⟨D, inferInstance, inferInstance, ρ, K, subsingletonProbability _ _,
    ⟨hs, hz, ?_, ?_⟩, ?_⟩
  · intro j
    change @IsConditionalLaw (Path (D × D)) D MeasurableSpace.pi _ P G
      (fun x => (x j).2) (fun _ => p)
    have he : (fun x : Path (D × D) => (x j).2) = fun _ => e := Subsingleton.elim _ _
    rw [he]
    exact @constantConditionalLaw _ _ MeasurableSpace.pi _ P G e
  · intro J
    change @IsConditionalLaw (Path (D × D)) (J → D) MeasurableSpace.pi _ P G
      (fun x (j : J) => (x j).2) (finiteKernelProduct K J)
    have he : (fun (x : Path (D × D)) (j : J) => (x j).2) = fun _ _ => e :=
      Subsingleton.elim _ _
    have hk : finiteKernelProduct K J =
        fun _ => (⟨Measure.dirac (fun _ => e), inferInstance⟩ : ProbabilityMeasure (J → D)) :=
      funext fun _ => subsingletonProbability _ _
    rw [he, hk]
    exact @constantConditionalLaw _ _ MeasurableSpace.pi _ P G (fun _ => e)
  · refine Eventually.of_forall fun x j => ?_
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (measurable_groupProjection label)]
    exact subsingletonMeasure _ _

private theorem siteIndependent_of_groupProduct {E : Type} [MeasurableSpace E]
    {F : ℚ → Type} [∀ g, MeasurableSpace (F g)]
    {ν : ProcessLaw E} {b : (g : ℚ) → E → F g} (hb : ∀ g, Measurable (b g))
    {k : Path E → Path (ProbabilityMeasure E)} (h : GroupProduct ν b k) :
    ∀ᵐ x ∂ν.toMeasure, ∀ j, iIndepFun b (k x j).toMeasure := by
  filter_upwards [h.2] with x hx j
  let Q := pathProduct k x
  have hG : Measurable (groups b) := measurable_pi_iff.mpr fun p =>
    (hb p.2).comp (measurable_pi_apply p.1)
  have hi : iIndepFun (fun p (y : (p : ℤ × ℚ) → F p.2) => y p)
      (Q.map (groups b)).toMeasure := by
    rw [hx]
    exact iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hj := ((independent_map_iff Q hG (fun p => measurable_pi_apply p)).mp hi).precomp
    (g := fun g : ℚ => (j, g)) (fun _ _ he => congrArg Prod.snd he)
  have he : (Q.map (fun y => y j)).toMeasure = (k x j).toMeasure :=
    Measure.infinitePi_map_eval (fun i => (k x i).toMeasure) j
  rw [← he]
  exact (independent_map_iff Q (measurable_pi_apply j) hb).mpr hj

private theorem affineGroupsNat.{u} (hP : FixedProblemSpec.fixedPhaseProductValue)
    {A : ℕ → Type u} [∀ i, CommRing (A i)] [∀ i, Algebra ℂ (A i)]
    [∀ i, FiniteDimensional ℂ (A i)]
    (V : (i : ℕ) → ℕ → A i) (hV : ∀ i, IsMultiplicative (V i))
    (r : ℕ → ℕ) (N : ℕ → ℕ+) (hN : IsCutoffSequence (fun t => (N t : ℕ)))
    (L : (i : ℕ) → ℕ → A i →ₗ[ℂ] (Fin (r i) → ℂ))
    (ht : ∀ i, IsTight _ hN (fun t => observe (V i) (L i t)))
    (a : ℕ → AffineForm) (d : ℕ → ℕ+) (δ : (i : ℕ) → Fin (r i) → ℂ)
    (ν : ProcessLaw ((i : ℕ) → Fin (r i) → ℂ))
    (hν : Tendsto (fun t => empiricalLaw
      (fun z i => affineReading (δ i) (observe (V i) (L i t)) (a i) (d i) z) (N t)) atTop (𝓝 ν)) :
    GroupedWitness (fraction ∘ a) ν := by
  have hs : Stationary ν :=
    ShiftLimits.stationary_of_isShiftLimitAlong _ N ν ⟨hN.2, hν⟩
  have hprefix (n : ℕ) : GroupedWitness (fun i : Fin n => fraction (a i))
      (ν.map (PrefixProductSpecs.prefixPath n)) := by
    cases n with
    | zero => exact emptyGroupedWitness _ _
    | succ n =>
      have hp := mapEmpiricalLimit (PrefixProductSpecs.restrictLetter (n + 1))
        (continuous_pi fun i => continuous_apply (i : ℕ)) _ _ ν hν
      exact finiteAffineWitness ApproxB.phaseApproximation hP
        (fun i : Fin (n + 1) => V i) (fun i => hV i) (fun i => r i)
        N hN (fun i => L i) (fun i => ht i) (fun i => a i) (fun i => d i) (fun i => δ i) _ hp
  obtain ⟨k, hk, hi⟩ := GroupDescent.countableDescent (fraction ∘ a) ν hs hprefix
  have hv := KernelRecovery.countableVector ν hs (fun n => by
    obtain ⟨A, mA, hA, ρ, K, hρ, hK, _⟩ := hprefix n
    exact ⟨A, mA, hA, ρ, K, hρ, hK⟩)
  obtain ⟨A, mA, hA, ρ, K, hρ, hK⟩ := hv
  letI := mA
  letI := hA
  let X (x : Path (A × ((i : ℕ) → Fin (r i) → ℂ))) := symbolCoding Prod.snd x
  have hX : Measurable X := measurableCode measurable_snd
  have hm : MeasurePreserving X ρ.toMeasure ν.toMeasure :=
    ⟨hX, congrArg ProbabilityMeasure.toMeasure hρ⟩
  have he := (intrinsicKernel ρ K hK k (hρ.symm ▸ hk.1)).1
  refine ⟨A, mA, hA, ρ, K, hρ, hK, ?_⟩
  filter_upwards [hm.quasiMeasurePreserving.ae
    (siteIndependent_of_groupProduct (measurable_groupProjection (fraction ∘ a)) hi), he]
      with x hx heq j
  rw [congrFun heq j]
  exact hx j

/-- Projection back to the original coordinates retains each group's subtuple. -/
private theorem projectGroups {ι : Type} [Countable ι] {D : ι → Type}
    [∀ i, MeasurableSpace (D i)] [∀ i, StandardBorelSpace (D i)]
    (f : ℕ → ι) (g : ι → ℕ) (hg : ∀ i, f (g i) = i) (lab : ι → ℚ)
    (ν : ProcessLaw ((i : ℕ) → D (f i))) (μ : ProcessLaw ((i : ι) → D i))
    (U : ((i : ℕ) → D (f i)) → ((i : ι) → D i))
    (hU : Measurable U) (hUeval : ∀ y i, U y i = cast (congrArg D (hg i)) (y (g i)))
    (hμ : ν.map (symbolCoding U) = μ)
    (hw : GroupedWitness (lab ∘ f) ν) :
    ∃ l : Path ((i : ι) → D i) → Path (ProbabilityMeasure ((i : ι) → D i)),
      KernelRecoverySpecs.RecoveredKernel μ l ∧ GroupProduct μ (groupProjection lab) l := by
  obtain ⟨A, mA, hA, ρ, K, hρ, hK, hi⟩ := hw
  letI := mA
  letI := hA
  let B := symbolCoding (Prod.fst : A × ((i : ℕ) → D (f i)) → A)
  let X := symbolCoding (Prod.snd : A × ((i : ℕ) → D (f i)) → ((i : ℕ) → D (f i)))
  let Y := symbolCoding U ∘ X
  have hB : Measurable B := measurableCode measurable_fst
  have hX : Measurable X := measurableCode measurable_snd
  have hY : Measurable Y := (measurableCode hU).comp hX
  let M := symbolCoding (fun a : A × ((i : ℕ) → D (f i)) => (a.1, U a.2))
  have hstat : Stationary (ρ.map (fun x => pairPaths (B x) (Y x))) :=
    stationary_map (f := M) hK.1 (measurableCode (measurable_fst.prodMk (hU.comp measurable_snd)))
      (Eventually.of_forall fun _ => rfl)
  have hy : ρ.map Y = μ := by
    rw [← probMap_comp ρ hX (measurableCode hU)]
    change (secondProcessMarginal ρ).map (symbolCoding U) = μ
    rw [hρ, hμ]
  have hprod : RecoveryBridgeSpecs.RealizationProduct ρ.toMeasure B X K := hK.2.2
  have hind : ∀ᵐ x ∂ρ.toMeasure, ∀ j,
      iIndepFun (groupProjection lab) ((K x j).map U).toMeasure := by
    filter_upwards [hi] with x hx j
    apply (independent_map_iff (K x j) hU (measurable_groupProjection lab)).mpr
    let R (v : ℚ) (y : (n : {n : ℕ // (lab ∘ f) n = v}) → D (f n))
        (i : {i : ι // lab i = v}) : D i :=
      cast (congrArg D (hg i)) (y ⟨g i, (congrArg lab (hg i)).trans i.2⟩)
    have hR (v : ℚ) : Measurable (R v) := by
      apply measurable_pi_iff.mpr
      intro i
      have hm {a b : ι} (h : a = b) : Measurable (cast (congrArg D h) : D a → D b) := by
        subst b
        exact measurable_id
      exact (hm (hg i)).comp (measurable_pi_apply _)
    have he (v : ℚ) : R v ∘ groupProjection (lab ∘ f) v = groupProjection lab v ∘ U := by
      funext y i
      exact (hUeval y i).symm
    simpa only [he] using (hx j).comp R hR
  rw [← hy]
  obtain ⟨l, hl, _, hp⟩ := GroupDescent.descent ρ B Y (groupProjection lab)
    (fun x j => (K x j).map U) hB hY (measurable_groupProjection lab) hstat hK.2.1
    (mapProduct hU hprod) hind
  exact ⟨l, hl, hp⟩

theorem affineGroups.{u} : affineGroupsStatement.{u} := by
  intro hP ι _ A _ _ _ V hV r N hN L ht a d δ ν hν
  obtain ⟨φ, hφ, hNφ, hlim⟩ := hν
  let Q := N ∘ φ
  have hQ : IsCutoffSequence (fun t => (Q t : ℕ)) := ⟨fun t => (Q t).pos, hNφ⟩
  have ht' (i : ι) : IsTight _ hQ (fun t => observe (V i) (L i (φ t))) := by
    intro ε hε
    obtain ⟨K, hK⟩ := ht i ε hε
    exact ⟨K, fun t => hK (φ t)⟩
  let E (i : ι) := Fin (r i) → ℂ
  let F (t : ℕ) (z : ℤ) (i : ι) := affineReading (δ i) (observe (V i) (L i (φ t))) (a i) (d i) z
  have hlim' : Tendsto (fun t => empiricalLaw (F t) (Q t)) atTop (𝓝 ν) := hlim
  by_cases hι : Nonempty ι
  · letI := hι
    obtain ⟨f, hf⟩ := exists_surjective_nat ι
    let g (i : ι) := (hf i).choose
    have hg (i : ι) : f (g i) = i := (hf i).choose_spec
    let B (x : (i : ι) → E i) (n : ℕ) := x (f n)
    let U (y : (n : ℕ) → E (f n)) (i : ι) : E i :=
      cast (congrArg E (hg i)) (y (g i))
    have hB : Continuous B := continuous_pi fun n => continuous_apply (f n)
    have hU : Measurable U := by
      refine measurable_pi_iff.mpr fun i => ?_
      have hm {a b : ι} (h : a = b) : Measurable (cast (congrArg E h) : E a → E b) := by
        subst b
        exact measurable_id
      exact (hm (hg i)).comp (measurable_pi_apply (g i))
    have he : symbolCoding U ∘ symbolCoding B = (id : Path ((i : ι) → E i) → _) := by
      have hh (v : (i : ι) → E i) {i j : ι} (h : i = j) :
          cast (congrArg E h) (v i) = v j := by subst j; rfl
      funext x j i
      exact hh (x j) (hg i)
    have hμ : (ν.map (symbolCoding B)).map (symbolCoding U) = ν := by
      rw [probMap_comp _ (measurableCode hB.measurable) (measurableCode hU), he]
      exact ProbabilityMeasure.toMeasure_injective Measure.map_id
    have hp := mapEmpiricalLimit B hB F Q ν hlim'
    have hw := affineGroupsNat hP (fun n => V (f n)) (fun n => hV (f n))
      (r ∘ f) Q hQ (fun n t => L (f n) (φ t)) (fun n => ht' (f n))
      (a ∘ f) (d ∘ f) (fun n => δ (f n)) _ hp
    exact projectGroups f g hg (fraction ∘ a) _ ν U hU (fun _ _ => rfl) hμ hw
  · haveI : IsEmpty ι := not_nonempty_iff.mp hι
    obtain ⟨A₀, mA₀, hA₀, ρ, K, hρ, hK, hi⟩ := emptyGroupedWitness (fraction ∘ a) ν
    letI := mA₀
    letI := hA₀
    obtain ⟨k, hk, _⟩ := KernelRecovery.recovery.{0,0,0} ν ⟨A₀, mA₀, hA₀, ρ, K, hρ, hK⟩
    refine ⟨k, hk, groupProduct_of_site ν _ (measurable_groupProjection _) hk ?_⟩
    refine Eventually.of_forall fun x j => ?_
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (measurable_groupProjection (fraction ∘ a))]
    exact subsingletonMeasure _ _

end ArithmeticShiftLaws.AffineGroups
