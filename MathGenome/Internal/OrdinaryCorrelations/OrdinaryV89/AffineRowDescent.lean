import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRowDescent
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePrediction
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineMarked
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineShort
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApLp
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal

namespace OrdinaryV89.AffineRowDescent

open AffineRecords AffineModelSpec AffineFieldsSpec CodingModelSpec AffinePredictionSpec
open AffineRowDescentSpec
open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec

open private residueCount from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineMarked
open private norm_conjugateAt from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeCs
open private shiftAt_add shiftAt_val prefix_shift prefix_ac from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace
open private shifted_reading shifted_gowers_integrable from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineShort

noncomputable section

private theorem smallPrimeBounds {B : ℕ} {P : ℕ+} {r : Nat.Primes}
    (hB : AdmissibleB B) (hr : r ∈ smallPrimes B P) :
    r.val ≤ P.val ∧ P.val < B * r.val ∧ B * r.val ≤ 2 * P.val := by
  have h := (AffinePrediction.memSmallPrimes B P r (by have := hB.1; omega)).mp hr
  have hn := Nat.mul_le_mul_right r.val (show 2 ≤ B by have := hB.1; omega)
  exact ⟨by omega, h⟩

theorem rowBounds : rowBoundsStatement := by
  intro B P r hB hr α
  obtain ⟨hrP, h₁, h₂⟩ := smallPrimeBounds hB hr
  let n := rowLength P ⟨r.val, r.property.pos⟩ α
  obtain ⟨hn, _, hnext, hrow⟩ := residueCount P.val r.val r.property.pos hrP α
  change 0 < n at hn
  change (P.val : ℤ) ≤ α.val + (r.val : ℤ) * n at hnext
  change ∀ i : ℤ, (0 ≤ (α.val : ℤ) + (r.val : ℤ) * i ∧
    (α.val : ℤ) + (r.val : ℤ) * i < P.val) ↔ (0 ≤ i ∧ i < (n : ℤ)) at hrow
  have hlast := ((hrow ((n : ℤ) - 1)).2 (by omega)).2
  have ha : (α.val : ℤ) < r.val := by exact_mod_cast α.isLt
  have hb : (B : ℤ) * r.val ≤ 2 * P.val := by exact_mod_cast h₂
  have hc : (P.val : ℤ) < (B : ℤ) * r.val := by exact_mod_cast h₁
  have hp : 0 < (r.val : ℤ) := by exact_mod_cast r.property.pos
  have hl : (B : ℤ) ≤ 2 * (n + 1 : ℤ) := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hb, hnext, ha]
  have hu : (n : ℤ) - 1 ≤ (B : ℤ) := by
    apply le_of_mul_le_mul_right _ hp
    have : 0 ≤ (α.val : ℤ) := by positivity
    linarith only [hlast, hc, this]
  change (B : ℝ) / 2 - 1 ≤ (n : ℝ) ∧ n ≤ B + 1
  constructor
  · have hx : (B : ℝ) ≤ 2 * ((n : ℝ) + 1) := by exact_mod_cast hl
    linarith
  · omega

private theorem divides_iff_mod (r : ℕ+) (z : ProfiniteInt) (a : ℕ) (i : ℤ) :
    letI : NeZero r.val := ⟨r.property.ne'⟩
    ProfiniteInt.Divides r.val (z + (a : ProfiniteInt) + (i : ProfiniteInt)) ↔
    i % (r.val : ℤ) = ((rowPhase r z a).val : ℤ) := by
  let _ : NeZero r.val := ⟨r.property.ne'⟩
  change ProfiniteInt.residue r.val ((z + (a : ProfiniteInt)) + (i : ProfiniteInt)) = 0 ↔ _
  rw [map_add, map_intCast, add_comm, add_eq_zero_iff_eq_neg]
  let w := -ProfiniteInt.residue r.val (z + (a : ProfiniteInt))
  change (i : ZMod r.val) = w ↔ i % (r.val : ℤ) = (w.val : ℤ)
  conv_lhs => rw [← ZMod.natCast_zmod_val w, ← Int.cast_natCast]
  rw [ZMod.intCast_eq_intCast_iff' i (w.val : ℤ) r.val]
  rw [Int.emod_eq_of_lt (a := (w.val : ℤ)) (by positivity) (by exact_mod_cast ZMod.val_lt w)]

theorem markedBound : markedBoundStatement := by
  intro k hk
  obtain ⟨C, hC, bound⟩ := AffineMarked.norm_markedCornerMean_le k hk
  refine ⟨C, hC, ?_⟩
  intro v A j P r hr a y hz G hG
  classical
  let α := rowPhase r (A.prefixModel.z y) a
  let f : CubeVertex k → IntegerSequence := fun ω i =>
    if ω = ∅ then shiftedProjectedReading A j ((a : ℤ) + i) y else conjugateAt ω (G i)
  have hf : ∀ ω i, 0 ≤ i → i < (P.val : ℤ) → ‖f ω i‖ ≤ 1 := by
    intro ω i hi hip
    by_cases hω : ω = ∅
    · simpa [f, hω] using hz i hi hip
    · simpa only [f, ite_eq_right hω, norm_conjugateAt] using hG i hi hip
  convert bound P.val r.val r.property hr α f hf using 1
  · unfold markedMean
    congr 2
    apply Finset.sum_congr rfl
    intro c _
    rw [divides_iff_mod]
    congr 2
    apply Finset.prod_congr rfl
    intro ω _
    by_cases hω : ω = ∅
    · subst ω
      simp [f, position]
    · simp [f, hω]
  · simp [rowNorm, rowLength, α, f, add_assoc]

private theorem shift_z {k : ℕ} {v : Factors k} (A : Model v) (i : ℤ) (y : PositiveRecord k) :
    A.prefixModel.z (shiftAt A i y) = A.prefixModel.z y + (i : ProfiniteInt) := by
  simp [A.residue_eq, shiftAt_val, shiftBy]

private theorem shift_dilate {k : ℕ} {v : Factors k} (A : Model v)
    (r : ℕ+) (i : ℤ) (x : PositiveRecord k) :
    shiftAt A ((r.val : ℤ) * i) (A.prefixModel.D r x) =
      A.prefixModel.D r (shiftAt A i x) := by
  apply Subtype.ext
  rw [shiftAt_val, A.dilate_eq, A.dilate_eq, shiftAt_val]
  refine Prod.ext ?_ ?_
  · rfl
  apply Prod.ext
  · simp only [shiftBy, dilate, Int.cast_mul, Int.cast_natCast]
    ring
  · refine Prod.ext rfl ?_
    funext j a b
    simp only [shiftBy, dilate, PNat.mul_coe, Nat.cast_mul]
    ring_nf

private theorem phase_fiber {k : ℕ} {v : Factors k} (A : Model v)
    (r : ℕ+) (a : ℕ) (α : Fin r.val) :
    {y | rowPhase r (A.prefixModel.z y) a = α} =
      shiftAt A ((a : ℤ) + α.val) ⁻¹' A.prefixModel.toPrefixData.phase r := by
  ext y
  let _ : NeZero r.val := ⟨r.property.ne'⟩
  change rowPhase r (A.prefixModel.z y) a = α ↔
    ProfiniteInt.Divides r.val (A.prefixModel.z (shiftAt A _ y))
  rw [shift_z]
  push_cast
  rw [← add_assoc]
  change _ ↔ ProfiniteInt.Divides r.val (A.prefixModel.z y + (a : ProfiniteInt) +
    (((α.val : ℤ)) : ProfiniteInt))
  rw [divides_iff_mod]
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast α.isLt)]
  exact ⟨fun h => by rw [h], fun h => Fin.ext (by exact_mod_cast h.symm)⟩

theorem conditionalPhaseLaw : conditionalPhaseLawStatement := by
  intro k v A P r a α
  let l : ℤ := (a : ℤ) + α.val
  let μ := A.prefixModel.M (cutoff P)
  let E := A.prefixModel.toPrefixData.phase r
  have hmE : MeasurableSet E := CodingModel.measurable_phase _ _
  have hscale : scaleCutoff r (dividedCutoff P r) = cutoff P := by
    apply Subtype.ext
    change (r.val : ℝ) * ((P.val : ℝ) / (2 * r.val)) = (P.val : ℝ) / 2
    field_simp
  have hp := prefix_shift A (cutoff P) (-l)
  have hpre : shiftAt A (-l) ⁻¹' (shiftAt A l ⁻¹' E) = E := by
    ext y
    change shiftAt A l (shiftAt A (-l) y) ∈ E ↔ y ∈ E
    rw [shiftAt_add, add_neg_cancel]
    simp [shiftAt]
  rw [phase_fiber]
  change Measure.map (shiftAt A (-l) ∘ A.prefixModel.D r) _ =
    cond μ (shiftAt A l ⁻¹' E)
  rw [← Measure.map_map hp.measurable (A.prefixModel.measurable_D r),
    A.prefixModel.dilation_law, hscale]
  change Measure.map (shiftAt A (-l)) (cond μ E) = cond μ (shiftAt A l ⁻¹' E)
  have hm := (prefix_shift A (cutoff P) l).measurable hmE
  have hmap := Measure.restrict_map (μ := μ) hp.measurable hm
  have hmass := Measure.map_apply (μ := μ) hp.measurable hm
  have hμ : Measure.map (shiftAt A (-l)) μ = μ := hp.map_eq
  rw [hμ, hpre] at hmap hmass
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul, ← hmap, hmass]
  exact hp.measurable.aemeasurable

/-- Transport in the inverse direction, using the model's inverse on the divisible class. -/
theorem inverseConditionalPhaseLaw {k : ℕ} {v : Factors k} (A : Model v)
    (P r : ℕ+) (a : ℕ) (α : Fin r.val) :
    Measure.map (fun y => CodingRawSpec.inverse A.prefixModel.toPrefixData r
      (A.prefixModel.dilationInverse r) (shiftAt A ((a : ℤ) + α.val) y))
      (cond (A.prefixModel.M (cutoff P)) {y | rowPhase r (A.prefixModel.z y) a = α}) =
      A.prefixModel.M (dividedCutoff P r) := by
  classical
  let l : ℤ := (a : ℤ) + α.val
  let R := A.prefixModel.dilationInverse r
  let I := CodingRawSpec.inverse A.prefixModel.toPrefixData r R
  let f := shiftAt A (-l) ∘ A.prefixModel.D r
  let μ := A.prefixModel.M (dividedCutoff P r)
  have hmI : Measurable I := by
    unfold I CodingRawSpec.inverse
    exact R.measurable_R.dite measurable_subtype_coe (CodingModel.measurable_phase _ _)
  have hS (i : ℤ) := (prefix_shift A (cutoff P) i).measurable
  have hf : Measurable f := (hS (-l)).comp (A.prefixModel.measurable_D r)
  rw [← conditionalPhaseLaw A P r a α]
  change Measure.map (I ∘ shiftAt A l) (Measure.map f μ) = μ
  rw [Measure.map_map (hmI.comp (hS l)) hf]
  have heq : (I ∘ shiftAt A l) ∘ f =ᵐ[μ] id := by
    filter_upwards [(CodingModel.prefix_absolutelyContinuous A.prefixModel.toPrefixData
      (dividedCutoff P r)).ae_le R.left_inverse] with x hx
    obtain ⟨hx, he⟩ := hx
    change I (shiftAt A l (shiftAt A (-l) (A.prefixModel.D r x))) = x
    rw [shiftAt_add, add_neg_cancel]
    have hzero : shiftAt A 0 (A.prefixModel.D r x) = A.prefixModel.D r x := by
      simp [shiftAt]
    rw [hzero]
    simpa only [I, CodingRawSpec.inverse, dite_eq_left hx] using he
  rw [Measure.map_congr heq, Measure.map_id]

theorem conditionalRow : conditionalRowStatement := by
  intro k v A j P r a α
  have hinv := (AffineReference.projectedReading_properties A j).2.2 r
  refine ae_all_iff.mpr fun i => ?_
  have he := (AffineReference.shift_nonsingular A i).quasiMeasurePreserving.ae hinv
  filter_upwards [(prefix_ac A (dividedCutoff P r)).ae_le he] with x hx
  change projectedReading A j (shiftAt A _ (shiftAt A _ (A.prefixModel.D r x))) =
    projectedReading A j (shiftAt A i x)
  rw [shiftAt_add, show (a : ℤ) + α.val + (r.val : ℤ) * i + -((a : ℤ) + α.val) =
    (r.val : ℤ) * i by ring, shift_dilate]
  exact hx


private theorem measurable_phase {k : ℕ} {v : Factors k} (A : Model v)
    (r : ℕ+) (a : ℕ) : Measurable (fun y => rowPhase r (A.prefixModel.z y) a) := by
  let _ : NeZero r.val := ⟨r.property.ne'⟩
  refine (measurable_of_finite (fun w : ZMod r.val => (⟨(-w).val, ZMod.val_lt _⟩ : Fin r.val))).comp ?_
  exact (ProfiniteInt.continuous_residue r.val).measurable.comp
    (A.prefixModel.measurable_z.add_const _)

private theorem prefix_domination {k : ℕ} {v : Factors k} (A : Model v)
    (P : ℕ+) (B : ℕ) (r : Nat.Primes) (hB : AdmissibleB B) (hr : r ∈ smallPrimes B P) :
    let T : Cutoff := ⟨B, Nat.cast_pos.mpr (by have := hB.1; omega)⟩
    A.prefixModel.M (dividedCutoff P ⟨r.val, r.property.pos⟩) ≤ (4 : ℝ≥0∞) • A.prefixModel.M T := by
  obtain ⟨_, h₁, h₂⟩ := smallPrimeBounds hB hr
  let t := dividedCutoff P ⟨r.val, r.property.pos⟩
  let T : Cutoff := ⟨B, Nat.cast_pos.mpr (by have := hB.1; omega)⟩
  change A.prefixModel.M t ≤ (4 : ℝ≥0∞) • A.prefixModel.M T
  have h₁' : (P.val : ℝ) ≤ (B : ℝ) * r.val := by exact_mod_cast h₁.le
  have h₂' : (B : ℝ) * r.val ≤ 2 * P.val := by exact_mod_cast h₂
  have hpos : 0 < (r.val : ℝ) := by exact_mod_cast r.property.pos
  have ht : t.val ≤ T.val := by
    change (P.val : ℝ) / (2 * r.val) ≤ B
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [h₁', mul_nonneg T.property.le hpos.le]
  have hr' : T.val / t.val ≤ 4 := by
    apply (div_le_iff₀ t.property).2
    change (B : ℝ) ≤ 4 * ((P.val : ℝ) / (2 * r.val))
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith only [h₂']
  rw [CodingRaw.prefixDensity A.prefixModel.toPrefixData t T ht]
  change ENNReal.ofReal (T.val / t.val) • _ ≤ (4 : ℝ≥0∞) • _
  have hcoef : ENNReal.ofReal (T.val / t.val) ≤ (4 : ℝ≥0∞) := by
    exact (ENNReal.ofReal_le_ofReal hr').trans_eq (by norm_num)
  apply Measure.le_iff'.2
  intro E
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul' hcoef (Measure.restrict_le_self E)

private theorem gowers_measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s n : ℕ} {f : Ω → IntegerSequence} (hf : ∀ i, AEMeasurable (fun x => f x i) μ) :
    AEMeasurable (fun x => blockGowers s n (f x)) μ := by
  classical
  unfold blockGowers intervalGowers intervalCubeMean
  apply (Real.continuous_rpow_const).measurable.comp_aemeasurable
  apply Complex.continuous_re.measurable.comp_aemeasurable
  -- The cube mean is a finite sum of fixed-coordinate products.
  unfold LocalUniformity.finiteAverage
  apply AEMeasurable.const_smul
  apply Finset.aemeasurable_fun_sum
  intro c _
  unfold cornerProduct
  apply Finset.aemeasurable_fun_prod
  intro ω _
  unfold conjugateAt
  split
  · exact hf _
  · exact Complex.continuous_conj.measurable.comp_aemeasurable (hf _)

private theorem integrable_gowers_power {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {s n d : ℕ} (hs : 0 < s)
    {f : Ω → IntegerSequence} (hm : ∀ i, AEMeasurable (fun x => f x i) μ)
    (hb : ∀ᵐ x ∂μ, ∀ i, ‖f x i‖ ≤ 1) :
    Integrable (fun x => blockGowers s n (f x) ^ d) μ := by
  refine Integrable.of_bound ((gowers_measurable hm).pow_const d).aestronglyMeasurable 1 ?_
  filter_upwards [hb] with x hx
  have h := AffineCubeCs.intervalGowers_bounds (blockInterval n) (f x) hs (fun i _ => hx i)
  simpa [blockGowers, abs_of_nonneg h.1] using
    (pow_le_one₀ h.1 h.2 (n := d))

private theorem projected_properties {k : ℕ} {v : Factors k}
    (A : Model v) (j : Fin k) (t : Cutoff) :
    (∀ i, AEMeasurable (shiftedProjectedReading A j i) (A.prefixModel.M t)) ∧
    (∀ᵐ y ∂A.prefixModel.M t, ∀ i, ‖shiftedProjectedReading A j i y‖ ≤ 1) := by
  exact shifted_reading A t
    ((AffineReference.projectedReading_properties A j).1.mono
      (AffineReference.testField_le_dilationInvariant A) le_rfl)
    (AffineReference.projectedReading_properties A j).2.1

private theorem row_integrable {k : ℕ} {v : Factors k} (A : Model v) (j : Fin k)
    (hk : 0 < k) (P r : ℕ+) (a : ℕ) :
    Integrable (rowNorm A j P r a) (A.prefixModel.M (cutoff P)) := by
  classical
  let μ := A.prefixModel.M (cutoff P)
  let _ := A.prefixModel.probability (cutoff P)
  obtain ⟨hm, hb⟩ := projected_properties A j (cutoff P)
  refine Integrable.of_bound ?_ 1 ?_
  · let F := fun (α : Fin r.val) (y : PositiveRecord k) =>
      blockGowers k (rowLength P r α) (fun i =>
        shiftedProjectedReading A j ((a : ℤ) + α.val + (r.val : ℤ) * i) y)
    have hF : ∀ α, AEMeasurable (F α) μ := fun α =>
      gowers_measurable (fun i => hm ((a : ℤ) + α.val + (r.val : ℤ) * i))
    have hf : rowNorm A j P r a = fun y =>
        ∑ α : Fin r.val, if rowPhase r (A.prefixModel.z y) a = α then F α y else 0 := by
      funext y
      rw [Finset.sum_eq_single (rowPhase r (A.prefixModel.z y) a)]
      · simp [rowNorm, F]
      · intro α _ h
        simp [Ne.symm h]
      · simp
    rw [hf]
    apply AEMeasurable.aestronglyMeasurable
    apply Finset.aemeasurable_fun_sum
    intro α _
    refine ((hF α).indicator (measurable_phase A r a (measurableSet_singleton α))).congr ?_
    apply ae_of_all
    intro y
    by_cases h : rowPhase r (A.prefixModel.z y) a = α <;>
      simp [Set.indicator, h]
  · filter_upwards [hb] with y hy
    have h := AffineCubeCs.intervalGowers_bounds
      (blockInterval (rowLength P r (rowPhase r (A.prefixModel.z y) a))) _ hk
      (fun i _ => hy ((a : ℤ) + (rowPhase r (A.prefixModel.z y) a).val + (r.val : ℤ) * i))
    simpa [rowNorm, blockGowers, abs_of_nonneg h.1] using h.2

private theorem integral_conditional_row {k : ℕ} {v : Factors k} (A : Model v) (j : Fin k)
    (hk : 0 < k) (P r : ℕ+) (a : ℕ) (α : Fin r.val) :
    (∫ y, rowNorm A j P r a y
      ∂cond (A.prefixModel.M (cutoff P)) {y | rowPhase r (A.prefixModel.z y) a = α}) =
    ∫ x, blockGowers k (rowLength P r α) (fun i => shiftedProjectedReading A j i x)
      ∂A.prefixModel.M (dividedCutoff P r) := by
  let μ := A.prefixModel.M (cutoff P)
  let E := {y | rowPhase r (A.prefixModel.z y) a = α}
  let f := fun x => shiftAt A (-((a : ℤ) + α.val)) (A.prefixModel.D r x)
  have hp : MeasurePreserving f (A.prefixModel.M (dividedCutoff P r)) (cond μ E) :=
    ⟨(prefix_shift A (cutoff P) _).measurable.comp (A.prefixModel.measurable_D r),
      conditionalPhaseLaw A P r a α⟩
  have hac : cond μ E ≪ μ := (Measure.AbsolutelyContinuous.rfl.smul_left _).trans
    (Measure.restrict_le_self.absolutelyContinuous)
  have hi := (row_integrable A j hk P r a).aestronglyMeasurable.mono_ac hac
  change (∫ y, rowNorm A j P r a y ∂cond μ E) = _
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hi)]
  have hphase : ∀ᵐ x ∂A.prefixModel.M (dividedCutoff P r), f x ∈ E :=
    hp.quasiMeasurePreserving.ae (ae_cond_mem (measurable_phase A r a (measurableSet_singleton α)))
  apply integral_congr_ae
  filter_upwards [hphase, conditionalRow A j P r a α] with x hx hrow
  change rowPhase r (A.prefixModel.z (f x)) a = α at hx
  simp only [rowNorm, hx]
  exact congrArg (blockGowers k (rowLength P r α)) (funext hrow)

private theorem average_of_conditional_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ℕ}
    {phase : Ω → Fin r} (hp : Measurable phase) {f : Ω → ℝ} (hf : Integrable f μ)
    {L : ℝ} (h : ∀ α, (∫ y, f y ∂cond μ (phase ⁻¹' {α})) ≤ L) :
    (∫ y, f y ∂μ) ≤ L := by
  classical
  have hμ := sum_meas_smul_cond_fiber hp μ
  have hi (α : Fin r) :
      Integrable f (μ (phase ⁻¹' {α}) • cond μ (phase ⁻¹' {α})) := by
    apply hf.mono_measure
    calc
      _ ≤ ∑ i : Fin r, μ (phase ⁻¹' {i}) • cond μ (phase ⁻¹' {i}) :=
        Finset.single_le_sum (fun i _ => bot_le (a := μ (phase ⁻¹' {i}) •
          cond μ (phase ⁻¹' {i}))) (Finset.mem_univ α)
      _ = μ := hμ
  have hw : ∑ α : Fin r, (μ (phase ⁻¹' {α})).toReal = 1 := by
    have hu : (⋃ α ∈ (Finset.univ : Finset (Fin r)), phase ⁻¹' ({α} : Set (Fin r))) = univ := by
      ext y
      simp
    have hd : (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
        (fun α => phase ⁻¹' ({α} : Set (Fin r))) := by
      intro i _ j _ hij
      exact (disjoint_singleton.mpr hij).preimage phase
    rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),
      ← measure_biUnion_finset hd (fun i _ => hp (measurableSet_singleton i)), hu, measure_univ]
    simp
  calc
    _ = ∑ α : Fin r, (μ (phase ⁻¹' {α})).toReal * (∫ y, f y ∂cond μ (phase ⁻¹' {α})) := by
      conv_lhs => rw [← hμ]
      rw [integral_finsetSum_measure (fun i _ => hi i)]
      simp only [integral_smul_measure, smul_eq_mul]
    _ ≤ ∑ α : Fin r, (μ (phase ⁻¹' {α})).toReal * L :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) ENNReal.toReal_nonneg
    _ = L := by rw [← Finset.sum_mul, hw, one_mul]


private theorem power_mean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → ℝ} {d : ℕ} (hd : 0 < d)
    (h₀ : ∀ᵐ x ∂μ, 0 ≤ F x) (hi : Integrable F μ)
    (hip : Integrable (fun x => F x ^ d) μ) {U : ℝ} (hU : 0 ≤ U)
    (h : (∫ x, F x ^ d ∂μ) ≤ U) :
    (∫ x, F x ∂μ) ≤ U ^ ((d : ℝ)⁻¹) := by
  obtain ⟨hn, hj⟩ := ApLp.jensen (convexOn_pow (𝕜 := ℝ) d) h₀ hi hip
  apply (Real.le_rpow_inv_iff_of_pos hn hU (Nat.cast_pos.mpr hd)).2
  rw [Real.rpow_natCast]
  exact hj.trans h

private theorem marked_measurable {k : ℕ} {v : Factors k} (A : Model v) (j : Fin k)
    {Aux : Type} [MeasurableSpace Aux] (ν : Measure Aux) [IsProbabilityMeasure ν]
    (P r : ℕ+) (a : ℕ) {G : Sample k Aux → IntegerSequence}
    (hG : ∀ i, AEMeasurable (fun x => G x i) (law A P ν)) :
    AEMeasurable (fun x => markedMean A j P r a x.1 (G x)) (law A P ν) := by
  classical
  let _ := A.prefixModel.probability (cutoff P)
  have hfst : MeasurePreserving Prod.fst (law A P ν) (A.prefixModel.M (cutoff P)) :=
    measurePreserving_fst
  unfold markedMean
  apply AEMeasurable.div _ aemeasurable_const
  apply Finset.aemeasurable_fun_sum
  intro c _
  refine AEMeasurable.indicator ?_ ?_
  · apply AEMeasurable.const_mul
    apply Finset.aemeasurable_fun_prod
    intro ω _
    by_cases hω : ω = ∅
    · have hh := ((projected_properties A j (cutoff P)).1 ((a : ℤ) + c.1)).comp_quasiMeasurePreserving
          hfst.quasiMeasurePreserving
      exact hh.congr (ae_of_all _ fun x => by simp [hω])
    · simp only [hω, ite_false, conjugateAt]
      split
      · exact hG _
      · exact Complex.continuous_conj.measurable.comp_aemeasurable (hG _)
  · let _ : NeZero r.val := ⟨r.property.ne'⟩
    change MeasurableSet ((fun x : Sample k Aux =>
      ProfiniteInt.residue r.val (A.prefixModel.z x.1 + (a : ProfiniteInt) + (c.1 : ProfiniteInt)))
      ⁻¹' {0})
    exact ((ProfiniteInt.continuous_residue r.val).measurable.comp
      (((A.prefixModel.measurable_z.comp measurable_fst).add_const _).add_const _))
      (measurableSet_singleton _)

theorem expectedMarkedBound : expectedMarkedBoundStatement := by
  intro k
  let s := k + 2
  have hs : 2 ≤ s := by omega
  obtain ⟨C, hC, hmarked⟩ := markedBound s hs
  obtain ⟨D, hD, hshort⟩ := AffineShort.short_windows s hs
  refine ⟨C * D ^ ((2 ^ s : ℝ)⁻¹), 4, mul_pos hC (Real.rpow_pos_of_pos hD _), by norm_num, ?_⟩
  intro v A Aux _ ν _ B P J r b hB hr m hm hmB G hGm hGb
  let r' : ℕ+ := ⟨r.val, r.property.pos⟩
  let a := b.val * P.val
  let T : Cutoff := ⟨B, Nat.cast_pos.mpr (by have := hB.1; omega)⟩
  let t := dividedCutoff P r'
  let X : PositiveRecord s → ℝ := fun y =>
    blockGowers s m (fun i => centralReading 0 (shiftAt A i y).val)
  let L : ℝ := 4 * (∫ y, X y ∂A.prefixModel.M T) + 4 * (m : ℝ) / B
  have hs₀ : 0 < s := by omega
  let _ := A.prefixModel.probability T
  obtain ⟨hXm, hXb⟩ := shifted_reading A T
    (AffineReference.centralReading_invariant A (0 : Fin s)).1
    ((AffineReference.centralReading_invariant A (0 : Fin s)).2.mono fun _ hx => hx.le)
  have hXi : Integrable X (A.prefixModel.M T) := by
    simpa [X] using shifted_gowers_integrable A T (0 : Fin s) hs₀ hXm hXb (m := m) 0
  have hX₀ : 0 ≤ᵐ[A.prefixModel.M T] X := by
    filter_upwards [hXb] with y hy
    exact (AffineCubeCs.intervalGowers_bounds (blockInterval m) _ hs₀ (fun i _ => hy i)).1
  have hdom := prefix_domination A P B r hB hr
  change A.prefixModel.M t ≤ (4 : ℝ≥0∞) • A.prefixModel.M T at hdom
  have hXdom : (∫ y, X y ∂A.prefixModel.M t) ≤ 4 * (∫ y, X y ∂A.prefixModel.M T) := by
    have hi := integral_mono_measure hdom (Measure.ae_smul_measure hX₀ _)
      (hXi.smul_measure (by norm_num : (4 : ℝ≥0∞) ≠ ∞))
    simpa [integral_smul_measure, smul_eq_mul] using hi
  have hL : 0 ≤ L := by
    dsimp [L]
    exact add_nonneg (mul_nonneg (by norm_num) (integral_nonneg_of_ae hX₀)) (by positivity)
  have hconditional (α : Fin r'.val) :
      (∫ y, rowNorm A 0 P r' a y
        ∂cond (A.prefixModel.M (cutoff P)) {y | rowPhase r' (A.prefixModel.z y) a = α}) ≤
        (D * L) ^ ((2 ^ s : ℝ)⁻¹) := by
    rw [integral_conditional_row A 0 hs₀ P r' a α]
    let n := rowLength P r' α
    let F : PositiveRecord s → ℝ := fun y =>
      blockGowers s n (fun i => shiftedProjectedReading A 0 i y)
    have hrow := (rowBounds B P r hB hr α).1
    change (B : ℝ) / 2 - 1 ≤ (n : ℝ) at hrow
    have hB₀ : 64 ≤ B := hB.1
    have hB' : (64 : ℝ) ≤ B := by exact_mod_cast hB₀
    have hquarter : (B : ℝ) ≤ 4 * (n : ℝ) := by linarith
    have hmB' : (4 : ℝ) * m ≤ B := by exact_mod_cast hmB
    have hmn : m ≤ n := by exact_mod_cast (show (m : ℝ) ≤ (n : ℝ) by linarith)
    have herr : (m : ℝ) / n ≤ 4 * (m : ℝ) / B := by
      have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (hm.trans_le hmn)
      have hBp : 0 < (B : ℝ) := by linarith
      apply (div_le_div_iff₀ hn hBp).2
      nlinarith only [mul_le_mul_of_nonneg_left hquarter (Nat.cast_nonneg m)]
    let _ := A.prefixModel.probability t
    obtain ⟨hFm, hFb⟩ := projected_properties A (0 : Fin s) t
    have hF₀ : ∀ᵐ y ∂A.prefixModel.M t, 0 ≤ F y := by
      filter_upwards [hFb] with y hy
      exact (AffineCubeCs.intervalGowers_bounds (blockInterval n) _ hs₀ (fun i _ => hy i)).1
    have hFi : Integrable F (A.prefixModel.M t) := by
      simpa only [pow_one] using integrable_gowers_power (n := n) (d := 1) hs₀ hFm hFb
    have hFip := integrable_gowers_power (n := n) (d := 2 ^ s) hs₀ hFm hFb
    have hp : (∫ y, F y ^ (2 ^ s : ℕ) ∂A.prefixModel.M t) ≤ D * L :=
      (hshort A t m n hm hmn).trans (mul_le_mul_of_nonneg_left (add_le_add hXdom herr) hD.le)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      power_mean (by positivity : 0 < (2 ^ s : ℕ)) hF₀ hFi hFip (mul_nonneg hD.le hL) hp
  let μ := A.prefixModel.M (cutoff P)
  let _ := A.prefixModel.probability (cutoff P)
  have hrowi := row_integrable A (0 : Fin s) hs₀ P r' a
  have hrowmean := average_of_conditional_bounds (measurable_phase A r' a) hrowi hconditional
  have hfst : MeasurePreserving Prod.fst (law A P ν) μ := measurePreserving_fst
  let H : Sample s Aux → ℝ := fun x => ‖markedMean A 0 P r' a x.1 (G x)‖
  have hz := hfst.quasiMeasurePreserving.ae (projected_properties A (0 : Fin s) (cutoff P)).2
  have hbdd : ∀ᵐ x ∂law A P ν, H x ≤ C * rowNorm A 0 P r' a x.1 := by
    filter_upwards [hz, hGb] with x hx hGx
    exact hmarked A 0 P r' (smallPrimeBounds hB hr).1 a x.1
      (fun i _ _ => hx ((a : ℤ) + i)) (G x) hGx
  have hrowmap : Integrable (rowNorm A 0 P r' a) (Measure.map Prod.fst (law A P ν)) :=
    hfst.map_eq.symm ▸ hrowi
  have hhi := (hrowmap.comp_measurable hfst.measurable).const_mul C
  have hHi : Integrable H (law A P ν) :=
    hhi.mono' (marked_measurable A 0 ν P r' a hGm).norm.aestronglyMeasurable
      (hbdd.mono fun x hx => by simpa [abs_of_nonneg (norm_nonneg _), H] using hx)
  change (∫ x, H x ∂law A P ν) ≤ (C * D ^ ((2 ^ s : ℝ)⁻¹)) * L ^ ((2 ^ s : ℝ)⁻¹)
  calc
    _ ≤ ∫ x, C * rowNorm A 0 P r' a x.1 ∂law A P ν := integral_mono_ae hHi hhi hbdd
    _ = C * ∫ y, rowNorm A 0 P r' a y ∂μ := by
      rw [integral_const_mul, ← integral_map hfst.measurable.aemeasurable
        (hfst.map_eq.symm ▸ hrowi.aestronglyMeasurable), hfst.map_eq]
    _ ≤ C * (D * L) ^ ((2 ^ s : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hrowmean hC.le
    _ = _ := by rw [Real.mul_rpow hD.le hL, mul_assoc]

end
end OrdinaryV89.AffineRowDescent
