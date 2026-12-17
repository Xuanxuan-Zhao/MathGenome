import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayLimitTests
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayProjection
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayModel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.CubeFacts
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineActions
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BoundedContinuousFunction ComplexConjugate ENNReal Topology

namespace ComplexShiftLimits.Companion.ArrayLimitTests

open OrdinaryV89 (ArithmeticSequence K ProfiniteInt prefixIndices blockInterval zeroExtend)
open OrdinaryV89.AffineRecords
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.CodingModelSpec (Cutoff PrefixData)
open ArrayDataSpec (PeriodicWeight firstSite firstWindowAverage weightAt weightedCorrelation)
open ArrayRecordsSpec (multiplierFactors PrefixLimits)
open ArrayLimitTestsSpec

noncomputable section

open private uniformOn_finset_eq from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineActions
open private shiftAt_val from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace

variable {k : ℕ}

private theorem shiftedReading_eq {w : Factors k} (e : K ≃ᵐ Circle) (A : Model w)
    (j : Fin k) (i : ℤ) (y : PositiveRecord k) :
    ArrayProjectionSpec.shiftedReading e A j i y = shiftedReading j i (DiskCodesSpec.decode e y).val := by
  unfold ArrayProjectionSpec.shiftedReading ArrayProjectionSpec.centralReading
    ArrayProjectionSpec.reading
  rw [Function.comp_apply, shiftAt_val]
  simp [shiftedReading, DiskCodesSpec.decode, shiftBy]

private theorem measurable_compactDecode (e : K ≃ᵐ Circle) :
    Measurable (Subtype.val ∘ DiskCodesSpec.decode (k := k) e) :=
  measurable_subtype_coe.comp (DiskEncoding.measurableDecode e)

private theorem integral_decode {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {w : Factors k} (e : K ≃ᵐ Circle) (A : Model w)
    (t : Cutoff) (μ : Measure (Record k))
    (hmap : Measure.map (Subtype.val ∘ DiskCodesSpec.decode e) (A.prefixModel.M t) = μ)
    (f : Record k → E) (hf : Continuous f) :
    (∫ y, f y ∂μ) =
      A.prefixModel.toPrefixData.expectation t (f ∘ Subtype.val ∘ DiskCodesSpec.decode e) := by
  rw [← hmap, integral_map (measurable_compactDecode e).aemeasurable
    hf.measurable.aestronglyMeasurable]
  rfl

private theorem integral_rowLaw {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (α : Fin k → ShiftSpec.Phase) (v : ℕ → Fin k → ArithmeticSequence)
    (hv : ∀ l j, OrdinaryV89.OneBounded (v l j)) (N : ℕ → ℕ) (l : ℕ) (t : ℝ)
    (f : Record k → E) (hf : Continuous f) (g : ℕ → E)
    (hs : ∀ n ζ, f (ArrayRecordsSpec.sample α (v l) (hv l) (N l : ℝ) n ζ) = g n) :
    (∫ y, f y ∂ArrayRecordsSpec.rowLaw α v hv N l t) =
      ((prefixIndices (4 * t * (N l : ℝ))).card : ℝ)⁻¹ •
        ∑ n ∈ prefixIndices (4 * t * (N l : ℝ)), g n := by
  let P := prefixIndices (4 * t * (N l : ℝ))
  unfold ArrayRecordsSpec.rowLaw ArrayRecordsSpec.finiteLaw
  have hm := ArrayRecords.measurableSample α (v l) (hv l) (N l : ℝ)
  rw [integral_map hm.aemeasurable hf.measurable.aestronglyMeasurable]
  let F : Record k →ᵇ E := BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩
  have hi : Integrable (fun p : ℕ × Phases k =>
      f (ArrayRecordsSpec.sample α (v l) (hv l) (N l : ℝ) p.1 p.2))
      ((ProbabilityTheory.uniformOn (P : Set ℕ)).prod (phaseLaw k)) :=
    .of_bound ((hf.measurable.comp hm).aestronglyMeasurable) ‖F‖
      (ae_of_all _ fun p => F.norm_coe_le_norm _)
  rw [integral_prod _ hi, uniformOn_finset_eq, integral_smul_measure, integral_finsetSum_measure]
  · simp [hs, ENNReal.toReal_inv, P]
  · intro n _
    simp only [hs]
    exact integrable_dirac (by simp)

private theorem prefixIndices_nat (n : ℕ) :
    prefixIndices (n : ℝ) = Finset.Icc 1 n := by
  ext a
  rw [OrdinaryV89.mem_prefixIndices, Finset.mem_Icc]
  norm_cast

private theorem periodicResidueWeight_nat {d : ℕ+} (ψ : PeriodicWeight d) (n : ℕ) :
    periodicResidueWeight ψ (n : ProfiniteInt) = weightAt ψ (n : ℤ) := by
  let : NeZero (d : ℕ) := ⟨d.property.ne'⟩
  unfold periodicResidueWeight weightAt
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val, map_natCast]

private theorem continuous_periodicResidueWeight {d : ℕ+} (ψ : PeriodicWeight d) :
    Continuous (periodicResidueWeight ψ) := by
  let : NeZero (d : ℕ) := ⟨d.property.ne'⟩
  exact (continuous_of_discreteTopology (f := fun r : ZMod (d : ℕ) =>
    weightAt ψ (r.val : ℤ))).comp (ProfiniteInt.continuous_residue d)

private def correlationTest {d : ℕ+} (ψ : PeriodicWeight d) (h : Fin k → ℤ)
    (y : Record k) : ℂ :=
  periodicResidueWeight ψ y.2.1 * ∏ j, conj (y.2.2.1 j : ℂ) * shiftedReading j (h j) y

private theorem continuous_shiftedReading (j : Fin k) (i : ℤ) :
    Continuous (shiftedReading j i : Record k → ℂ) :=
  continuous_subtype_val.comp ((continuous_apply i).comp
    ((continuous_apply (1 : ℕ+)).comp ((continuous_apply j).comp continuous_snd.snd.snd)))

private theorem continuous_correlationTest {d : ℕ+} (ψ : PeriodicWeight d) (h : Fin k → ℤ) :
    Continuous (correlationTest ψ h) := by
  unfold correlationTest
  refine ((continuous_periodicResidueWeight ψ).comp continuous_snd.fst).mul ?_
  apply continuous_finsetProd
  intro j _
  exact (Complex.continuous_conj.comp (continuous_subtype_val.comp
    ((continuous_apply j).comp continuous_snd.snd.fst))).mul (continuous_shiftedReading j (h j))

private theorem correlationTest_sample {d : ℕ+} (ψ : PeriodicWeight d) (h : Fin k → ℤ)
    (α : Fin k → ShiftSpec.Phase) (v : Fin k → ArithmeticSequence)
    (hv : ∀ j, OrdinaryV89.OneBounded (v j)) (N : ℝ) (n : ℕ) (ζ : Phases k) :
    correlationTest ψ h (ArrayRecordsSpec.sample α v hv N n ζ) =
      weightAt ψ (n : ℤ) * ∏ j, zeroExtend (v j) ((n : ℤ) + h j) := by
  unfold correlationTest
  rw [show (ArrayRecordsSpec.sample α v hv N n ζ).2.1 = (n : ProfiniteInt) from rfl,
    periodicResidueWeight_nat]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  change conj (ζ j : ℂ) * ((ζ j : ℂ) * conj (α j 1 : ℂ) *
    zeroExtend (v j) (1 * (n : ℤ) + h j)) = _
  rw [ShiftLimits.Phase.one_apply, Circle.coe_one, map_one, mul_one, one_mul, ← mul_assoc,
    mul_comm (conj (ζ j : ℂ)), Complex.mul_conj', Circle.norm_coe]
  simp

private theorem correlationTest_integral {d : ℕ+} (ψ : PeriodicWeight d) (h : Fin k → ℤ)
    (α : Fin k → ShiftSpec.Phase) (v : ℕ → Fin k → ArithmeticSequence)
    (hv : ∀ l j, OrdinaryV89.OneBounded (v l j)) (N : ℕ → ℕ) (l : ℕ) :
    (∫ y, correlationTest ψ h y ∂ArrayRecordsSpec.rowLaw α v hv N l (1 / 4)) =
      weightedCorrelation (N l) ψ h (v l) := by
  rw [integral_rowLaw α v hv N l _ _ (continuous_correlationTest ψ h) _
    (correlationTest_sample ψ h α (v l) (hv l) _)]
  norm_num
  rw [prefixIndices_nat, Nat.card_Icc]
  simp only [Nat.add_sub_cancel, weightedCorrelation, div_eq_mul_inv, mul_comm]

private def windowTest (j : Fin k) (m : ℕ) (y : Record k) : ℝ :=
  CubeWindowsSpec.blockGowersValue k m (fun i => shiftedReading j i y)

private theorem continuous_windowTest (hk : 2 ≤ k) (j : Fin k) (m : ℕ) :
    Continuous (windowTest j m) := by
  let I := blockInterval m
  let letters := fun (y : Record k) (i : ↥I.integers) => shiftedReading j i y
  have hc : Continuous letters := continuous_pi fun i => continuous_shiftedReading j i
  have h := (CubeFacts.intervalWordContinuous I hk).comp hc
  apply h.congr
  intro y
  exact (CubeFacts.intervalNormLaws I hk).2.1 _ _ (fun i hi => by simp [letters, hi])

private theorem windowTest_sample (hk : 2 ≤ k) (m : ℕ)
    (α : Fin k → ShiftSpec.Phase) (v : Fin k → ArithmeticSequence)
    (hv : ∀ j, OrdinaryV89.OneBounded (v j)) (N : ℝ) (n : ℕ) (ζ : Phases k) :
    windowTest (firstSite hk) m (ArrayRecordsSpec.sample α v hv N n ζ) =
      CubeWindowsSpec.aValue k m (v (firstSite hk)) n := by
  unfold windowTest
  have hword : (fun i => shiftedReading (firstSite hk) i
      (ArrayRecordsSpec.sample α v hv N n ζ)) =
      fun i => (ζ (firstSite hk) : ℂ) * zeroExtend (v (firstSite hk)) ((n : ℤ) + i) := by
    funext i
    change (ζ (firstSite hk) : ℂ) * conj (α (firstSite hk) 1 : ℂ) *
      zeroExtend (v (firstSite hk)) (1 * (n : ℤ) + i) = _
    simp
  rw [hword]
  exact CubeFacts.intervalUnitPhase (blockInterval m) _ _ hk (Circle.norm_coe _)

private theorem windowTest_integral (hk : 2 ≤ k) (m B : ℕ)
    (α : Fin k → ShiftSpec.Phase) (v : ℕ → Fin k → ArithmeticSequence)
    (hv : ∀ l j, OrdinaryV89.OneBounded (v l j)) (N : ℕ → ℕ) (l : ℕ) :
    (∫ y, windowTest (firstSite hk) m y ∂ArrayRecordsSpec.rowLaw α v hv N l (B : ℝ)) =
      firstWindowAverage hk m B (N l) (v l) := by
  rw [integral_rowLaw α v hv N l _ _ (continuous_windowTest hk _ _) _
    (windowTest_sample hk m α (v l) (hv l) _)]
  have he : (4 : ℝ) * (B : ℝ) * (N l : ℝ) = ((4 * B * N l : ℕ) : ℝ) := by push_cast; rfl
  rw [he, prefixIndices_nat, Nat.card_Icc]
  simp [firstWindowAverage, ArrayDataSpec.windowAverage, div_eq_mul_inv, mul_comm]

theorem correlation : correlationStatement := by
  intro k d α v N h ψ H M _ limits e A decode γ hγ
  let t : Cutoff := ⟨1 / 4, by norm_num⟩
  let f := correlationTest ψ h
  have hf : Continuous f := continuous_correlationTest ψ h
  have component (L : ℂ →L[ℝ] ℝ) :
      L (∫ y, f y ∂(M t.val : Measure (Record k))) = L γ := by
    let F : Record k →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩
    let G : Record k →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun y => L (f y), L.continuous.comp hf⟩
    have heq (μ : Measure (Record k)) [IsFiniteMeasure μ] :
        (∫ y, G y ∂μ) = L (∫ y, f y ∂μ) :=
      L.integral_comp_comm (F.integrable μ)
    have hrow (l : ℕ) :
        (∫ y, G y ∂ArrayRecordsSpec.rowLaw α v H.2.2.2.2.1 N l t.val) =
          L (weightedCorrelation (N l) ψ h (v l)) := by
      have : IsProbabilityMeasure (ArrayRecordsSpec.rowLaw α v H.2.2.2.2.1 N l t.val) :=
        ArrayRecords.finiteLawProbability α (v l) (H.2.2.2.2.1 l) (N l : ℝ) t.val
          (by simpa [t] using (show (1 : ℝ) ≤ N l by exact_mod_cast H.2.2.1 l))
      rw [heq]
      exact congrArg L (correlationTest_integral ψ h α v _ N l)
    have hweak := limits.converges t.val t.property G
    simp only [hrow, heq (M t.val : Measure (Record k))] at hweak
    exact tendsto_nhds_unique hweak (L.continuous.continuousAt.tendsto.comp hγ)
  have hlim : (∫ y, f y ∂(M t.val : Measure (Record k))) = γ :=
    Complex.ext (component Complex.reCLM) (component Complex.imCLM)
  rw [integral_decode e A t _ (decode t) f hf] at hlim
  change A.prefixModel.toPrefixData.expectation t _ = γ
  simpa only [f, correlationTest, Function.comp_def, DiskCodesSpec.decode, A.residue_eq,
    shiftedReading_eq] using hlim

theorem window : windowStatement := by
  intro k hk α v N H M limits e A decode m B _ hB _
  let t : Cutoff := ⟨(B : ℝ), Nat.cast_pos.mpr (by omega)⟩
  let f := windowTest (firstSite hk) m
  have hf : Continuous f := continuous_windowTest hk _ _
  let F : Record k →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩
  have hlim := limits.converges t.val t.property F
  change Tendsto (fun l => ∫ y, f y ∂ArrayRecordsSpec.rowLaw α v H.2.2.1 N l t.val)
    atTop (𝓝 (∫ y, f y ∂(M t.val : Measure (Record k)))) at hlim
  have hrow : (fun l => ∫ y, f y ∂ArrayRecordsSpec.rowLaw α v H.2.2.1 N l t.val) =
      fun l => firstWindowAverage hk m B (N l) (v l) :=
    funext (windowTest_integral hk m B α v H.2.2.1 N)
  rw [hrow] at hlim
  have he := integral_decode e A t _ (decode t) f hf
  rw [he] at hlim
  change Tendsto _ atTop (𝓝 (A.prefixModel.toPrefixData.expectation t
    (fun y => OrdinaryV89.blockGowers k m
      (fun i => ArrayProjectionSpec.shiftedReading e A (firstSite hk) i y))))
  simpa only [f, windowTest, CubeWindowsSpec.blockGowersValue, Function.comp_def, shiftedReading_eq] using hlim

end

end ComplexShiftLimits.Companion.ArrayLimitTests
