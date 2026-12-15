import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCommon
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCommonWeight
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRemoveWeight
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTests
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingCommonWeight
open Filter MeasureTheory
open scoped Topology BigOperators

namespace OrdinaryV89.CodingCommon

open CodingModelSpec CodingCodeSpec CodingObservableSpec CodingTableSpec
open CodingTestsSpec CodingLiftSpec CodingRemoveWeightSpec CodingCommonSpec
open CodingCommonWeightSpec (commonError)
open CodingBackgroundSpec (information initialInformation)
open CodingPhaseSpec (ReadableWord)
open CodingRowsSpec (rowAverage)

noncomputable section
universe u

variable {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω} {κ : ℝ} {N : ℕ+}

open private lift_qmp_of_prefix ae_tagged from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRemoveWeight
open private message_measurable from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBackground

private theorem shortMessage_nullMeasurable (L : Block M N) (O : Observable M)
    (a : Table κ N.val) (hκ : 0 < κ) :
    NullMeasurable (shortMessage L O a hκ) (shortLaw L a) := by
  let t := shortCutoff a
  have := M.probability t
  have hs (q : Auxiliary a L.law) :
      QuasiMeasurePreserving (fun x => sample M a L.law (q, x)) (M.M t)
        M.toPrefixData.reference :=
    lift_qmp_of_prefix a q.1.val q.2.1.val q.2.2.val t
  have hm : Measurable (sample M a L.law) :=
    measurable_from_prod_countable_right fun q => (hs q).measurable
  have hq : QuasiMeasurePreserving (sample M a L.law) (shortLaw L a) M.toPrefixData.reference := by
    refine ⟨hm, Measure.AbsolutelyContinuous.mk ?_⟩
    intro s hsm hsnull
    rw [Measure.map_apply hm hsm, ← compl_mem_ae_iff]
    apply ae_tagged
    intro q
    exact (hs q).tendsto_ae.eventually (compl_mem_ae_iff.mpr hsnull)
  have hmsg :
      NullMeasurable (CodingBackgroundSpec.message O a hκ) M.toPrefixData.reference :=
    fun s h => message_measurable O a hκ h
  exact hmsg.comp_quasiMeasurePreserving hq

private theorem familyError_nonneg (L : Block M N) (O : Observable M) (a : Table κ N.val)
    (B : ℕ) (A : TestFamily) (d : ℕ+) (G : Auxiliary a L.law × Ω → ShortWord a) :
    0 ≤ familyError L O a B A d G := by
  unfold familyError
  apply Finset.sum_nonneg
  intro v _
  apply mul_nonneg (by positivity)
  apply integral_nonneg
  intro x
  unfold starredRowAverage rowAverage
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => abs_nonneg _)

private theorem average_error_bound (ι : Type*) [Fintype ι] [Nonempty ι]
    (short long : ι → ℝ) (b : ℝ) (h : ∀ i, short i ≤ b + 4 * long i) :
    (∑ i, ((Fintype.card ι : ℕ) : ℝ)⁻¹ * short i) ≤
      b + 4 * ∑ i, ((Fintype.card ι : ℕ) : ℝ)⁻¹ * long i := by
  classical
  let k := ((Fintype.card ι : ℕ) : ℝ)⁻¹
  have hk : 0 ≤ k := by dsimp [k]; positivity
  calc
    (∑ i, k * short i) ≤ ∑ i, k * (b + 4 * long i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) hk
    _ = b + 4 * ∑ i, k * long i := by
      simp only [mul_add, Finset.sum_add_distrib, mul_left_comm k 4,
        ← Finset.mul_sum _ (fun i : ι => k * long i) 4,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hc : (Fintype.card ι : ℝ) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      dsimp [k]
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- Removing the coding weight transfers the normalized long-family bound to the short word. -/
private theorem family_error_transfer (L : Block M N) (O : Observable M) (a : Table κ N.val)
    (g : Ω → LongWord a) (B : ℕ) (A : TestFamily) (d : ℕ+)
    (hF : (testPrimes B (scale a) A).Nonempty)
    (h : ∀ v : ↥(testPrimes B (scale a) A),
      shortRowError L O a g ⟨d.val * v.val.val,
        Nat.mul_pos d.property v.val.property.pos⟩ ≤
        1 - cutoffMass L + 4 * longRowError L O a g ⟨d.val * v.val.val,
          Nat.mul_pos d.property v.val.property.pos⟩) :
    familyError L O a B A d (prediction L O a g) ≤
      1 - cutoffMass L + 4 * commonError L O a B A d g := by
  classical
  have : Nonempty ↥(testPrimes B (scale a) A) := hF.to_subtype
  have hsum := average_error_bound ↥(testPrimes B (scale a) A)
    (fun v => shortRowError L O a g ⟨d.val * v.val.val,
      Nat.mul_pos d.property v.val.property.pos⟩)
    (fun v => longRowError L O a g ⟨d.val * v.val.val,
      Nat.mul_pos d.property v.val.property.pos⟩)
    (1 - cutoffMass L) h
  rw [Fintype.card_coe] at hsum
  exact hsum

theorem common_conditional
    (weighted : CodingCommonWeightSpec.commonStatement.{u}) :
    CodingCommonSpec.commonStatement.{u} := by
  classical
  intro κ hκ hκ₁ B hB E hE Ω mΩ M length O L hcode
  have hdata := hcode.2.2.1
  obtain ⟨n₁, a, g, hg, hlimit⟩ := weighted κ hκ hκ₁ B hB E hE O L hcode
  obtain ⟨c, C, hc, hC, hscale⟩ := CodingFamilies.logScale κ hκ hκ₁
  obtain ⟨K, hK, hcard⟩ := CodingMessage.alphabetLogBound O κ hκ hκ₁
  have hsegments := CodingLift.segmentCoverage κ L hdata.1
  have hphases := hdata.1.eventually (CodingLift.conditionalPhasesWithAuxiliary κ hκ hκ₁ B hB)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop n₁).and
      ((hdata.1.eventually hscale).and
        ((hdata.1.eventually hcard).and (hsegments.and hphases))))
  let a' (n : ℕ) (hn : n₀ ≤ n) := a n (hn₀ n hn).1
  let f (n : ℕ) (hn : n₀ ≤ n) := g n (hn₀ n hn).1
  have hfread (n : ℕ) (hn : n₀ ≤ n) :
      M.toPrefixData.Readable (information O (a' n hn) hκ) (f n hn) :=
    (@Measurable.of_eval Ω _ _ (information O (a' n hn) hκ) _ _
      (hg n (hn₀ n hn).1).1).eventuallyMeasurable
  let G (n : ℕ) (hn : n₀ ≤ n) : Prediction (L n) O B (a' n hn) hκ :=
    { G := prediction (L n) O (a' n hn) (f n hn)
      auxiliary_probability := CodingLift.auxiliaryProbability _ _
        (fun d hd => ((hn₀ n hn).2.2.2.1 _ d hd).1)
      contains_prior := sup_le_sup (MeasurableSpace.comap_mono bot_le) (MeasurableSpace.comap_mono
        (show M.toPrefixData.lowPrimeInformation ((length n : ℕ) : ℝ) ≤
          initialInformation M.toPrefixData (a' n hn) from le_sup_left))
      phase_law := (hn₀ n hn).2.2.2.2 (a' n hn) M.toPrefixData (L n).law
      message_measurable := shortMessage_nullMeasurable (L n) O (a' n hn) hκ
      message_mem := fun x => CodingMessage.messageMemAlphabet O (a' n hn) hκ _
      readable := CodingRemoveWeight.readable (L n) O (a' n hn) hκ (f n hn) (hfread n hn)
      bounded := CodingRemoveWeight.bounded (L n) O (a' n hn) (f n hn)
        (hg n (hn₀ n hn).1).2 }
  refine ⟨n₀, a', G, c, C, K, hc, hC, hK, ?_, ?_⟩
  · intro n hn
    exact ⟨⟨_, rfl⟩, ((hn₀ n hn).2.1 _).1, ((hn₀ n hn).2.1 _).2,
      (hn₀ n hn).2.2.1 _⟩
  have hmass : Tendsto (fun n => 1 - cutoffMass (L n)) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdata.2.2
  have hremove := CodingRemoveWeight.testErrorBound κ hκ hκ₁ B hB E hE L hdata
  let err (A : TestFamily) (d : ℕ+) (n : ℕ) :=
    if hn : n₀ ≤ n then familyError (L n) O (a' n hn) B A d (G n hn).G else 0
  have herr (A : TestFamily) (hA : A ≠ .tst) (d : ℕ+) (hd : d.val ∈ testDilates E A) :
      Tendsto (err A d) atTop (𝓝 0) := by
    have hupper := hmass.add (tendsto_const_nhds (x := (4 : ℝ)).mul (hlimit A hA d hd))
    rw [mul_zero, add_zero] at hupper
    apply squeeze_zero' _ _ hupper
    · filter_upwards [eventually_ge_atTop n₀] with n hn
      simpa only [err, dite_eq_left hn] using familyError_nonneg (L n) O (a' n hn) B A d (G n hn).G
    · filter_upwards [eventually_ge_atTop n₀, hremove] with n hn hb
      simp only [err, dite_eq_left hn, dite_eq_left (hn₀ n hn).1]
      have hF := CodingTests.testPrimesNonempty B (scale (a' n hn))
        (lt_of_lt_of_le (by decide : 0 < 64) hB.2) (by unfold scale; positivity) A
      exact family_error_transfer (L n) O (a' n hn) (f n hn) B A d hF
        (fun v => hb (a' n hn) O (f n hn) (hfread n hn) (hg n (hn₀ n hn).1).2
          A d.val hd v.val v.property _ rfl)
  have hq := herr .q (by decide) 1 (by simp [testDilates])
  have hr := tendsto_finsetSum (Finset.univ : Finset ↥E)
    (fun d _ => herr .r (by decide) ⟨d.val, hE.2 _ d.property⟩ d.property)
  have htotal := hq.add hr
  simp only [Finset.sum_const_zero, add_zero] at htotal
  apply htotal.congr'
  filter_upwards [eventually_ge_atTop n₀] with n hn
  simp [err, hn]

end
end OrdinaryV89.CodingCommon

universe v8_closure_9ededa24088a28bd_u0
theorem _root_.«OrdinaryV89».«CodingCommon».«common» : _root_.«OrdinaryV89».«CodingCommonSpec».«commonStatement».{v8_closure_9ededa24088a28bd_u0} :=
  @_root_.«OrdinaryV89».«CodingCommon».«common_conditional».{v8_closure_9ededa24088a28bd_u0} (@_root_.«OrdinaryV89».«CodingCommonWeight».«common».{v8_closure_9ededa24088a28bd_u0})
