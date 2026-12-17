import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EntropyRates
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Projections
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CompletedLaws
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.EntropyFacts
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped ENNReal Topology symmDiff

namespace ArithmeticShiftLaws.EntropyRates

open EntropyRatesSpecs
open ShiftLimits.ProcessSpec ShiftLimits.EntropySpec ShiftLimits.PastRateSpec

open private finitePastField finitePastField_le finitePastField_mono iSup_finitePastField
  letterEntropy_window from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
open private rate_le_of_small_coding_error pathRate_le_of_window
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.ShiftEntropy
open private exists_fin_error_budget measure_error_iUnion_lt firstLabel firstLabel_eq
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PartitionApprox
open private entropy_correction_letter from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.CodingError
open private measurable_entropyLaw from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropy

theorem blockRateLimit : BlockRateLimit := by
  intro A _ _ _ μ hμ
  refine (ComplexShiftLimits.entropyRateTendsto μ hμ).congr fun n => ?_
  exact congrArg (fun h : ℝ => h / (n : ℝ)) (letterEntropy_window μ hμ 1 n).symm

theorem rateEqPast : RateEqPast :=
  ComplexShiftLimits.entropyRateEqPast

theorem finitePastLimit : FinitePastLimit := by
  intro A _ _ _ μ hμ
  change Antitone (fun n => conditionalEntropyBits (μ : Measure (Path A))
      (finitePastField A n) (fun x => x 0)) ∧ _
  constructor
  · intro n j h
    exact ShiftLimits.conditionalEntropyDecreases (μ : Measure (Path A))
      (finitePastField_mono h) (finitePastField_le j) (measurable_pi_apply 0)
  · have hp : entropyRate μ = conditionalEntropyBits (μ : Measure (Path A))
        pastField (fun x => x 0) := rateEqPast μ hμ
    have hjoin : (⨆ n, finitePastField A n) = pastField := iSup_finitePastField
    rw [hp, ← hjoin]
    exact ComplexShiftLimits.EntropyFacts.increasingLimit (μ : Measure (Path A))
      (measurable_pi_apply 0) (finitePastField A) finitePastField_le finitePastField_mono

open OrdinaryV89.ApEntropyDefsSpec (conditionalLaw entropy)

private theorem completionConditionalEntropy {Ω A : Type*} [m : MeasurableSpace Ω]
    [Finite A] (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
    (hG : G ≤ m) (X : Ω → A) [MeasurableSpace A] [MeasurableSingletonClass A]
    (hX : Measurable[m] X) :
    @conditionalEntropyBits Ω A m _ μ G X =
      @conditionalEntropyBits (@NullMeasurableSpace Ω m μ) A
        (@NullMeasurableSpace.instMeasurableSpace Ω m μ) _ (@Measure.completion Ω m μ)
        (@ComplexShiftLimits.EntropySpec.completedField Ω m μ G) X := by
  classical
  let _ : MeasurableSpace Ω := m
  let Ωc := @NullMeasurableSpace Ω m μ
  let mc : MeasurableSpace Ωc := @NullMeasurableSpace.instMeasurableSpace Ω m μ
  let M : @Measure Ωc mc := μ.completion
  let Gc := @ComplexShiftLimits.EntropySpec.completedField Ω m μ G
  have hmc : m ≤ mc := fun _ hs => hs.nullMeasurableSet
  have hGc : Gc ≤ mc := fun _ ⟨B, hB, he⟩ => ⟨B, hG B hB, he⟩
  have hGGc : G ≤ Gc := le_eventuallyMeasurableSpace
  let : IsFiniteMeasure M := ⟨measure_lt_top μ univ⟩
  let hσc : SigmaFinite (M.trim hGc) := (isFiniteMeasure_trim (μ := M) hGc).toSigmaFinite
  let hσ : SigmaFinite (μ.trim hG) := (isFiniteMeasure_trim (μ := μ) hG).toSigmaFinite
  have htrim : M.trim hmc = μ :=
    @Measure.ext Ω m _ _ fun s hs => trim_measurableSet_eq hmc hs
  have hL {f : Ω → ℝ≥0∞} (hf : Measurable[m] f) {s : Set Ω} (hs : MeasurableSet[m] s) :
      ∫⁻ x in s, f x ∂M = ∫⁻ x in s, f x ∂μ := by
    calc
      _ = ∫⁻ x in s, f x ∂(M.trim hmc) := (setLIntegral_trim hmc hf hs).symm
      _ = _ := congrArg (fun ν : @Measure Ω m => ∫⁻ x in s, f x ∂ν) htrim
  have hpost : @conditionalLaw A Ω m μ G X =ᵐ[M] @conditionalLaw A Ωc mc M Gc X := by
    suffices h : ∀ᵐ x ∂M, ∀ a, @conditionalLaw A Ω m μ G X x a =
        @conditionalLaw A Ωc mc M Gc X x a by
      exact h.mono (fun x hx => funext hx)
    apply ae_all_iff.mpr
    intro a
    let f := (X ⁻¹' {a}).indicator (fun _ => (1 : ℝ≥0∞))
    have hf : Measurable[m] f := measurable_const.indicator (hX (measurableSet_singleton a))
    have hz : Measurable[G] (μ⁻[f|G]) := measurable_condLExp _ _ _
    have he : μ⁻[f|G] =ᵐ[M] M⁻[f|Gc] := by
      refine @ae_eq_condLExp Ωc mc Gc _ hGc M hσc f (hz.mono hGGc le_rfl) ?_
      rintro s ⟨B, hB, hs⟩
      have hs' : s =ᵐ[M] B := hs
      rw [Measure.restrict_congr_set hs']
      calc
        _ = ∫⁻ x in B, μ⁻[f|G] x ∂μ := hL (hz.mono hG le_rfl) (hG B hB)
        _ = ∫⁻ x in B, f x ∂μ := @setLIntegral_condLExp Ω m G hG μ hσ f B hB
        _ = _ := (hL hf (hG B hB)).symm
    exact he.fun_comp ENNReal.toReal
  have hmeas : Measurable[m] (fun x => entropy (@conditionalLaw A Ω m μ G X x)) :=
    (measurable_entropyLaw (m := m) (μ := μ) (G := G) (A := X)).mono hG le_rfl
  have hIntegral :
      (∫⁻ x, entropy (@conditionalLaw A Ω m μ G X x) ∂μ) =
        ∫⁻ x, entropy (@conditionalLaw A Ωc mc M Gc X x) ∂M := by
    calc
      _ = ∫⁻ x, entropy (@conditionalLaw A Ω m μ G X x) ∂(M.trim hmc) :=
        congrArg (fun ν : @Measure Ω m =>
          ∫⁻ x, entropy (@conditionalLaw A Ω m μ G X x) ∂ν) htrim.symm
      _ = ∫⁻ x, entropy (@conditionalLaw A Ω m μ G X x) ∂M := lintegral_trim hmc hmeas
      _ = _ := lintegral_congr_ae (hpost.fun_comp entropy)
  exact congrArg (fun r : ℝ≥0∞ => r.toReal / Real.log 2) hIntegral

theorem rateEqCompletedPast : RateEqCompletedPast := by
  intro A _ _ _ μ hμ
  have hG : pastField (A := A) ≤ (MeasurableSpace.pi : MeasurableSpace (Path A)) := by
    unfold pastField
    exact iSup_le fun i => (measurable_pi_apply i.val).comap_le
  exact (rateEqPast μ hμ).trans
    (completionConditionalEntropy (μ : Measure (Path A)) hG (fun x => x 0) (measurable_pi_apply 0))

theorem finiteWindowApproximation : FiniteWindowApproximation := by
  intro E _ μ d _ P hP ε hε
  let M : Measure (Path E) := μ
  obtain ⟨P₀, hP₀, hPP₀⟩ := (CompletedLaws.measurableVersion M _ P).mp hP
  obtain ⟨a, b, Q, D, hQ, hD⟩ :=
    ComplexShiftLimits.finiteWindowCodingApproximation μ P₀ hP₀ hε
  refine ⟨a, b, Q, D, hQ, ?_⟩
  let R (x : Path E) := D (window (-(a : ℤ)) (2 * a + 1) (symbolCoding Q x))
  have he : {x | R x ≠ P x} =ᵐ[M] {x | R x ≠ P₀ x} :=
    hPP₀.mono fun x hx => by simp only [Set.mem_ofPred_eq, hx]
  exact (measure_congr he).trans_lt hD

theorem singleDisagreementBound : SingleDisagreementBound := by
  classical
  intro Ω A _ _ _ _ μ _ X Y hX hY a₀
  dsimp only
  refine ⟨fun x => ?_, entropy_correction_letter μ hX hY a₀⟩
  by_cases he : X x = Y x <;> simp [he]

theorem disagreementBound : DisagreementBound := by
  intro A _ _ _
  exact ShiftLimits.wordCodingError (A := A)

theorem windowEntropyBound : WindowEntropyBound :=
  ComplexShiftLimits.windowCodingEntropyBound

theorem factorRateLe : FactorRateLe :=
  ComplexShiftLimits.processEntropyFactorLe

theorem joiningRateZero : JoiningRateZero :=
  ComplexShiftLimits.processEntropyJoiningZero

theorem periodicRateZero : PeriodicRateZero :=
  ShiftLimits.processEntropyPeriodic

theorem constantRateZero : ConstantRateZero :=
  ComplexShiftLimits.constantPathEntropyZero

theorem residueRateZero : ResidueRateZero :=
  ⟨ComplexShiftLimits.profiniteResidueStationary, ComplexShiftLimits.profiniteResidueEntropyZero⟩

theorem completedFactorRateLe : CompletedFactorRateLe := by
  intro E F _ _ _ μ hμ f hf he
  let M : Measure (Path E) := μ
  obtain ⟨g, hg, hfg⟩ := (CompletedLaws.measurableVersion M _ f).mp hf
  have heq : (ComplexShiftLimits.EntropySpec.completedLaw μ).map f = μ.map g := by
    apply Subtype.ext
    have heq' : f =ᵐ[M.completion] g := hfg
    refine (Measure.map_congr heq').trans ?_
    have hgc : @Measurable (NullMeasurableSpace (Path E) M) (Path F) _ _ g :=
      hg.nullMeasurable
    ext1 s hs
    exact (Measure.map_apply hgc hs).trans
      (ProbabilityMeasure.map_apply' μ hg.aemeasurable hs).symm
  rw [heq]
  apply factorRateLe μ hμ g hg
  have hs : MeasurePreserving (shift : Path E → Path E) M M :=
    (ShiftLimits.stationary_iff_measurePreserving μ).mp hμ
  filter_upwards [he, hfg, hs.quasiMeasurePreserving.ae hfg] with x hx h₁ h₂
  rw [← h₁, ← h₂, hx]

private theorem refiningMeasurable {E : Type*} [m : MeasurableSpace E]
    {b : ℕ → ℕ+} {Q : (n : ℕ) → E → Fin (b n : ℕ)} (hQ : IsRefiningGenerator Q)
    (n : ℕ) : Measurable (Q n) := by
  apply measurable_iff_comap_le.mpr
  rw [← hQ.2]
  exact le_iSup (fun j => MeasurableSpace.comap (Q j) inferInstance) n

private def centeredQuantization {E : Type*} {b : ℕ → ℕ+}
    (Q : (n : ℕ) → E → Fin (b n : ℕ)) (n : ℕ) (x : Path E) :
    Fin (2 * n + 1) → Fin (b n : ℕ) :=
  window (-(n : ℤ)) (2 * n + 1) (symbolCoding (Q n) x)

private theorem centeredField {E : Type*} [m : MeasurableSpace E]
    {b : ℕ → ℕ+} {Q : (n : ℕ) → E → Fin (b n : ℕ)} (hQ : IsRefiningGenerator Q) :
    let G (n : ℕ) := MeasurableSpace.comap (centeredQuantization Q n) inferInstance
    (∀ n, G n ≤ (MeasurableSpace.pi : MeasurableSpace (Path E))) ∧ Monotone G ∧
      (⨆ n, G n) = MeasurableSpace.pi := by
  let G (n : ℕ) := MeasurableSpace.comap (centeredQuantization Q n) inferInstance
  let H (n : ℕ) := MeasurableSpace.comap (Q n) inferInstance
  have hG (n : ℕ) : G n = ⨆ i : Fin (2 * n + 1),
      (H n).comap (fun x : Path E => x (-(n : ℤ) + (i : ℕ))) := by
    change MeasurableSpace.comap (fun (x : Path E) (i : Fin (2 * n + 1)) =>
      Q n (x (-(n : ℤ) + (i : ℕ)))) inferInstance = _
    simpa only [H, MeasurableSpace.comap_comp, Function.comp_def] using
      (MeasurableSpace.comap_process_pi
        (fun (i : Fin (2 * n + 1)) (x : Path E) => Q n (x (-(n : ℤ) + (i : ℕ)))))
  have hle (n : ℕ) : G n ≤ (MeasurableSpace.pi : MeasurableSpace (Path E)) :=
    measurable_iff_comap_le.mp (measurable_pi_iff.mpr fun i =>
      (refiningMeasurable hQ n).comp (measurable_pi_apply (-(n : ℤ) + (i : ℕ))))
  change (∀ n, G n ≤ _) ∧ Monotone G ∧ (⨆ n, G n) = _
  refine ⟨hle, ?_, le_antisymm (iSup_le hle) ?_⟩
  · intro n k hnk
    rw [hG, hG]
    refine iSup_le fun i => ?_
    let j : Fin (2 * k + 1) := ⟨i.val + (k - n), by omega⟩
    refine le_iSup_of_le j ?_
    have hs : -(n : ℤ) + (i : ℕ) = -(k : ℤ) + (j : ℕ) := by dsimp [j]; omega
    rw [hs]
    exact MeasurableSpace.comap_mono (hQ.1 hnk)
  · change (⨆ i : ℤ, m.comap (fun x : Path E => x i)) ≤ ⨆ n, G n
    refine iSup_le fun i => ?_
    have hgen : (⨆ n, H n) = m := hQ.2
    rw [← hgen]
    simp only [MeasurableSpace.comap_iSup]
    refine iSup_le fun n => ?_
    let k := max n i.natAbs
    have hk : i.natAbs ≤ k := le_max_right _ _
    have hn : n ≤ k := le_max_left _ _
    let j : Fin (2 * k + 1) := ⟨(i + (k : ℤ)).toNat, by omega⟩
    refine le_iSup_of_le k ?_
    rw [hG]
    refine le_iSup_of_le j ?_
    have hs : -(k : ℤ) + (j : ℕ) = i := by dsimp [j]; omega
    rw [hs]
    exact MeasurableSpace.comap_mono (hQ.1 hn)

theorem refiningWindowApproximation : RefiningWindowApproximation := by
  classical
  intro E _ μ b Q hQ d _ P hP ε hε
  let M : Measure (Path E) := μ
  let G (n : ℕ) := MeasurableSpace.comap (centeredQuantization Q n) inferInstance
  obtain ⟨hle, hmono, hsup⟩ := centeredField hQ
  obtain ⟨η, hη, hbudget⟩ := exists_fin_error_budget (b := d) hε
  have hrep (i : Fin d) : ∃ A : Set (Path E), MeasurableSet A ∧
      A =ᵐ[M] P ⁻¹' {i} := by
    obtain ⟨A, hA, he⟩ := hP (measurableSet_singleton i)
    exact ⟨A, hA, he.symm⟩
  choose A hA hAe using hrep
  have happ (i : Fin d) := Projections.eventApproximation (μ := M) G hle hmono (A i)
    (by rw [hsup]; exact hA i) η hη
  choose n B hB herror using happ
  let k := Finset.univ.sup n
  have hk (i : Fin d) : n i ≤ k := Finset.le_sup (f := n) (Finset.mem_univ i)
  have hsets (i : Fin d) : ∃ C : Set (Fin (2 * k + 1) → Fin (b k : ℕ)),
      MeasurableSet C ∧ centeredQuantization Q k ⁻¹' C = B i :=
    hmono (hk i) _ (hB i)
  choose C _ hC using hsets
  let D (w : Fin (2 * k + 1) → Fin (b k : ℕ)) := firstLabel (fun i => w ∈ C i)
  refine ⟨k, k, D, ?_⟩
  change M {x | D (centeredQuantization Q k x) ≠ P x} < ε
  refine (measure_mono (t := ⋃ i : Fin d, B i ∆ (P ⁻¹' {i})) ?_).trans_lt ?_
  · intro x hx
    by_contra hbad
    have hlabel (i : Fin d) : centeredQuantization Q k x ∈ C i ↔ P x = i := by
      have he : x ∉ B i ∆ (P ⁻¹' {i}) := fun h => hbad (mem_iUnion.mpr ⟨i, h⟩)
      have hc : centeredQuantization Q k x ∈ C i ↔ x ∈ B i := by
        change x ∈ centeredQuantization Q k ⁻¹' C i ↔ x ∈ B i
        rw [hC i]
      rw [hc]
      simp only [Set.mem_symmDiff, mem_preimage, mem_singleton_iff] at he
      tauto
    exact hx (firstLabel_eq ((hlabel _).mpr rfl) (fun j hj => ((hlabel j).mp hj).symm))
  · refine measure_error_iUnion_lt M (fun i => ?_) hbudget
    rw [← measure_congr (EventuallyEqSet.symmDiff (EventuallyEq.rfl (f := B i)) (hAe i))]
    exact herror i

theorem refiningQuantizationRate : RefiningQuantizationRate := by
  intro E _ μ hμ b Q hQ
  let C := ⨆ n, ENNReal.ofReal (entropyRate (μ.map (symbolCoding (Q n))))
  refine le_antisymm ?_ (iSup_le fun n => ?_)
  · change (⨆ d : ℕ+, ⨆ P : {P : E → Fin (d : ℕ) // Measurable P},
      ENNReal.ofReal (entropyRate (μ.map (symbolCoding P.val)))) ≤ C
    refine iSup₂_le fun d P => ?_
    have heq : pathCoding (fun x => P.val (x 0)) = symbolCoding P.val :=
      ShiftLimits.pathCoding_eval_zero P.val
    rw [← heq]
    refine rate_le_of_small_coding_error μ hμ ShiftLimits.rateCodingError
      (fun x => P.val (x 0)) (P.property.comp (measurable_pi_apply 0)) C ?_
    intro ε hε
    let _ : NeZero (d : ℕ) := ⟨d.ne_zero⟩
    obtain ⟨n, a, D, hD⟩ := refiningWindowApproximation μ Q hQ
      (fun x => P.val (x 0)) (P.property.comp (measurable_pi_apply 0)).nullMeasurable ε hε
    let R (x : Path E) := D (window (-(a : ℤ)) (2 * a + 1) (symbolCoding (Q n) x))
    have hQn := refiningMeasurable hQ n
    have hR : Measurable R := (measurable_of_finite D).comp
      (measurable_pi_iff.mpr fun i => hQn.comp (measurable_pi_apply _))
    have hC : ENNReal.ofReal (entropyRate (μ.map (symbolCoding (Q n)))) ≤ C :=
      le_iSup (fun j => ENNReal.ofReal (entropyRate (μ.map (symbolCoding (Q j))))) n
    refine ⟨R, hR, hD, (ENNReal.ofReal_le_ofReal ?_).trans hC⟩
    exact pathRate_le_of_window μ hμ hQn (-(a : ℤ)) ⟨2 * a + 1, by omega⟩ D
  · exact le_iSup_of_le (b n) (le_iSup_of_le ⟨Q n, refiningMeasurable hQ n⟩ le_rfl)

end ArithmeticShiftLaws.EntropyRates
