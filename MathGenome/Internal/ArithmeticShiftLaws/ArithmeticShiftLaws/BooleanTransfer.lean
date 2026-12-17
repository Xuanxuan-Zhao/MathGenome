import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BooleanTransfer
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PhaseTransfer
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ApproxB
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.MovingTests
namespace ArithmeticShiftLaws.BooleanTransfer

open CoreSpec PhaseClassSpec BooleanTransferSpec

universe u

set_option synthInstance.maxSize 1024

private theorem mixedRowApproximation
    (hAlg : ApproxBSpec.phaseApproximationStatement.{u})
    (hBool : MovingTestsSpec.movingBooleanTestsStatement)
    (hComp : MovingTestsSpec.movingComparisonsStatement)
    {N : ℕ → ℕ} {hN : IsCutoffSequence N}
    {s : Option ℕ} {F : ℕ → ℕ → Alphabet s}
    (hF : IsMixedRow.{u} N hN s F) :
    InPhaseApproximationClass N hN F := by
  cases hF with
  | algebraic V hV r L hL => exact ⟨hL, hAlg V hV r N hN L hL⟩
  | comparison m D A P hA hP test => exact (hComp N hN m D A P hA hP test).2
  | boolean m D k A P hA hP rule => exact (hBool N hN m D k A P hA hP rule).2

open Filter MeasureTheory ShiftLawSpec ResidueSpecs
open ShiftLimits.EntropySpec (symbolCoding)

open private map_map from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
open private continuousCode measurableCode empiricalMap from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.VaryingPhases
open private map_ordinary from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ApproxRule

noncomputable section

variable {ι : Type} [Encodable ι] (s : ι → Option ℕ)

private abbrev padTag (z : Option ι) : Option ℕ := z.bind s

private def padCoordinate (x : (i : ι) → Alphabet (s i)) :
    (z : Option ι) → Alphabet (padTag s z)
  | none => (0 : ℂ)
  | some i => x i

private abbrev PaddedAlphabet (a : ℕ) := Alphabet (padTag s (Encodable.decode a))

/-- Repeat the reading in PhaseTransfer's lift slots. Codes without a reading
get a constant zero row, so the embedding also allows an empty selection. -/
private def pad (x : (i : ι) → Alphabet (s i)) : (a : ℕ) → ℕ+ → PaddedAlphabet s a :=
  fun a _ => padCoordinate s x (Encodable.decode a)

private def readPadded (x : (a : ℕ) → ℕ+ → PaddedAlphabet s a) (i : ι) :
    Alphabet (s i) :=
  cast (congrArg (fun z : Option ι => Alphabet (padTag s z)) (Encodable.encodek i))
    (x (Encodable.encode i) 1)

private theorem readPadded_pad (x : (i : ι) → Alphabet (s i)) :
    readPadded s (pad s x) = x := by
  funext i
  have readCoordinate (z : Option ι) (hz : z = some i) :
      cast (congrArg (fun a : Option ι => Alphabet (padTag s a)) hz)
        (padCoordinate s x z) = x i := by
    subst z
    rfl
  exact readCoordinate _ (Encodable.encodek i)

private theorem continuousPad : Continuous (pad s) := by
  have coordinate (z : Option ι) : Continuous (fun x => padCoordinate s x z) := by
    cases z with
    | none => exact continuous_const
    | some i => exact continuous_apply i
  exact continuous_pi fun a => continuous_pi fun _ => coordinate (Encodable.decode a)

private theorem continuousReadPadded : Continuous (readPadded s) := by
  have continuousCast {p q : Option ℕ} (h : p = q) :
      Continuous (cast (congrArg Alphabet h)) := by
    subst q
    exact continuous_id
  exact continuous_pi fun i =>
    (continuousCast (congrArg (padTag s) (Encodable.encodek i))).comp
      ((continuous_apply (1 : ℕ+)).comp (continuous_apply (Encodable.encode i)))

omit [Encodable ι] in
private theorem paddedApproximation (hBool : MovingTestsSpec.movingBooleanTestsStatement)
    {N : ℕ → ℕ} {hN : IsCutoffSequence N}
    {F : ℕ → (i : ι) → ℕ → Alphabet (s i)}
    (hF : ∀ i, InPhaseApproximationClass N hN (fun j => F j i))
    (z : Option ι) :
    InPhaseApproximationClass N hN (fun j n => padCoordinate s (fun i => F j i n) z) := by
  cases z with
  | some i => exact hF i
  | none =>
    exact (hBool N hN 0 0 0 (fun _ _ => 0) Fin.elim0
      (fun _ _ _ _ _ _ => (zero_add _).symm)
      (fun i => i.elim0) (fun _ => false)).2

private theorem padLifts (D : ι → ℕ+) (F : (i : ι) → ℕ → Alphabet (s i)) (n : ℕ) :
    pad s (fun i => divisibilityLift (D i) (F i) n) =
      fun a _ => divisibilityLift ((Encodable.decode a |>.map D).getD 1)
        (fun m => padCoordinate s (fun i => F i m) (Encodable.decode a)) n := by
  funext a d
  change padCoordinate s (fun i => divisibilityLift (D i) (F i) n) (Encodable.decode a) = _
  generalize Encodable.decode (α := ι) a = z
  cases z <;> simp [padCoordinate, ShiftLawSpec.divisibilityLift]

private theorem descendProduct {E G : Type} [MeasurableSpace E] [StandardBorelSpace E]
    [MeasurableSpace G] [StandardBorelSpace G]
    (f : E → G) (g : G → E) (hf : Measurable f) (hg : Measurable g)
    (h : Function.LeftInverse g f) (μ : ProcessLaw E)
    (hp : ConditionalLawSpec.hasConditionalProductValue.{0, 0} (μ.map (symbolCoding f))) :
    ConditionalLawSpec.hasConditionalProductValue.{0, 0} μ := by
  have hm : (μ.map (symbolCoding f)).map (symbolCoding g) = μ := by
    rw [map_map μ (measurableCode hf) (measurableCode hg)]
    rw [show symbolCoding g ∘ symbolCoding f = id from funext fun x => funext fun j => h (x j)]
    exact ProbabilityMeasure.toMeasure_injective
      ((ProbabilityMeasure.toMeasure_map _).trans Measure.map_id)
  rw [← hm]
  exact KernelRecovery.siteMap.{0, 0, 0} _ g hg hp

theorem mixedMarkedTransfer_conditional
    (hAlg : ApproxBSpec.phaseApproximationStatement.{u})
    (hBool : MovingTestsSpec.movingBooleanTestsStatement)
    (hComp : MovingTestsSpec.movingComparisonsStatement) :
    mixedMarkedTransferStatement.{u} := by
  intro hP ι _ N hN s F D hF default μ hμ
  let := Encodable.ofCountable ι
  let f (x : profiniteIntValue × ℝ × ((i : ι) → Alphabet (s i))) :=
    (x.1, x.2.1, pad s x.2.2)
  let g (x : profiniteIntValue × ℝ × ((a : ℕ) → ℕ+ → PaddedAlphabet s a)) :=
    (x.1, x.2.1, readPadded s x.2.2)
  have hf : Continuous f :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk ((continuousPad s).comp continuous_snd.snd))
  have hg : Continuous g :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk
      ((continuousReadPadded s).comp continuous_snd.snd))
  have hgf : Function.LeftInverse g f := by
    intro x
    change (x.1, x.2.1, readPadded s (pad s x.2.2)) = x
    rw [readPadded_pad]
  apply descendProduct f g hf.measurable hg.measurable hgf μ
  refine ArithmeticShiftLaws.phaseTransfer hP (E := PaddedAlphabet s) N hN
    (fun j a n => padCoordinate s (fun i => F j i n) (Encodable.decode a))
    (fun a _ => (Encodable.decode a |>.map D).getD 1)
    (fun a => paddedApproximation s hBool
      (fun i => mixedRowApproximation hAlg hBool hComp (hF i)) (Encodable.decode a))
    (pad s default) _ ?_
  obtain ⟨φ, hφ, hNφ, hμ⟩ := hμ
  refine ⟨φ, hφ, hNφ, ?_⟩
  apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ (continuousCode hf)).congr
  intro j
  simp only [Function.comp_apply, ShiftLawSpec.expandedMarkedEmpiricalLaw, empiricalMap f hf.measurable]
  refine congrArg (fun T => ShiftLimits.ProcessSpec.empiricalLaw T (N (φ j))) ?_
  funext z
  by_cases hz : 0 < z
  · simp only [Function.comp_apply, CoreSpec.signedExtension, ite_eq_left hz, f, padLifts]
  · simp only [Function.comp_apply, CoreSpec.signedExtension, ite_eq_right hz, f]

theorem mixedOrdinaryTransfer_conditional
    (hAlg : ApproxBSpec.phaseApproximationStatement.{u})
    (hBool : MovingTestsSpec.movingBooleanTestsStatement)
    (hComp : MovingTestsSpec.movingComparisonsStatement) :
    mixedOrdinaryTransferStatement.{u} := by
  intro hP ι _ N hN s F D hF default μ hμ
  let := Encodable.ofCountable ι
  apply descendProduct (pad s) (readPadded s) (continuousPad s).measurable
    (continuousReadPadded s).measurable (readPadded_pad s) μ
  refine ArithmeticShiftLaws.ordinaryPhaseTransfer hP (E := PaddedAlphabet s) N hN
    (fun j a n => padCoordinate s (fun i => F j i n) (Encodable.decode a))
    (fun a _ => (Encodable.decode a |>.map D).getD 1)
    (fun a => paddedApproximation s hBool
      (fun i => mixedRowApproximation hAlg hBool hComp (hF i)) (Encodable.decode a))
    (pad s default) _ ?_
  obtain ⟨φ, hφ, hNφ, hμ⟩ := hμ
  refine ⟨φ, hφ, hNφ, ?_⟩
  apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ
    (continuousCode (continuousPad s))).congr
  intro j
  simp only [Function.comp_apply]
  rw [map_ordinary (pad s) (continuousPad s).measurable]
  refine congrArg (fun T => ShiftLawSpec.ordinaryEmpiricalLaw (pad s default) T (N (φ j))) ?_
  funext n
  exact padLifts s D (F (φ j)) n

end

end ArithmeticShiftLaws.BooleanTransfer

universe v8_closure_af19895ebfcba5f5_u0
theorem _root_.«ArithmeticShiftLaws».«BooleanTransfer».«mixedMarkedTransfer» : _root_.«ArithmeticShiftLaws».«BooleanTransferSpec».«mixedMarkedTransferStatement».{v8_closure_af19895ebfcba5f5_u0} :=
  @_root_.«ArithmeticShiftLaws».«BooleanTransfer».«mixedMarkedTransfer_conditional».{v8_closure_af19895ebfcba5f5_u0} (@_root_.«ArithmeticShiftLaws».«ApproxB».«phaseApproximation».{v8_closure_af19895ebfcba5f5_u0}) (@_root_.«ArithmeticShiftLaws».«MovingTests».«movingBooleanTests») (@_root_.«ArithmeticShiftLaws».«MovingTests».«movingComparisons»)
theorem _root_.«ArithmeticShiftLaws».«BooleanTransfer».«mixedOrdinaryTransfer» : _root_.«ArithmeticShiftLaws».«BooleanTransferSpec».«mixedOrdinaryTransferStatement».{v8_closure_af19895ebfcba5f5_u0} :=
  @_root_.«ArithmeticShiftLaws».«BooleanTransfer».«mixedOrdinaryTransfer_conditional».{v8_closure_af19895ebfcba5f5_u0} (@_root_.«ArithmeticShiftLaws».«ApproxB».«phaseApproximation».{v8_closure_af19895ebfcba5f5_u0}) (@_root_.«ArithmeticShiftLaws».«MovingTests».«movingBooleanTests») (@_root_.«ArithmeticShiftLaws».«MovingTests».«movingComparisons»)
