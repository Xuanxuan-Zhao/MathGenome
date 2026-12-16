import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.Residual
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PolynomialSupport
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.ShiftEntropy
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.ArithmeticBase
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.InfiniteBackground
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.PolynomialEntropy

import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.InfiniteBackground
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PolynomialEntropy
open Filter MeasureTheory TopologicalSpace
open scoped Topology

namespace ShiftLimits

noncomputable section

private theorem shiftLimitAlong_map_symbols {E F : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace (Path E)]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace (Path F)]
    {rows : ℕ → Path E} {N : ℕ → ℕ+} {μ : ProcessLaw E}
    (hμ : IsShiftLimitAlong rows N μ) {f : E → F} (hf : Continuous f) :
    IsShiftLimitAlong (fun j i => f (rows j i)) N (μ.map (fun x i => f (x i))) := by
  let coding : Path E → Path F := fun x i => f (x i)
  have hc : Continuous coding :=
    continuous_pi fun i => hf.comp (continuous_apply i)
  have hemp (j : ℕ) : (empiricalLaw (rows j) (N j)).map coding =
      empiricalLaw (fun i => f (rows j i)) (N j) := by
    apply Subtype.ext
    exact Measure.map_map hc.measurable (measurable_shiftedRow _)
  refine ⟨hμ.1, ?_⟩
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ.2 hc
  change Tendsto _ atTop (𝓝 (μ.map coding))
  simpa only [hemp] using h

private abbrev BackgroundAlphabet : Bool → Type
  | false => Circle × Circle
  | true => Circle

local instance (b : Bool) : TopologicalSpace (BackgroundAlphabet b) := by
  cases b <;> infer_instance

local instance (b : Bool) : MetrizableSpace (BackgroundAlphabet b) := by
  cases b <;> infer_instance

local instance (b : Bool) : CompactSpace (BackgroundAlphabet b) := by
  cases b <;> infer_instance

local instance (b : Bool) : MeasurableSpace (BackgroundAlphabet b) := by
  cases b <;> infer_instance

local instance (b : Bool) : BorelSpace (BackgroundAlphabet b) := by
  cases b <;> infer_instance

private def backgroundRows (χ : LocalUniformity.ModelCharacter) (w : Phase)
    (t : ℕ → ℝ) (j : ℕ) : (b : Bool) → Path (BackgroundAlphabet b)
  | false => InfiniteBackgroundSpec.phasePairRow χ w
  | true => (Phase.twist (t j)).circleExtend

private def backgroundProduct (a : (b : Bool) → BackgroundAlphabet b) : Circle :=
  (a false).1 * (a false).2 * a true

private theorem continuous_backgroundProduct : Continuous backgroundProduct := by
  exact (((continuous_apply false).fst).mul ((continuous_apply false).snd)).mul
    (continuous_apply true)

private theorem summable_background_chordWeight {f : Phase} {N : ℕ → ℕ+}
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (d : PositivePowerData f N) :
    Summable (RotationTailData.chordWeight d.persistent) := by
  let weight (p : ℕ) := ‖(1 : ℂ) - (d.persistent p : ℂ)‖ ^ 2 / (p : ℝ)
  have hs : Summable (weight ∘ (Subtype.val : {p : ℕ // p.Prime} → ℕ)) :=
    (persistent_prime_distance hN d).1
  have h := (summable_subtype_iff_indicator (s := {p : ℕ | p.Prime}) (f := weight)).mp hs
  refine h.congr fun p => ?_
  by_cases hp : p.Prime
  · rw [Set.indicator_of_mem (show p ∈ {q : ℕ | q.Prime} from hp)]
    simp [RotationTailData.chordWeight, weight, hp]
  · rw [Set.indicator_of_notMem (show p ∉ {q : ℕ | q.Prime} from hp)]
    simp [RotationTailData.chordWeight, hp]

/-- The arithmetic background lemma using the entropy of the fixed pair
and the entropy theorem for stationary polynomial phases. -/
theorem arithmeticBase_conditional
    (fixedEntropy : InfiniteBackgroundSpec.entropyStatement)
    (polynomialEntropy : PolynomialEntropySpec.polynomialPhaseEntropyZeroStatement) :
    ArithmeticBaseSpec.arithmeticBaseStatement := by
  intro f N hN d
  refine ⟨residual_row_conditions hN d, ?_⟩
  intro ρ μ _ hμ
  let K := (N ∘ d.approximation.subsequence) ∘ ρ
  let t := d.approximation.frequency ∘ ρ
  let rows := backgroundRows d.approximation.character d.persistent t
  obtain ⟨φ, jointLaw, hφ, hjointLaw, hstationary, _⟩ :=
    exists_jointShiftLimit_subsequence rows K hμ.1
  have hcomponent (b : Bool) :
      IsShiftLimitAlong (fun j => rows (φ j) b) (K ∘ φ) (processMarginal b jointLaw) :=
    shiftLimitAlong_map_symbols hjointLaw (continuous_apply b)
  have hfixed : processEntropy (processMarginal false jointLaw) = 0 :=
    fixedEntropy d.approximation.character d.persistent (summable_background_chordWeight hN d)
      (K ∘ φ) _ (hcomponent false)
  have htwist : processEntropy (processMarginal true jointLaw) = 0 := by
    obtain ⟨k, hk⟩ := exists_nat_gt d.approximation.bound
    have hlim := hcomponent true
    have hsupport := ae_polynomialPhase_of_twist_shiftLimit d.approximation.bound k
      (t ∘ φ) (K ∘ φ) (processMarginal true jointLaw) hk
      (fun j => (d.approximation.bounds (ρ (φ j))).1) hlim
    refine polynomialEntropy k _ (stationary_of_isShiftLimitAlong _ _ _ hlim) ?_
    filter_upwards [hsupport] with x hx
    simpa only [mul_comm] using (exists_polynomialPhasePath_iff k x).mp hx
  have hzero : EntropySpec.processEntropy jointLaw = 0 := by
    refine processEntropyJoiningZero jointLaw hstationary ?_
    intro b
    cases b
    · exact hfixed
    · exact htwist
  let mulPath : Path ((b : Bool) → BackgroundAlphabet b) → Path Circle :=
    fun x i => backgroundProduct (x i)
  have hmulLimit : IsShiftLimitAlong
      (fun j => (powerBackground d (ρ (φ j))).circleExtend) (K ∘ φ) (jointLaw.map mulPath) :=
    shiftLimitAlong_map_symbols hjointLaw continuous_backgroundProduct
  have heq : jointLaw.map mulPath = μ :=
    tendsto_nhds_unique hmulLimit.2 (hμ.2.comp hφ.tendsto_atTop)
  have hfactor := processEntropyFactorLe jointLaw hstationary mulPath
    (continuous_pi fun i => continuous_backgroundProduct.comp (continuous_apply i)).measurable
    (ae_of_all _ fun _ => rfl)
  rw [heq, hzero] at hfactor
  exact le_antisymm hfactor bot_le

end

end ShiftLimits

theorem _root_.«ShiftLimits».«arithmeticBase» : _root_.«ShiftLimits».«ArithmeticBaseSpec».«arithmeticBaseStatement» :=
  @_root_.«ShiftLimits».«arithmeticBase_conditional» (@_root_.«ShiftLimits».«InfiniteBackground».«entropy») (@_root_.«ShiftLimits».«polynomialPhaseEntropyZero»)
