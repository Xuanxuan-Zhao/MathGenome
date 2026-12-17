import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointTests
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CommonLive
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.GeneralRadius

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ComplexShiftLimits.CommonCorrectionSpec

open ShiftSpec ResidueSpec PowerCorrectionSpec CorrectionLimitSpec JointTestSpec

noncomputable section
open Classical

/-- Take the character on the common live set, including coordinates of exponent zero. -/
def liveProduct {ι : Type*} [Fintype ι] (v : ι → ℤ) (x : ι → ℂ) : ℂ :=
  if ∀ i, x i ≠ 0 then ((∏ i, CommonLiveSpec.unitPart (x i) ^ v i : Circle) : ℂ)
  else 0

def multiplier {ι : Type*} [Fintype ι] (f : ι → Positive → ℂ) (v : ι → ℤ)
    (n : Positive) : ℂ :=
  liveProduct v (fun i => extendPrimePowers (canonicalCorrection (f i)) n)

def residueMultiplier {ι : Type*} [Fintype ι] (f : ι → Positive → ℂ) (v : ι → ℤ)
    (z : ProfiniteInt) : ℂ :=
  liveProduct v (fun i => residueCorrection (canonicalCorrection (f i)) z)

def multiplierTable {ι : Type*} [Fintype ι] (f : ι → Positive → ℂ) (v : ι → ℤ) :
    PrimePowerTable :=
  fun p k => liveProduct v (fun i => canonicalCorrection (f i) p k)

/-- All entries are retained. The hypothesis applies after deleting zero modulus words. -/
def RetainedModulusWords {ι : Type*} (f : ι → Positive → ℂ) : Prop :=
  ∀ i, (∃ μ, IsFullShiftLimit (extend (fun n => ‖f i n‖)) μ) ∧
    ¬ ModulusWordTendsToZero (f i)

def factorizationStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] (f : ι → Positive → ℂ),
    (∀ i, IsMultiplicative (f i)) → RetainedModulusWords f →
    ∀ v : ι → ℤ,
      IsMultiplicative (maskedCharacter f v) ∧
      ∀ n : Positive, maskedCharacter f v n =
        multiplier f v n * (phaseCharacter (fun i => canonicalPhase (f i)) v n.val : ℂ)

def approximationStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] (f : ι → Positive → ℂ),
    (∀ i, IsMultiplicative (f i)) → RetainedModulusWords f →
    ∀ (v : ι → ℤ) (H : Finset ℤ) {ε : ℝ}, 0 < ε →
      ∃ D₀ : ℕ, ∀ D ≥ D₀, ∃ K₀ : ℕ, ∀ K ≥ K₀,
        (∃ F : ((p : primesThrough D) → ZMod (p.val.val ^ K)) → ℤ → ℂ × Bool,
          ∀ z h, F (fun p => residue (p.val.val ^ K) z) h =
            observation (cappedCorrection (multiplierTable f v) D K (translate h z))) ∧
        (∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N, (uniformPrefix ⟨N, hN⟩ : Measure ℕ).real
          {n | ∃ h ∈ H, observation (extend (multiplier f v) ((n : ℤ) + h)) ≠
            observation (cappedCorrection (multiplierTable f v) D K
              (translate h (n : ProfiniteInt)))} < ε) ∧
        residueHaar.real
          {z | ∃ h ∈ H, observation (residueMultiplier f v (translate h z)) ≠
            observation (cappedCorrection (multiplierTable f v) D K (translate h z))} < ε

/-- The nonzero event of the masked character is the common live event. -/
def densityStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] (f : ι → Positive → ℂ),
    (∀ i, IsMultiplicative (f i)) → RetainedModulusWords f →
    ∀ v : ι → ℤ, ∃ δ > (0 : ℝ), ∀ h : ℤ,
      residueHaar.real {z | ∀ i, residueCorrection (canonicalCorrection (f i))
        (translate h z) ≠ 0} = δ ∧
      Tendsto (fun N : ℕ => if hN : 0 < N then
        (uniformPrefix ⟨N, hN⟩ : Measure ℕ).real
          {n | extend (maskedCharacter f v) ((n : ℤ) + h) ≠ 0} else 0) atTop (𝓝 δ)

/-- Adjoin the multiplier and live indicator to any joint ordinary limit retaining the
actual residues. The first component can contain the phase word and any other marks. -/
def adjoinStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] (f : ι → Positive → ℂ),
    (∀ i, IsMultiplicative (f i)) → RetainedModulusWords f →
    ∀ (v : ι → ℤ) {A : Type} [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A]
      [BorelSpace A] (N : ℕ → Positive) (x : ℕ → ℕ → A)
      (μ : ProbabilityMeasure (A × ProfiniteInt)),
      Tendsto (fun j => (N j : ℕ)) atTop atTop →
      Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ => (x j n, (n : ProfiniteInt))))
        atTop (𝓝 μ) →
      Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ =>
        ((x j n, (n : ProfiniteInt)), fun h : ℤ =>
          let c := extend (multiplier f v) ((n : ℤ) + h)
          (c, if c = 0 then (0 : ℝ) else 1))))
        atTop (𝓝 (μ.map fun y =>
          (y, fun h : ℤ =>
            let c := residueMultiplier f v (translate h y.2)
            (c, if c = 0 then (0 : ℝ) else 1))))

/-- Replace the completely multiplicative character word by its masked word in
a joint limit, using the multiplier at the very same residue and site. -/
def maskedLimitStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] (f : ι → Positive → ℂ),
    (∀ i, IsMultiplicative (f i)) → RetainedModulusWords f →
    ∀ (v : ι → ℤ) {A : Type} [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A]
      [BorelSpace A] (N : ℕ → Positive) (x : ℕ → ℕ → A)
      (μ : ProbabilityMeasure ((A × Path Circle) × ProfiniteInt)),
      let F := phaseCharacter (fun i => canonicalPhase (f i)) v
      Tendsto (fun j => (N j : ℕ)) atTop atTop →
      Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ =>
        ((x j n, ShiftLimits.ProcessSpec.shiftedRow F.circleExtend n), (n : ProfiniteInt))))
        atTop (𝓝 μ) →
      Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ =>
        ((x j n, (n : ProfiniteInt)), ShiftLimits.ProcessSpec.shiftedRow
          (extend (maskedCharacter f v)) n)))
        atTop (𝓝 (μ.map fun y =>
          ((y.1.1, y.2), fun h : ℤ => residueMultiplier f v (translate h y.2) * (y.1.2 h : ℂ))))

abbrev liveProductType := type_of% @liveProduct
abbrev multiplierType := type_of% @multiplier
abbrev residueMultiplierType := type_of% @residueMultiplier
abbrev multiplierTableType := type_of% @multiplierTable
abbrev RetainedModulusWordsType := type_of% @RetainedModulusWords

end
end ComplexShiftLimits.CommonCorrectionSpec
