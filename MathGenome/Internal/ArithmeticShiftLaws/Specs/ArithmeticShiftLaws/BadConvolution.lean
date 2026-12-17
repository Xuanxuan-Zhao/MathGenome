import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Erasure
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.OddBits
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ShiftLaw

open Filter MeasureTheory
open ShiftLimits.ProcessSpec
open ComplexShiftLimits.EntropySpec (conditionalEntropyBits)
open scoped Topology

namespace ArithmeticShiftLaws.BadConvolutionSpec

noncomputable section

/-- The two bits of a letter have weights one and two, respectively. -/
def letter (lo hi : Bool) : Fin 4 :=
  ⟨lo.toNat + 2 * hi.toNat, by cases lo <;> cases hi <;> decide⟩

def pairCode (x : Path Bool) : Path (Fin 4) :=
  fun j => letter (x (j + 1)) (x j)

def pairRow (b : ℕ → Bool) : ℕ → Fin 4 :=
  fun n => letter (b (n + 1)) (b n)

def filterKernel (n : ℕ) : ℕ :=
  CoreSpec.pointMass 1 n + 2 * CoreSpec.pointMass 2 n

/-- The value lies in four symbols since the kernel has only weights one and two. -/
def convolutionRow (b : ℕ → Bool) (n : ℕ) : Fin 4 :=
  Fin.ofNat 4 (CoreSpec.dirichletConvolution filterKernel (fun k => (b k).toNat) n)

/-- A true parity mark means that the sampling centre is even. -/
def evenAt (r : Bool) (j : ℤ) : Bool :=
  if j % 2 = 0 then r else !r

def convolutionCode (p : Bool × Path Bool) : Path (Fin 4) :=
  fun j => letter (p.2 j) (evenAt p.1 j && p.2 (j - 2))

def fairBit : ProbabilityMeasure Bool :=
  ⟨ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩, inferInstance⟩

def bitLaw : ProcessLaw Bool := iid fairBit

def markedBitLaw : ProbabilityMeasure (Bool × Path Bool) :=
  ⟨(fairBit : Measure Bool).prod (bitLaw : Measure (Path Bool)), inferInstance⟩

def pairLaw : ProcessLaw (Fin 4) := bitLaw.map pairCode

def convolutionLaw : ProcessLaw (Fin 4) := markedBitLaw.map convolutionCode

def fullShiftLimit {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace (Path E)] (default : E) (b : ℕ → E) (ν : ProcessLaw E) : Prop :=
  Tendsto (fun N : ℕ => ShiftLawSpec.ordinaryEmpiricalLaw default b
    ⟨N + 1, Nat.succ_pos N⟩) atTop (𝓝 ν)

def prediction (ν : ProcessLaw (Fin 4)) : ℝ :=
  conditionalEntropyBits (ν : Measure (Path (Fin 4))) (ErasureSufficesSpecs.siteField (Set.Iio 0))
    (fun x => x 0)

def erasure (ν : ProcessLaw (Fin 4)) : ℝ :=
  conditionalEntropyBits (ν : Measure (Path (Fin 4))) (ErasureSufficesSpecs.siteField ({0}ᶜ))
    (fun x => x 0)

def PairShiftLimit : Prop :=
  ∀ (b : ℕ → Bool), OddBitsSpec.HasFairWords b OddBitsSpec.ordinaryStart →
    ∀ default, fullShiftLimit default (pairRow b) pairLaw

def PairGeneratesBitSystem : Prop :=
  ∃ decode : Path (Fin 4) → Path Bool,
    Measurable pairCode ∧ Measurable decode ∧
    Function.LeftInverse decode pairCode ∧
    (∀ x, pairCode (shift x) = shift (pairCode x)) ∧ (∀ y, decode (shift y) = shift (decode y))

def PairEntropies : Prop :=
  Stationary pairLaw ∧ prediction pairLaw = 1 ∧ erasure pairLaw = 0

def KernelMultiplicative : Prop := CoreSpec.IsMultiplicative filterKernel

def ConvolutionValues : Prop :=
  ∀ (b : ℕ → Bool) (n : ℕ), 0 < n →
    (convolutionRow b n).val =
      CoreSpec.dirichletConvolution filterKernel (fun k => (b k).toNat) n ∧
    convolutionRow b n = letter (b n) (decide (2 ∣ n) && b (n / 2))

def ConvolutionShiftLimit : Prop :=
  ∀ (b : ℕ → Bool), (∀ r, OddBitsSpec.HasFairWords b (OddBitsSpec.parityStart r)) →
    (∀ n : ℕ, 4 < n → 2 ∣ n → b (n / 2) = b (n - 2)) →
    ∀ default, fullShiftLimit default (convolutionRow b) convolutionLaw

/-- On the product realization the parity and every past bit are recovered
from the strict past. The other sites also recover the bit at zero on the
even branch. The entropy calculation specifies the uncertainty on the odd branch. -/
def ConvolutionRecovery : Prop :=
  ∃ (readParity : (Set.Iio (0 : ℤ) → Fin 4) → Bool),
    Measurable readParity ∧
    (∀ᵐ p ∂(markedBitLaw : Measure _),
      readParity (ErasureSufficesSpecs.restrictSites (Set.Iio 0) (convolutionCode p)) = p.1) ∧
    (∃ readBit : Fin 4 → Bool, Measurable readBit ∧
      ∀ p j, readBit (convolutionCode p j) = p.2 j) ∧
    (∃ readEvenBit : Fin 4 → Bool, Measurable readEvenBit ∧
      ∀ x : Path Bool, readEvenBit (convolutionCode (true, x) 2) = x 0) ∧
    ∀ (x y : Path Bool), (∀ j ≠ 0, x j = y j) →
      ∀ j ≠ 0, convolutionCode (false, x) j = convolutionCode (false, y) j

def ConvolutionEntropies : Prop :=
  Stationary convolutionLaw ∧ prediction convolutionLaw = 1 ∧ erasure convolutionLaw = 1 / 2

def BadConvolution : Prop :=
  ∀ first second : Bool, ∃ b : ℕ → Bool,
    b 1 = first ∧ b 2 = second ∧
    (∀ default, fullShiftLimit default b bitLaw) ∧
    (∀ default, fullShiftLimit default (convolutionRow b) convolutionLaw) ∧
    ¬ ErasureSufficesSpecs.ErasureEquality convolutionLaw ∧
    ¬ ConditionalLawSpec.hasConditionalProductValue.{0,0} convolutionLaw

abbrev letterType := type_of% @letter
abbrev pairCodeType := type_of% @pairCode
abbrev pairRowType := type_of% @pairRow
abbrev filterKernelType := type_of% @filterKernel
abbrev convolutionRowType := type_of% @convolutionRow
abbrev fairBitType := type_of% @fairBit
abbrev bitLawType := type_of% @bitLaw
abbrev markedBitLawType := type_of% @markedBitLaw
abbrev pairLawType := type_of% @pairLaw
abbrev convolutionLawType := type_of% @convolutionLaw
abbrev convolutionCodeType := type_of% @convolutionCode

end
end ArithmeticShiftLaws.BadConvolutionSpec
