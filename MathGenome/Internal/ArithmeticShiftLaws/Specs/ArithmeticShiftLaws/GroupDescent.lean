import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.KernelRecovery
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory Set
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec
open ComplexShiftLimits.ConditionOnKernel.Specs (pathProduct)

namespace ArithmeticShiftLaws.GroupDescentSpecs

universe u v w z r

variable {E : Type u} {G : Type r} {F : G → Type w}
  [MeasurableSpace E] [∀ g, MeasurableSpace (F g)]

/-- Group observations at every time. With fractions in `[0,1)`, the index
`(j,g)` represents the single rational position `j+g`. -/
def groups (b : (g : G) → E → F g) (x : Path E) (p : ℤ × G) : F p.2 :=
  b p.2 (x p.1)

/-- The one-block law determines the conditional law of each group by projection. -/
def GroupProduct (ν : ProcessLaw E) (b : (g : G) → E → F g)
    (k : Path E → Path (ProbabilityMeasure E)) : Prop :=
  let P : Measure (Path E) := ν
  IsConditionalLaw P (kernelField P k) (groups b)
      (fun x => (pathProduct k x).map (groups b)) ∧
    ∀ᵐ x ∂P, ((pathProduct k x).map (groups b) : Measure ((p : ℤ × G) → F p.2)) =
      Measure.infinitePi (fun p : ℤ × G => ((k x p.1).map (b p.2) : Measure (F p.2)))

/-- Descent on a stationary realization from a zero-rate background to the
observed Pinsker factor. The site products and the factorization of each block
law together express independence of the distinct time/group pairs. -/
def Descent : Prop :=
  ∀ {Ω : Type z} {A : Type v} {E : Type u} {G : Type r} {F : G → Type w}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E] [Countable G]
    [∀ g, MeasurableSpace (F g)] [∀ g, MeasurableSpace.CountablyGenerated (F g)]
    (p : ProbabilityMeasure Ω) (B : Ω → Path A) (X : Ω → Path E)
    (b : (g : G) → E → F g) (K : Ω → Path (ProbabilityMeasure E)),
    Measurable B → Measurable X → (∀ g, Measurable (b g)) →
    Stationary (p.map (fun x => pairPaths (B x) (X x))) → processEntropy (p.map B) = 0 →
    RecoveryBridgeSpecs.RealizationProduct (p : Measure Ω) B X K →
    (∀ᵐ x ∂(p : Measure Ω), ∀ j, iIndepFun b (K x j : Measure E)) →
    ∃ k : Path E → Path (ProbabilityMeasure E),
      KernelRecoverySpecs.RecoveredKernel (p.map X) k ∧
      K =ᵐ[(p : Measure Ω)] k ∘ X ∧ GroupProduct (p.map X) b k

/-- A sitewise Borel map or projection uses the Pinsker field of the resulting
observations. The input letter is the product of the original group alphabets. -/
def SitewiseDescent : Prop :=
  ∀ {Ω : Type z} {A : Type v} {G : Type r} {H : Type r}
    {D : G → Type u} {F : H → Type w}
    [MeasurableSpace Ω] [MeasurableSpace A] [StandardBorelSpace A]
    [∀ g, MeasurableSpace (D g)] [StandardBorelSpace ((g : G) → D g)]
    [Countable H] [∀ h, MeasurableSpace (F h)] [∀ h, StandardBorelSpace (F h)]
    (p : ProbabilityMeasure Ω) (B : Ω → Path A) (X : Ω → Path ((g : G) → D g))
    (f : H → G), Function.Injective f → ∀ (c : (h : H) → D (f h) → F h),
    (∀ h, Measurable (c h)) → Measurable B → Measurable X →
    Stationary (p.map (fun x => pairPaths (B x) (X x))) → processEntropy (p.map B) = 0 →
    ∀ K : Ω → Path (ProbabilityMeasure ((g : G) → D g)),
    RecoveryBridgeSpecs.RealizationProduct (p : Measure Ω) B X K →
    (∀ᵐ x ∂(p : Measure Ω), ∀ j,
      iIndepFun (fun g (a : (g : G) → D g) => a g) (K x j : Measure ((g : G) → D g))) →
    let Y (x : Ω) (j : ℤ) (h : H) := c h (X x j (f h))
    ∃ k : Path ((h : H) → F h) → Path (ProbabilityMeasure ((h : H) → F h)),
      KernelRecoverySpecs.RecoveredKernel (p.map Y) k ∧
      (∀ᵐ x ∂(p : Measure Ω), ∀ j, k (Y x) j = (K x j).map (fun a h => c h (a (f h)))) ∧
      GroupProduct (p.map Y) (fun h a => a h) k

/-- The full tuple of readings belonging to a group. -/
def groupProjection {I : Type*} {G : Type*} {D : I → Type*}
    (label : I → G) (g : G) (a : (i : I) → D i) (i : {i // label i = g}) : D i :=
  a i

/-- Each finite prefix may have its own stationary zero-rate background.
The same group can occur in arbitrarily many readings of the full vector. -/
def CountableDescent : Prop :=
  ∀ {D : ℕ → Type u} {G : Type r} [Countable G] [∀ i, MeasurableSpace (D i)]
    [∀ i, StandardBorelSpace (D i)] (label : ℕ → G) (ν : ProcessLaw ((i : ℕ) → D i)),
    Stationary ν →
    (∀ n : ℕ, ∃ (A : Type v) (mA : MeasurableSpace A) (_ : @StandardBorelSpace A mA)
      (μ : ProcessLaw (A × PrefixProductSpecs.Prefix D n))
      (K : Path (A × PrefixProductSpecs.Prefix D n) →
        Path (ProbabilityMeasure (PrefixProductSpecs.Prefix D n))),
      secondProcessMarginal μ = ν.map (PrefixProductSpecs.prefixPath n) ∧
      ConditionalLawSpec.isConditionalProductJoiningValue μ K ∧
      ∀ᵐ x ∂(μ : Measure (Path (A × PrefixProductSpecs.Prefix D n))), ∀ j,
        iIndepFun (groupProjection (D := fun i : Fin n => D i) (fun i => label i))
          (K x j : Measure (PrefixProductSpecs.Prefix D n))) →
    ∃ k : Path ((i : ℕ) → D i) → Path (ProbabilityMeasure ((i : ℕ) → D i)),
      KernelRecoverySpecs.RecoveredKernel ν k ∧ GroupProduct ν (groupProjection label) k

end ArithmeticShiftLaws.GroupDescentSpecs
