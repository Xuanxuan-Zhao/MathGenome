import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskStationary

open MeasureTheory
open scoped ENNReal

namespace ComplexShiftLimits.MaskPredictionSpec

open AbstractMaskSpec EntropySpec MaskStationarySpec ResidueSpec
open ShiftLimits.ProcessSpec (Path ProcessLaw pairPaths secondProcessMarginal)
open ZeroBackgroundSpec (profiniteResiduePath)

noncomputable section

/-- Recode the sampled background and observation as a joint process. -/
def rootedPath (x : MaskBackground × Path ℂ) : Path ((ProfiniteInt × Circle) × ℂ) :=
  pairPaths (maskBackgroundPath x.1) x.2

def haarPath (x : ProfiniteInt × Path ℂ) : Path (ProfiniteInt × ℂ) :=
  pairPaths (profiniteResiduePath x.1) x.2

/-- The background path retains the shared residue at site zero and the
polynomial at every site. -/
def rootedK (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise)
    (x : Path ((ProfiniteInt × Circle) × ℂ)) (h : ℤ) : ProbabilityMeasure ℂ :=
  ⟨maskSiteKernel M r ρ h ((x 0).1.1, fun i => (x i).1.2), inferInstance⟩

def haarK (M : ResidueMask) (x : Path (ProfiniteInt × ℂ)) (h : ℤ) :
    ProbabilityMeasure ℂ :=
  ⟨haarMaskSiteKernel M h (x 0).1, inferInstance⟩

def Conclusions {A : Type*} [MeasurableSpace A] (μ : ProcessLaw (A × ℂ))
    (K : Path (A × ℂ) → Path (ProbabilityMeasure ℂ)) (ν : ProcessLaw ℂ) : Prop :=
  let P : Measure (Path (A × ℂ)) := μ
  let X : Path (A × ℂ) → Path ℂ := fun x h => (x h).2
  secondProcessMarginal μ = ν ∧
    kernelField P K = remotePast P X ∧
    kernelField P K = remoteFuture P X ∧
    kernelField P K = twoSidedTail P X ∧
    IsPinskerField μ (MeasurableSpace.comap X inferInstance) (kernelField P K) ∧
    (∀ J : Finset ℤ, IsConditionalLaw P (observedField P X (↑J : Set ℤ)ᶜ)
      (fun x (j : J) => X x j) (finiteKernelProduct K J)) ∧
    (∀ (J : Finset ℤ) (hJ : J.Nonempty),
      IsConditionalLaw P (observedField P X {i | i < J.min' hJ})
        (fun x (j : J) => X x j) (finiteKernelProduct K J))

def rootedEntropy (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) : ℝ≥0∞ :=
  residueHaar {z | 0 < M.radius z} *
    (ENNReal.ofReal (Real.logb 2 (r : ℕ)) + atomicEntropy ρ.val)

def PointNoise (ρ : MaskNoise) : Prop :=
  ∃ z : Circle, (ρ.val : Measure Circle) = Measure.dirac z

def Rooted : Prop :=
  ∀ (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k : ℕ) (τ : ProbabilityMeasure Circle),
    let ν := maskLaw M r ρ k τ
    Conclusions ((maskJointLaw M r ρ k τ).map (rootedPath ∘ Prod.snd)) (rootedK M r ρ) ν ∧
    processEntropy ν = rootedEntropy M r ρ ∧
    (processEntropy ν = 0 ↔ r = 1 ∧ PointNoise ρ)

def Frozen : Prop :=
  ∀ (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k : ℕ) (t : Circle),
    let ν := frozenMaskLaw M r ρ k t
    let joint : ProbabilityMeasure (MaskBackground × Path ℂ) :=
      ⟨frozenMaskJointKernel M r ρ k t, inferInstance⟩
    Conclusions (joint.map rootedPath) (rootedK M r ρ) ν ∧
    processEntropy ν = rootedEntropy M r ρ ∧
    (processEntropy ν = 0 ↔ r = 1 ∧ PointNoise ρ)

def Haar : Prop :=
  ∀ M : ResidueMask,
    Conclusions ((haarMaskJointLaw M).map haarPath) (haarK M) (haarMaskLaw M) ∧
    processEntropy (haarMaskLaw M) = ⊤

end
end ComplexShiftLimits.MaskPredictionSpec
