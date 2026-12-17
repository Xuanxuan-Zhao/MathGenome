import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AbstractMask
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexModel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RadialSeries
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TopLaw

open MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.ComplexAsMaskSpec

noncomputable section

open ShiftSpec ResidueSpec RadialSpec AbstractMaskSpec ComplexModelSpec
open ShiftLimits.ProcessSpec (circleHaar iid)
open ShiftLimits.LiftingSpec (rootSection uniformRoots)

def radialAmplitude (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (z : ProfiniteInt) : ℝ :=
  Real.exp ℓ * radialRadius B a z

/-- A phase on the live residues and the exact radius of the complex model. -/
def RepresentsRadialMask (M : ResidueMask) (B : Set Nat.Primes)
    (a : RadialLogWeights B) (ℓ : ℝ) (D : ProfiniteInt → Circle) : Prop :=
  (∀ z, (M.radius z : ℝ) = radialAmplitude B a ℓ z) ∧
    ∀ z (hz : 0 < M.radius z), M.livePhase ⟨z, hz⟩ = D z

def complexMaskStatement : Prop :=
  ∀ B a ℓ (D : ProfiniteInt → Circle), AdmissibleRadial B a → Measurable D →
    ∃ M : ResidueMask, RepresentsRadialMask M B a ℓ D

def liveMaskStatement : Prop :=
  ∀ M B a ℓ D, AdmissibleRadial B a → RepresentsRadialMask M B a ℓ D →
    residueHaar.real {z | 0 < M.radius z} = radialDensity B ∧
    0 < radialDensity B ∧
    ∀ z, ∀ (y : Path Circle) (h : ℤ),
      complexWord B a ℓ z y h ≠ 0 ↔ 0 < M.radius (translate h z)

def phaseMaskStatement : Prop :=
  ∃ (a : RadialLogWeights ∅) (M : ResidueMask),
    (∀ p, a p = 0) ∧ AdmissibleRadial ∅ a ∧
    RepresentsRadialMask M ∅ a 0 (fun _ => 1) ∧
    (∀ᵐ z ∂residueHaar, ∀ (y : Path Circle),
      complexWord ∅ a 0 z y = fun h => (y h : ℂ)) ∧
    ∀ χ w, ∃ M' : ResidueMask, RepresentsRadialMask M' ∅ a 0 (localFactor χ w) ∧
      ∀ᵐ z ∂residueHaar, M'.radius z = 1

/-- The law of the canonical top coefficient, with the actual position sample. -/
def complexTopLaw (m : TopLawSpec.PhaseModel) : ProbabilityMeasure Circle :=
  let μ : ProbabilityMeasure (ℝ × Circle) :=
    ⟨(PolynomialSpec.unitIntervalUniform : Measure ℝ).prod TopLawSpec.haar, inferInstance⟩
  μ.map (fun x => m.sampleTop x.1 x.2)

def fixedNoise : ProbabilityMeasure Circle := ⟨Measure.dirac 1, inferInstance⟩

def fixedNoiseStatement : Prop := NoiseSpec.stabilizer fixedNoise = {1}

def radialHaarJointLaw (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ) :
    ProbabilityMeasure (ProfiniteInt × Path ℂ) :=
  let μ : ProbabilityMeasure (ProfiniteInt × Path Circle) :=
    ⟨residueHaar.prod (iid circleHaar : Measure (Path Circle)), inferInstance⟩
  μ.map (fun x => (x.1, complexWord B a ℓ x.1 x.2))

def haarMaskIntegrationStatement : Prop :=
  ∀ M B a ℓ D, RepresentsRadialMask M B a ℓ D →
    radialHaarJointLaw B a ℓ = haarMaskJointLaw M ∧
    (radialHaarJointLaw B a ℓ).map Prod.snd = complexModelLaw (.nonzero B a ℓ .haar)

/-- Evaluate the complex model using iid innovations, keeping separate the residue
and polynomial inputs. The phase is the original phase, even at erased sites. -/
def radialLiftWord (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (χ : ModelCharacter) (w : Phase) (r : Positive) (b : MaskBackground)
    (v : Path (Circle × Circle)) : Path ℂ :=
  complexWord B a ℓ b.1 (fun h =>
    rootSection r (localFactorPath χ w b.1 h * b.2 h * (v h).1) * (v h).2)

/-- Independent noise and uniform root tags at each site, conditional on the
source model's residue and polynomial. -/
def radialLiftKernel (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (χ : ModelCharacter) (w : Phase) (r : Positive) (ρ : ProbabilityMeasure Circle) :
    Kernel MaskBackground (Path ℂ) :=
  let ν : ProbabilityMeasure (Circle × Circle) :=
    ⟨(ρ : Measure Circle).prod (uniformRoots r : Measure Circle), inferInstance⟩
  (Kernel.id ×ₖ Kernel.const MaskBackground (iid ν : Measure (Path (Circle × Circle)))).map
    (fun p => radialLiftWord B a ℓ χ w r p.1 p.2)

def radialLiftKernelStatement : Prop :=
  ∀ M B a ℓ χ w r (ρ : MaskNoise), RepresentsRadialMask M B a ℓ (localFactor χ w) →
    radialLiftKernel B a ℓ χ w r ρ.val = maskPathKernel M r ρ

/-- Draw the original position and angles, retaining the resulting polynomial
and its leading difference along with the independent Haar residue. -/
def sourceBackground (m : TopLawSpec.PhaseModel) :
    ProbabilityMeasure (Circle × MaskBackground) :=
  letI : IsProbabilityMeasure m.angleMeasure :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let μ : ProbabilityMeasure ((ℝ × (Fin m.angleCount → ℝ)) × ProfiniteInt) :=
    ⟨((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod m.angleMeasure).prod
      residueHaar, inferInstance⟩
  μ.map (fun x => ((m.coordinates x.1.1 x.1.2).1, x.2, m.path x.1.1 x.1.2))

def sourceBackgroundStatement : Prop :=
  ∀ m, (sourceBackground m : Measure (Circle × MaskBackground)) =
    (complexTopLaw m : Measure Circle) ⊗ₘ maskBackgroundKernel m.degree

/-- Add the complex path to the residue and polynomial of the source model. -/
def radialLiftJoint (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (χ : ModelCharacter) (w : Phase) (r : Positive) (ρ : ProbabilityMeasure Circle)
    (m : TopLawSpec.PhaseModel) : Measure (Circle × (MaskBackground × Path ℂ)) :=
  ((sourceBackground m : Measure _) ⊗ₘ
    ((radialLiftKernel B a ℓ χ w r ρ).comap Prod.snd measurable_snd)).map
      (MeasurableEquiv.prodAssoc : (Circle × MaskBackground) × Path ℂ ≃ᵐ _)

/-- Freeze the last coefficient and use independent Haar lower coefficients
and residue, followed by the original root and radial observation rule. -/
def radialLiftFrozenJoint (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (χ : ModelCharacter) (w : Phase) (r : Positive) (ρ : ProbabilityMeasure Circle)
    (k : ℕ) (t : Circle) : Measure (MaskBackground × Path ℂ) :=
  ((residueHaar.prod (Measure.pi fun _ : Fin k => (circleHaar : Measure Circle))).map
      (fun p : ProfiniteInt × (Fin k → Circle) => (p.1, maskedPolynomial t p.2))) ⊗ₘ
    radialLiftKernel B a ℓ χ w r ρ

def radialLiftMaskIntegrationStatement : Prop :=
  ∀ M B a ℓ χ w r (ρ : MaskNoise), RepresentsRadialMask M B a ℓ (localFactor χ w) →
    (∀ m, radialLiftJoint B a ℓ χ w r ρ.val m =
      (maskJointLaw M r ρ m.degree (complexTopLaw m) : Measure _)) ∧
    ∀ k t, radialLiftFrozenJoint B a ℓ χ w r ρ.val k t = frozenMaskJointKernel M r ρ k t

def complexMaskObservationStatement : Prop :=
  ∀ B a ℓ χ w r,
    (∀ t η, (radialLiftJoint B a ℓ χ w r fixedNoise (.fixed t η)).map
      (fun x => x.2.2) =
        (complexModelLaw (.nonzero B a ℓ (.fixed r χ w t η)) : Measure _)) ∧
    ∀ d β ρ, (radialLiftJoint B a ℓ χ w r ρ (.moving d β)).map
      (fun x => x.2.2) =
        (complexModelLaw (.nonzero B a ℓ (.moving r χ w d β ρ)) : Measure _)


/-- The nonzero branches of the complex classification are observed mask laws. -/
def complexModelUsesMaskStatement : Prop :=
  ∀ B a ℓ p, IsAdmissibleComplexModel (.nonzero B a ℓ p) →
    match p with
    | .haar => ∃ M, RepresentsRadialMask M B a ℓ (fun _ => 1) ∧
        complexModelLaw (.nonzero B a ℓ p) = haarMaskLaw M
    | .fixed r χ w t η => ∃ M, ∃ (ρ : MaskNoise),
        RepresentsRadialMask M B a ℓ (localFactor χ w) ∧ ρ.val = fixedNoise ∧
        complexModelLaw (.nonzero B a ℓ p) = maskLaw M r ρ 0 (complexTopLaw (.fixed t η))
    | .moving r χ w d β ρ => ∃ M, ∃ (σ : MaskNoise),
        RepresentsRadialMask M B a ℓ (localFactor χ w) ∧ σ.val = ρ ∧
        complexModelLaw (.nonzero B a ℓ p) =
          maskLaw M r σ (TopLawSpec.PhaseModel.degree (.moving d β))
            (complexTopLaw (.moving d β))


/-- Every translated site of the observed complex law has the same live probability. -/
def complexModelLiveDensityStatement : Prop :=
  ∀ B a ℓ p, IsAdmissibleComplexModel (.nonzero B a ℓ p) → ∀ h : ℤ,
    (complexModelLaw (.nonzero B a ℓ p) : Measure (Path ℂ)).real
      {x | x h ≠ 0} = radialDensity B

/-- The empty bad-prime set and zero radial logarithms specialize the
complex law to the original circle law embedded in the complex path space. -/
def phaseModelEmptyMaskStatement : Prop :=
  ∀ p : PhaseModelSpec.PhaseModelData,
    complexModelLaw (.nonzero ∅ (fun _ => 0) 0 p) =
      (PhaseModelSpec.phaseModelLaw p).map (fun y h => (y h : ℂ))

end
end ComplexShiftLimits.ComplexAsMaskSpec
