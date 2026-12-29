import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.DiagonalWavefront
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C04_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C05_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestComparison

noncomputable section
open TopologicalSpace JointAnalysis.AN07
open JointAnalysis.AN11.Expected (IsPullbackLimit ProductLimit singularSupportValue)
namespace JointExpansions.AN19.GraphSeparation

variable {n m : ℕ} {U : Opens (E n)} {V : Opens (E m)}

def flat (A : Kernel U) : DistributionSpace (productOpen U U) :=
  A.comp (pullTest ℂ (splitCoords n n).symm (fun z h => by
    change splitCoords n n ((splitCoords n n).symm z) ∈ kernelDomain U at h
    rwa [ContinuousLinearEquiv.apply_symm_apply] at h))

/-- Coordinates ((x,w),(y,z)) retain the outer variables first. -/
def left (n m : ℕ) (p : E ((n+m)+(n+m))) :=
  let s := splitCoords (n+m) (n+m) p
  (splitCoords n n).symm ((splitCoords n m s.1).1,(splitCoords n m s.2).1)

def right (n m : ℕ) (p : E ((n+m)+(n+m))) :=
  let s := splitCoords (n+m) (n+m) p
  (splitCoords m m).symm ((splitCoords n m s.2).2,(splitCoords n m s.1).2)

/-- The distribution kernel of ATC, where C denotes the entire input
remainder I-B. Acts multiplies by the pullback of T and pushes forward. -/
def Composite (A : Kernel U) (T : DistributionSpace (productOpen U V))
    (C : Kernel V) (R : DistributionSpace (productOpen U V)) : Prop :=
  ∃ a c k : DistributionSpace (productOpen (productOpen U V) (productOpen U V)),
    IsPullbackLimit (left n m) (flat A) a ∧ IsPullbackLimit (right n m) (flat C) c ∧
    ProductLimit a c k ∧ ProperProjection.ProperOverFirst k ∧ KernelAction.Acts k T R

def SmoothComposite (A : Kernel U) (T : DistributionSpace (productOpen U V))
    (C : Kernel V) : Prop :=
  ∃ R, Composite A T C R ∧ (∀ S, Composite A T C S → S = R) ∧
    smoothWavefrontSet R = ∅ ∧ singularSupportValue R = ∅

/-- A relation can be any localized upper bound, in particular the
graph on the supported patch. The inverse-image condition only tests
that relation. -/
def Separated (A : Kernel U) (C : Kernel V) (G : Set ((E n × E n) × (E m × E m))) : Prop :=
  ∀ p ∈ G, p.1.2 ≠ 0 ∧ p.2.2 ≠ 0 ∧
    (p.1 ∈ kernelMicrosupport A → KernelRapidAt C p.2)

def twist (n m : ℕ) (p : E (n+m) × E (n+m)) : (E n × E n) × (E m × E m) :=
  let x := splitCoords n m p.1
  let ξ := splitCoords n m p.2
  ((x.1,ξ.1),(x.2,-ξ.2))

def Expected.separation : Prop :=
  ∀ {n m : ℕ} {U : Opens (E n)} {V : Opens (E m)}
    (A : Kernel U) (T : DistributionSpace (productOpen U V)) (C : Kernel V)
    (G : Set ((E n × E n) × (E m × E m))), IsProperPsi 0 A → IsProperPsi 0 C →
    twist n m '' smoothWavefrontSet T ⊆ G → Separated A C G → SmoothComposite A T C

def Expected.phaseSeparation : Prop :=
  ∀ {n m N : ℕ} {U : Opens (E n)} {V : Opens (E m)}
    (A : Kernel U) (C : Kernel V) (G : Set ((E n × E n) × (E m × E m)))
    {Ω : Set (E (n+m) × E N)} {φ : E (n+m) × E N → ℝ}
    {r : ℝ} {a : E (n+m) × E N → ℂ},
    IsProperPsi 0 A → IsProperPsi 0 C → Separated A C G →
    Ω ⊆ (productOpen U V : Set _) ×ˢ Set.univ → NondegeneratePhase Ω φ →
    angularLocalization Ω a →
    classicalPhaseAmplitude (productOpen U V) (phaseOrder (Module.finrank ℝ (E (n+m))) N r) a →
    (∀ q ∈ criticalSet Ω φ ∩ phaseEssentialSupport a, ∀ ξ,
      (∀ z, (phaseLift φ q).2 z = dot z ξ) → twist n m ((phaseLift φ q).1,ξ) ∈ G) →
    ∀ T, phaseKernel (productOpen U V) Ω φ r a T → SmoothComposite A T C

end JointExpansions.AN19.GraphSeparation
