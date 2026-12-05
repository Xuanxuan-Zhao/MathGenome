import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.RealHardyDefinitions
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.CubeBMO
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Hardy.HardyBMODual
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.PartIV.CzHardyInvariance
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.PartIV.CzBmoEndpoint

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Specs.FourierAN06.Hardy.ConvolutionEndpoints

open _root_.ExpandedFA.SingularIntegrals _root_.ExpandedFA.SingularIntegrals.StandardConvolution _root_.ExpandedFA.SingularIntegrals.HilbertTransform
open ExpandedFA.PartIV.CzHardyInvarianceSpec (operatorSize)
open ExpandedFA.Hardy.HardyCZEndpointSpec (endpointConstant)
open ExpandedFA.PartIV.CzBmoEndpointSpec
  (Linfty HardyTransposeAgreement ConsistentWithL2 functional)
open Specs.AN06.Hardy (H1 L1 embedding BMO BMOFunction classOf Represents)
open Specs.FourierAN06.Testing (cubeBMOENormValue)
open Specs.ExpandedFA.SingularIntegrals.HilbertTransform
  (HasStandardRealization fromEuclidean toEuclidean)

abbrev Operator (d : ℕ) := StandardConvolutionOperator ℂ d

def HardyBounds {d : ℕ} (C : ℝ) (T : Operator d) (U : H1 d →L[ℂ] H1 d) : Prop :=
  ‖U‖ ≤ C * operatorSize T ∧
  ‖(embedding d).comp U‖ ≤ endpointConstant T ∧
  ∀ (f : H1 d) (h2 : MemLp (embedding d f : Space d → ℂ) 2 volume),
    (embedding d (U f) : Space d → ℂ) =ᵐ[volume] T.operator (h2.toLp _)

def HardyEndpoint : Prop :=
  ∀ d : ℕ, 0 < d → ∃ C : ℝ, 0 < C ∧
    ∀ T : Operator d, ∃ U : H1 d →L[ℂ] H1 d, HardyBounds C T U

/-- On bounded inputs in L², the original L² image itself defines the endpoint class. -/
def ExactBMOClass {d : ℕ} (T : Operator d) (E : Linfty d ℂ → BMO d) : Prop :=
  ∀ (h : Linfty d ℂ) (h2 : MemLp (h : Space d → ℂ) 2 volume),
    ∃ b : BMOFunction d, b.val = (T.operator (h2.toLp _) : Space d → ℂ) ∧ E h = classOf b

def BMOTransposition {d : ℕ} (C : ℝ) (T : Operator d)
    (A : H1 d →L[ℂ] L1 d) (E : Linfty d ℂ →L[ℂ] BMO d) : Prop :=
  HardyTransposeAgreement T A ∧
  ‖A‖ ≤ endpointConstant T ∧ ‖E‖ ≤ C * endpointConstant T ∧
  (∀ h, ∃ b : BMOFunction d, E h = classOf b) ∧
  (∀ (h : Linfty d ℂ) (b : BMOFunction d), E h = classOf b →
    Represents (functional A h) b.val ∧
    (∀ f : H1 d, functional A h f = ∫ x, A f x * h x) ∧
    cubeBMOENormValue b.val ≤ ENNReal.ofReal (C * endpointConstant T * ‖h‖)) ∧
  ConsistentWithL2 T E ∧ ExactBMOClass T E

def BMOEndpoint : Prop :=
  ∀ d : ℕ, 0 < d → ∃ C : ℝ, 0 < C ∧
    ∀ T : Operator d, ∃ (A : H1 d →L[ℂ] L1 d) (E : Linfty d ℂ →L[ℂ] BMO d),
      BMOTransposition C T A E

/-- Conjugation on the actual embedded Hardy space. -/
def Conjugates {d : ℕ} (f g : H1 d) : Prop :=
  embedding d g = star (embedding d f)

def HardyConjugation : Prop :=
  ∀ {d : ℕ} (f : H1 d), ∃! g : H1 d, Conjugates f g

/-- The first argument of the Chapter 13 pairing is linear. Its value is
obtained by applying the bilinear representative to the conjugate Hardy input. -/
def SesquilinearPairing : Prop :=
  ∀ {d : ℕ} (T : Operator d) (A : H1 d →L[ℂ] L1 d), HardyTransposeAgreement T A →
    (∀ (f g : H1 d), Conjugates f g →
      ∀ (h2 : MemLp (embedding d f : Space d → ℂ) 2 volume),
      (star (A g) : L1 d) =ᵐ[volume] T.operator.adjoint (h2.toLp _)) ∧
    ∀ (h : Linfty d ℂ) (f g : H1 d), Conjugates f g →
      functional A h g = ∫ x, h x * star ((star (A g) : L1 d) x)

/-- Ordinary interval oscillation of the pullback representative. -/
def intervalOscillation (b : ℝ → ℂ) (a z : ℝ) : ℝ :=
  (volume.real (Icc a z))⁻¹ *
    ∫ x in Icc a z, ‖b x - (volume.real (Icc a z))⁻¹ • (∫ y in Icc a z, b y)‖

def IntervalOscillationType := (ℝ → ℂ) → ℝ → ℝ → ℝ

def IntervalOscillationFormula : Prop :=
  ∀ (b : BMOFunction 1) (a z : ℝ), a < z →
    ∃ Q : AN06.Geometry.Cube 1, lineIsometry ⁻¹' AN06.Geometry.cubeSet Q = Icc a z ∧
      ENNReal.ofReal (intervalOscillation (b.val ∘ lineIsometry) a z) =
        Specs.FourierAN06.Testing.cubeMeanOscillationValue b.val Q

/-- The bound concerns all bounded intervals of positive length. -/
def IntervalBound (K : ℝ) (F : LineLp ℂ ∞ →L[ℂ] BMO 1) : Prop :=
  ∀ (h : LineLp ℂ ∞) (b : BMOFunction 1), F h = classOf b →
    LocallyIntegrable (b.val ∘ lineIsometry) volume ∧
    ∀ a z : ℝ, a < z →
      intervalOscillation (b.val ∘ lineIsometry) a z ≤ K * ‖h‖

abbrev LineHardy :=
  ExpandedFA.Hardy.AtomicHardySpaceSpec.HardyValue (𝕜 := ℂ) (volume : Measure ℝ)

abbrev lineEmbedding : LineHardy →L[ℂ] LineLp ℂ 1 :=
  ExpandedFA.Hardy.AtomicHardySpaceSpec.EmbeddingValue volume

def LineHardyTransport : Prop :=
  ∃ J : LineHardy ≃ₗᵢ[ℂ] H1 1,
    ∀ f : LineHardy, embedding 1 (J f) = toEuclidean 1 (lineEmbedding f)

def LineHardyAction (U : H1 1 →L[ℂ] H1 1) (C : ℝ) (T : Operator 1) : Prop :=
  ∃ J : LineHardy ≃ₗᵢ[ℂ] H1 1,
    (∀ f : LineHardy, embedding 1 (J f) = toEuclidean 1 (lineEmbedding f)) ∧
    ∃ V : LineHardy →L[ℂ] LineHardy,
      (∀ f, J (V f) = U (J f)) ∧
      ‖V‖ ≤ C * operatorSize T ∧
      ‖lineEmbedding.comp V‖ ≤ endpointConstant T ∧
      ∀ (f : LineHardy) (h2 : MemLp (lineEmbedding f : ℝ → ℂ) 2 volume),
        (lineEmbedding (V f) : ℝ → ℂ) =ᵐ[volume] complexHilbert (h2.toLp _)

def LineAtomTransport : Prop :=
  (∀ a : LineLp ℂ 1,
    ExpandedFA.Hardy.AtomicHardySpaceSpec.IsAtomValue volume a →
    Specs.AN06.Hardy.IsAtom (toEuclidean 1 a)) ∧
  (∀ a : L1 1, Specs.AN06.Hardy.IsAtom a →
    ExpandedFA.Hardy.AtomicHardySpaceSpec.IsAtomValue volume (fromEuclidean 1 a))

abbrev LineAtom := ExpandedFA.Hardy.AtomicHardySpaceSpec.AtomValue (𝕜 := ℂ)
  (volume : Measure ℝ)

/-- The Euclidean functional pulls back to the usual integral on the line.
On finite line atom sums it also integrates against the pulled back BMO representative. -/
def LineBMOTransposition (A : H1 1 →L[ℂ] L1 1) (F : LineLp ℂ ∞ →L[ℂ] BMO 1) : Prop :=
  ∀ (J : LineHardy ≃ₗᵢ[ℂ] H1 1),
    (∀ f : LineHardy, embedding 1 (J f) = toEuclidean 1 (lineEmbedding f)) →
    ∀ (h : LineLp ℂ ∞) (g : BMOFunction 1), F h = classOf g →
      (∀ f : LineHardy, functional A (toEuclidean ∞ h) (J f) =
        ∫ x, fromEuclidean 1 (A (J f)) x * h x) ∧
      ∀ (s : Finset LineAtom) (c : LineAtom → ℂ) (f : LineHardy),
        lineEmbedding f = ∑ a ∈ s, c a • a.val →
        Integrable (fun x => lineEmbedding f x * g.val (lineIsometry x)) volume ∧
        functional A (toEuclidean ∞ h) (J f) =
          ∫ x, lineEmbedding f x * g.val (lineIsometry x)

def HilbertEndpoint : Prop :=
  ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∃ T : Operator 1,
      (∀ t : ℝ, t ≠ 0 →
        T.kernel.function (lineIsometry t) = ((Real.pi * t : ℝ) : ℂ)⁻¹) ∧
      (∀ φ : Tests ℂ 1,
        Tendsto (fun ε : ℝ => ∫ t in {t : ℝ | ε < |t|},
          ((Real.pi * t : ℝ) : ℂ)⁻¹ * φ (lineIsometry t))
          (𝓝[>] 0) (𝓝 (T.distribution φ))) ∧
      (∀ f : ComplexL2, fromEuclidean 2 (T.operator (toEuclidean 2 f)) = complexHilbert f) ∧
      ∃ (U : H1 1 →L[ℂ] H1 1) (A : H1 1 →L[ℂ] L1 1)
        (E : Linfty 1 ℂ →L[ℂ] BMO 1) (F : LineLp ℂ ∞ →L[ℂ] BMO 1),
        HardyBounds C T U ∧ BMOTransposition C T A E ∧
        (∀ h, F h = E (toEuclidean ∞ h)) ∧
        ‖F‖ ≤ C * endpointConstant T ∧
        (∀ (h : LineLp ℂ ∞) (h2 : MemLp (h : ℝ → ℂ) 2 volume),
          ∃ (b : BMOFunction 1) (c : ℂ), F h = classOf b ∧
            ∀ᵐ x : ℝ ∂volume, b.val (lineIsometry x) = complexHilbert (h2.toLp _) x + c) ∧
        IntervalBound K F ∧ LineHardyAction U C T ∧ LineBMOTransposition A F


open Specs.FourierAN06.Hardy.RealHardyDefinitions
  (Tempered IsAtom IsAtomicExpansion atomicENorm coefficientPSum)

def CubeAtomicSynthesis : Prop :=
  ∀ d : ℕ, 0 < d → ∀ r : ℝ≥0∞, (r = 2 ∨ r = ∞) →
    ∃ C : ℝ, 0 < C ∧
    ∀ (c : ℕ → ℂ) (a : ℕ → Space d → ℂ) (f : Tempered d),
      IsAtomicExpansion 1 r 0 c a f →
      ∃ (ha : ∀ j, Integrable (a j) volume) (h : H1 d),
        HasSum (fun j => c j • (ha j).toL1 (a j)) (embedding d h) ∧
        Lp.toTemperedDistribution (embedding d h) = f ∧
        ‖h‖ ≤ C * (∑' j, ‖c j‖)

def CubeAtomicEquivalence : Prop :=
  ∀ d : ℕ, 0 < d → ∀ r : ℝ≥0∞, (r = 2 ∨ r = ∞) →
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    (∀ f : Tempered d, (∃ h : H1 d, Lp.toTemperedDistribution (embedding d h) = f) ↔
      atomicENorm 1 r 0 f < ∞) ∧
    ∀ h : H1 d,
      let f : Tempered d := Lp.toTemperedDistribution (embedding d h)
      atomicENorm 1 r 0 f ≤ ENNReal.ofReal (C * ‖h‖) ∧
      ENNReal.ofReal ‖h‖ ≤ ENNReal.ofReal D * atomicENorm 1 r 0 f

end Specs.FourierAN06.Hardy.ConvolutionEndpoints
