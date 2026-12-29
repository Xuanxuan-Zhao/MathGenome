import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.TopologicalFlow
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.VolumeFlow
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.SmoothData

open D13Unified FourVolumes.EQ02
open scoped ContDiff
namespace Specs.FourVolumes.EQ02.C03_10
universe u v

def topological : Prop := FlowTypes.flow.{u} ∧ FlowTypes.shift.{u} ∧ FlowTypes.cubic

def volume : Prop := volumeFlowType.{u,v}

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

def Cocycle (F : ParameterODE E P) : Prop :=
  ∀ (p : P) (s r t : ℝ) (x : E), x ∈ survivingStates F t s p →
    x ∈ survivingStates F r s p →
    timeMap F r s p x ∈ survivingStates F t r p ∧
    fderiv ℝ (timeMap F t s p) x =
      (fderiv ℝ (timeMap F t r p) (timeMap F r s p x)).comp
        (fderiv ℝ (timeMap F r s p) x)

def RegularMaps (k : ℕ∞ω) (F : ParameterODE E P) : Prop :=
  (∀ (p : P) (s t : ℝ),
    IsOpen (survivingStates F t s p) ∧ IsOpen (survivingStates F s t p) ∧
    (∃ e : survivingStates F t s p ≃ₜ survivingStates F s t p,
      (∀ x, (e x).val = timeMap F t s p x.val) ∧
      (∀ y, (e.symm y).val = timeMap F s t p y.val)) ∧
    ContDiffOn ℝ k (timeMap F t s p) (survivingStates F t s p) ∧
    ContDiffOn ℝ k (timeMap F s t p) (survivingStates F s t p)) ∧ Cocycle F

def diffeomorphisms : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (F : ParameterODE E P),
    let f := fun z : (ℝ × E) × P => F.eval z.1.1 z.1.2 z.2
    (∀ k : ℕ, 1 ≤ k → ContDiffOn ℝ k f F.domain → RegularMaps k F) ∧
    (ContDiffOn ℝ ∞ f F.domain → RegularMaps ∞ F)

def derivativeLaw : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (F : ParameterODE E P) (D : (ℝ × E) × P → E →L[ℝ] E),
    ContinuousOn D F.domain →
    (∀ z ∈ F.domain, HasFDerivAt (fun y => F.eval z.1.1 y z.2) (D z) z.1.2) →
    Cocycle F
end Specs.FourVolumes.EQ02.C03_10
