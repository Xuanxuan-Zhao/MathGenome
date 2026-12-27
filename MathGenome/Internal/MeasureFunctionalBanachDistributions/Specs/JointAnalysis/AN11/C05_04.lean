import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.BoundarySpaces
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.FlatTrace
import MathGenome.Internal.FourierSobolev.Specs.P102.Trace.ExactTrace

noncomputable section
open MeasureTheory P102.U4 P102.Trace
open scoped ENNReal
open Specs.FourierAN06.Scales (InhomogeneousResolution)
open ExpandedFA.PartIV.SharpTraceBound (boundaryPullback)
open P102.Fractional (IsBoundedLipschitzOpen)
namespace JointAnalysis.AN11.FirstTrace
open Boundary (AdmissibleAtlas surfaceBesovNorm flatBesovNorm)

/-- Exact range and bounded linear section on the finite-norm classes.
Linearity is stated in the ambient Lp quotient. -/
def SplitRange {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (T : X → Y) (N : Y → ℝ≥0∞) : Prop :=
  (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u, N (T u) ≤ C * ‖u‖ₑ) ∧
  ∃ (D : ℝ≥0∞) (L : {g // N g < ⊤} → X), D < ⊤ ∧
    (∀ g h k, k.val = g.val + h.val → L k = L g + L h) ∧
    (∀ (c : ℂ) g h, h.val = c • g.val → L h = c • L g) ∧
    (∀ g, ‖L g‖ₑ ≤ D * N g.val) ∧ ∀ g, T (L g) = g.val

def OrdinaryAssertions : Prop :=
  Ordinary.Expected.TraceExists ∧ Ordinary.Expected.Kernel ∧
  Ordinary.Expected.ZeroExtensionCriterion ∧ Ordinary.Expected.EndpointSurjectivity ∧
  Ordinary.Expected.EndpointIdentification ∧ Expected.FlatTraceExists ∧
  Expected.FlatTraceRestriction ∧ Expected.FlatTraceKernel ∧ Expected.FlatTraceEndpoint

def SurfaceRange : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (Ω : TopologicalSpace.Opens (Space (m+1))),
    IsBoundedLipschitzOpen (Ω : Set (Space (m+1))) →
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p ≠ ⊤ →
    let s := 1 - 1 / p.toReal
    Nonempty (AdmissibleAtlas (Ω : Set (Space (m+1))) s) ∧
    ∀ (r : InhomogeneousResolution m) (A : AdmissibleAtlas (Ω : Set (Space (m+1))) s)
      (T : Sobolev ℂ Ω 1 p →L[ℂ] Ordinary.BoundaryLp ℂ Ω p), Ordinary.IsTrace T →
      SplitRange T (surfaceBesovNorm r A)

/-- The transverse Lp class is first reindexed by Fin m and then read
in Euclidean coordinates, both with Lebesgue measure. -/
def FlatRange : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p ≠ ⊤ →
    ∀ (r : InhomogeneousResolution m)
      (T : HalfSobolev m ℂ p →L[ℂ] BoundaryLp m ℂ p), IsFlatTrace T →
    SplitRange (fun u => boundaryPullback (Fin.last m) p (T u))
      (fun g => flatBesovNorm r (1 - 1 / p.toReal)
        (Lp.compMeasurePreserving WithLp.ofLp (PiLp.volume_preserving_ofLp (Fin m)) g))

end JointAnalysis.AN11.FirstTrace
