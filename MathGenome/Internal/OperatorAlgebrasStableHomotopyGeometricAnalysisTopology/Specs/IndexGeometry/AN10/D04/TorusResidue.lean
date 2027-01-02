import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.FourierResidue
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D04.Torus

noncomputable section
namespace IndexGeometry.AN10.TorusResidue
open Torus StarRegion FourierResidue DiagonalResidue LogIdeal.Spec MeasureTheory UnitAddTorus
open ExpandedFA.SpectralMeasure FourVolumeAnalysis.AN09
open scoped ContDiff

def IsTrace {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (om : BoundedSequence →ₗ[ℂ] ℂ) (F : (X →L[ℂ] X) → ℂ) : Prop :=
  TraceLaws om F ∧ (∀ A, MemLogIdeal A → ‖F A‖ ≤ 4 * logNorm A) ∧
    ∀ R : TraceClass.S₁ X, MemLogIdeal (TraceClass.op R) ∧ F (TraceClass.op R) = 0

def Specs.existsTrace : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X],
  ∀ om, IsGeneralizedLimit om → ∃ F, IsTrace (X := X) om F

def Specs.symbolFormula : Prop :=
  ∀ {d : ℕ} [NeZero d] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (a : C(T d × S d,V →L[ℂ] V)),
  (∀ p, ContDiff ℝ ∞ (fun x => a (project x, p))) →
  (∀ n : ℕ, Continuous (fun z : (Fin d → ℝ) × S d =>
    iteratedFDeriv ℝ n (fun x => a (project x, z.2)) z.1)) →
  let X := Lp V 2 (haar d)
  ∃ Q : X →L[ℂ] X, (∀ k v, Q ((wave k v).toLp 2 (haar d) ℂ) =
      (output a k v).toLp 2 (haar d) ℂ) ∧ MemLogIdeal Q ∧
    ∀ om F, IsTrace om F →
      let r := (∫ x, ∫ θ, LinearMap.trace ℂ V (a (x,θ)).toLinearMap ∂area d ∂haar d) /
        ((d : ℂ) * (2 * Real.pi)^d)
      F Q = r ∧ ∀ R : TraceClass.S₁ X,
        MemLogIdeal (Q + TraceClass.op R) ∧ F (Q + TraceClass.op R) = r

open FlatDirac in
def Specs.scalarFormula : Prop :=
  ∀ {d : ℕ} [NeZero d] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V],
    letI : CompleteSpace V := FiniteDimensional.complete ℂ V
    ∀ (c : Fin d → V →L[ℂ] V), Clifford c →
    ∀ (P : ProjectionValuedMeasure ℝ (H d V)),
    Acts (PVMSpec.pvmIntegralValue P Complex.ofReal) (FlatDirac.block c) →
    ∀ (U : Lp V 2 (haar d) ≃ₗᵢ[ℂ] H d V)
      (M : C(T d,ℂ) →⋆ₐ[ℂ] (H d V →L[ℂ] H d V)),
    (∀ k v, U ((mode k v).toLp 2 (haar d) ℂ) = lp.single 2 k v) →
    (∀ f x, ∀ᵐ t ∂haar d, U.symm (M f (U x)) t = f t • x t) →
    ∀ f, MemLogIdeal (M f * DiracSummability.power P d) ∧
    ∀ om F, IsTrace om F → F (M f * DiracSummability.power P d) =
      ((Module.finrank ℂ V : ℂ) * volume.real (Metric.ball (0 : E d) 1) /
        (2 * Real.pi)^d) * ∫ x, f x ∂haar d

end IndexGeometry.AN10.TorusResidue
