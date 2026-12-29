import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.MetricAdjoint
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C01_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.UniformRadius

noncomputable section
namespace FourVolumes.EQ01.AdjointCap.Spec
open Spatial.Spec Symbols.Spec MetricAdjoint.Spec

def cap {d : ℕ} (i : Fin (d+1)) (h : ℝ) : Set (Space (d+1)) :=
  {x | (∑ j : Fin d, (x (i.succAbove j))^2) ≤ x i ∧ x i ≤ h}

def statement : Prop :=
  ∀ {d N m : ℕ}, 0 < m → ∀ (i : Fin (d+1)) (A : Coefficients ℂ (d+1) N N m)
    (U : Set (Space (d+1))), U ∈ nhds 0 →
    (∀ a j k, AnalyticAt ℝ (fun x => A x a j k) 0) →
    Noncharacteristic A 0 (P102.U4.coordinateVector (d+1) i) →
    ∃ h : ℝ, 0 < h ∧ ∃ V : Set (Space (d+1)), IsOpen V ∧ cap i h ⊆ V ∧ V ⊆ U ∧
      ∀ q : Fin N → MvPolynomial (Fin (d+1)) ℂ,
        ∃ v : Field (d+1) N, AnalyticOnNhd ℝ v V ∧
          (∀ x ∈ V, ∀ j, adjoint A (fun _ => 1) (fun _ => 1) v x j =
            MvPolynomial.eval (fun k => (x k : ℂ)) (q j)) ∧
          ∀ x ∈ V, x i = h → ∀ l < m, ∀ j,
            multiPartial (fun y => v y j) (Multiset.replicate l i) x = 0
end FourVolumes.EQ01.AdjointCap.Spec
