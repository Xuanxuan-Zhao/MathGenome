import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.BoundarySpaces

noncomputable section
open P102.Fractional (Domain)
namespace JointAnalysis.AN11.BoundarySpaces

abbrev flatPoint := @JointAnalysis.AN11.Boundary.flatPoint
abbrev FlatLp := @JointAnalysis.AN11.Boundary.FlatLp
abbrev SurfaceLp := @JointAnalysis.AN11.Boundary.SurfaceLp
abbrev AdmissibleAtlas := @JointAnalysis.AN11.Boundary.AdmissibleAtlas
abbrev localPiece := @JointAnalysis.AN11.Boundary.localPiece
abbrev flatBesovNorm := @JointAnalysis.AN11.Boundary.flatBesovNorm
abbrev flatBesov := @JointAnalysis.AN11.Boundary.flatBesov
abbrev surfaceBesovNorm := @JointAnalysis.AN11.Boundary.surfaceBesovNorm
abbrev surfaceBesov := @JointAnalysis.AN11.Boundary.surfaceBesov
abbrev traceGraph := @JointAnalysis.AN11.Boundary.traceGraph
abbrev flatTraceGraph := @JointAnalysis.AN11.Boundary.flatTraceGraph
abbrev surfaceTraceGraph := @JointAnalysis.AN11.Boundary.surfaceTraceGraph
abbrev flatFractionalTraceGraph := @JointAnalysis.AN11.Boundary.flatFractionalTraceGraph
abbrev surfaceFractionalTraceGraph := @JointAnalysis.AN11.Boundary.surfaceFractionalTraceGraph
abbrev IsContinuousTrace := @JointAnalysis.AN11.Boundary.IsContinuousTrace

@[simp] theorem flatPoint_last {n : ℕ} (x : Domain n) :
    flatPoint x (Fin.last n) = 0 :=
  Fin.snoc_last (α := fun _ : Fin (n+1) => ℝ) 0 x.ofLp

@[simp] theorem flatPoint_castSucc {n : ℕ} (x : Domain n) (i : Fin n) :
    flatPoint x i.castSucc = x i :=
  Fin.snoc_castSucc (α := fun _ : Fin (n+1) => ℝ) 0 x.ofLp i

theorem flatPoint_injective {n : ℕ} : Function.Injective (@flatPoint n) := by
  intro x y h
  ext i
  simpa using congrArg (fun z : Domain (n+1) => z i.castSucc) h

end JointAnalysis.AN11.BoundarySpaces
