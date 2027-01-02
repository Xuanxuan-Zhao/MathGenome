import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.UniformPullbackAverage
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantQuantization
noncomputable section
namespace IndexGeometry.GEO12.Equivariant
open ExpandedFA.Fredholm MeasureTheory Psi.Summand
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 1200000
open JointExpansions.AN19 TopologicalSpace
def Spec.orbitDiagonalAverage : Prop :=
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace H]
    (I : ModelWithCorners ℝ L H) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] {M : Manifold}, Closed M →
    ∀ [MulAction G M] [ContMDiffSMul I M.model ∞ G M]
    {D T : Psi.Summand M} {d : IndexGeometry.GEO12.PositiveDensity M} {ν : Sobolev.DensityMeasure d}
    {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
    (X : InvariantSpace ν a) (Y : InvariantSpace ν b) (σ : D.Symb T),
    InvariantSymbol a b σ → Psi.HomogeneousSymbol 0 (extendSym σ) →
    ∀ (P : D.Op T) (C : Psi.Presentation D.B T.B) (J : BundleKernel C.src C.dst),
      Psi.Acts C J (extendOp P) → Psi.ClassicalKernel 0 J →
      ∀ K : G → BundleKernel C.src C.dst,
      (∀ g, Psi.Acts C (K g) (extendOp ((Y.rep g).comp (P.comp (X.rep g⁻¹))))) →
      (∀ g, Psi.ClassicalKernel 0 (K g)) →
      ∀ i x, x ∈ patch C.atlas i → ∃ (V : Opens (E M.dim)) (_h : V ≤ patch C.atlas i),
        x ∈ V ∧ ∀ r s, LocalAverage.IntegratesClassically (U := V) μ 0
          (fun g => (diagonalKernel (K g) i r s).comp (TestFunction.monoCLM ℂ))

end IndexGeometry.GEO12.Equivariant
