import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.MatrixPlancherel

/-! The trace summability clause of AN-06, Theorem 4.7. -/

namespace AN06.Groups.UniformMatrixInversionSpecs

open Filter
open scoped ENNReal Topology
open MatrixFourierSpecs

universe u

/-- Pairing with a unitary matrix by the trace is bounded by the sum of singular values. -/
def norm_trace_mul_unitaryProp : Prop :=
  ∀ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (U : Matrix.unitaryGroup (Fin d) ℂ),
    ‖(A * U.val).trace‖ ≤ traceNormValue A

/-- The extended trace sum expresses summability of the real dimension-weighted norms. -/
def weightedTraceSum_lt_top_iffProp : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Monoid G] (A : MatrixFamily G),
    weightedTraceSumValue A < ⊤ ↔
      Summable (fun π : UnitaryDual G => (π.dim : ℝ) * traceNormValue (A π))

/-- The net of trace sums converges in the supremum norm to the unique
continuous representative of the Haar L² class. -/
def uniformInversionProp : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (f : CompactL2 G), weightedTraceSumValue (matrixFourierL2Value f) < ⊤ →
    ∃ g : C(G, ℂ),
      Tendsto (fun s : Finset (UnitaryDual G) => finiteInverseValue (matrixFourierL2Value f) s)
        atTop (𝓝 g) ∧
      ⇑g =ᵐ[compactHaarMeasure G] ⇑f ∧
      ∀ h : C(G, ℂ), ⇑h =ᵐ[compactHaarMeasure G] ⇑f → h = g

end AN06.Groups.UniformMatrixInversionSpecs
