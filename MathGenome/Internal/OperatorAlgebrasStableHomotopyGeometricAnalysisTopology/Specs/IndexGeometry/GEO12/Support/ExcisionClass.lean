import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ExcisionGluing

noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.RelativeKSpec IndexGeometry.TOP05.BundleKSpec
open scoped unitInterval Manifold ContDiff
namespace IndexGeometry.GEO12.Excision
open D01_02 SymbolSpec LocalTripleSpec Psi Psi.Summand
def classSpec : Prop := ∀ {U M N : Manifold} [TopologicalSpace (Covectors U)]
    [T2Space (Covectors U)] [LocallyCompactSpace (Covectors U)],
  Closed M → Closed N → ∀ {C : SymbolSpec.Model M} {D : SymbolSpec.Model N}
    (B : Ambient M C) (R : Ambient N D) (i : Inclusion U M) (j : Inclusion U N),
  letI := B.haus
  letI := B.localCompact
  letI := R.haus
  letI := R.localCompact
  Topology.IsOpenEmbedding (lift C i) → Topology.IsOpenEmbedding (lift D j) →
  ∀ e f, ExtendsByZero (lift C i) e → ExtendsByZero (lift D j) f →
  InverseSmooth i → InverseSmooth j →
  Topology.IsOpenEmbedding (B.radial ∘ lift C i) →
  Set.range (B.radial ∘ lift C i) = (A C)ᶜ ∩ πd C ⁻¹' Set.range i.f →
  Topology.IsOpenEmbedding (R.radial ∘ lift D j) →
  Set.range (R.radial ∘ lift D j) = (A D)ᶜ ∩ πd D ⁻¹' Set.range j.f →
  ∀ z (p : First B i z) (q : Glued p D j), ∃ t, SymbolSpec.Represents D q.E (LocalTripleSpec.trivial N p.a.n) t q.seam ∧
    R.e.symm (R.t (RelativeKSpec.mk t)) = f z
end IndexGeometry.GEO12.Excision
