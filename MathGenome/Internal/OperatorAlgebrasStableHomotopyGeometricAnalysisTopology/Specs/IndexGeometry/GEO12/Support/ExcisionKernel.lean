import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ExcisionGluing
noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.RelativeKSpec IndexGeometry.TOP05.BundleKSpec
open scoped unitInterval Manifold ContDiff
namespace IndexGeometry.GEO12.Excision
open D01_02 SymbolSpec LocalTripleSpec Psi Psi.Summand
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1200000
def opSub {N : Manifold} {S T : Psi.Summand N} (P A : S.Op T) : S.Op T where
  toFun s := P s - A s
  map_add' s t := by
                       rw [map_add, map_add]
                       exact add_sub_add_comm (P s) (P t) (A s) (A t)
  map_smul' a s := by
    rw [map_smul, map_smul]
    exact (smul_sub a (P s) (A s)).symm
def kernelSpec : Prop := ∀ {U M N : Manifold} [TopologicalSpace (Covectors U)]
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
  ∀ z (p : First B i z) (q : Glued p D j) (χ : U → ℂ),
  ContMDiff U.model 𝓘(ℝ,ℂ) ∞ χ →
  i.f ⁻¹' p.L ⊆ interior {x | χ x = 1} →
  (∃ K, IsCompact K ∧ ∀ x ∉ K, χ x = 0) →
  ∀ (d : q.S.sections →ₗ[ℂ] p.S.sections) (c : p.T.sections →ₗ[ℂ] q.T.sections),
  (∀ s x, p.S.project (i.f x) ((d s).val.val (i.f x)) =
    χ x • q.domain.g x (q.S.project _ (s.val.val (j.f x)))) →
  (∀ s y, y ∉ Set.range i.f → p.S.project y ((d s).val.val y) = 0) →
  (∀ s x, q.T.project (j.f x) ((c s).val.val (j.f x)) =
    χ x • q.target.f x (p.T.project _ (s.val.val (i.f x)))) →
  (∀ s y, y ∉ Set.range j.f → q.T.project y ((c s).val.val y) = 0) →
  let L' := j.f '' (i.f ⁻¹' p.L)
  let A' : q.S.Op q.T := c.comp (p.A.comp d)
  (∀ s, sectionSupport (A' s).val ⊆ L' ∧ (Disjoint (sectionSupport s.val) L' → A' s = 0)) ∧
    Principal 0 (opSub q.P A') q.sym
end IndexGeometry.GEO12.Excision
