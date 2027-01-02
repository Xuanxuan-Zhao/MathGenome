import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantExcision
noncomputable section
namespace IndexGeometry.GEO12.Equivariant.Relative
open ExpandedFA.Fredholm Psi.Summand Set
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 400000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold}
  [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
  {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
  {b : SummandAction (G := G) I T}
def SmoothMap (a : SummandAction (G := G) I D) (b : SummandAction (G := G) I T)
    (m : ∀ x, D.fiber x →ₗ[ℂ] T.fiber x) : Prop :=
  (∀ g x v, m x (a.act g x v) = b.act g x (m _ v)) ∧
  ∀ u w v j, ScalarOn U (D.B.patch u ∩ T.B.patch w)
    (fun x => T.B.coord w x (m x (D.project x ((D.B.coord u x).symm v))).val j)

def SmoothBoundary (σ : D.Symb T) : Prop :=
  ∀ u v j, ContMDiffOn (U.model.prod 𝓘(ℝ, Fin U.dim → ℝ)) 𝓘(ℝ, ℂ) ∞
    (fun z : U × (Fin U.dim → ℝ) => T.B.coord u z.1
      (extendSym σ z.1 (cov u z.1 z.2) ((D.B.coord u z.1).symm v)) j)
    {z | z.1 ∈ operatorPatch D.B T.B u ∧ cov u z.1 z.2 ≠ 0}

def SmoothFlat (p : Seam a b) : Prop :=
  Flat p ∧ SmoothBoundary (p.s 1) ∧
  ∃ (m : ∀ x, D.fiber x →ₗ[ℂ] T.fiber x) (n : ∀ x, T.fiber x →ₗ[ℂ] D.fiber x),
    SmoothMap a b m ∧ SmoothMap b a n ∧ ∀ x ∉ p.K,
      p.s 0 x 0 = m x ∧ Function.LeftInverse (n x) (m x) ∧ Function.LeftInverse (m x) (n x)

namespace SmoothingSpec

def boundaryInvariant : Prop :=
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {I : ModelWithCorners ℝ L H} {U : Manifold}
    [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
    {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
    {b : SummandAction (G := G) I T} (p : Seam a b), InvariantSymbol a b (p.s 1)

def boundaryInvertible : Prop :=
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {I : ModelWithCorners ℝ L H} {U : Manifold}
    [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
    {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
    {b : SummandAction (G := G) I T} (p : Seam a b), SymbolInvertible (p.s 1)

def rescaleExists : Prop :=
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {I : ModelWithCorners ℝ L H} {U : Manifold}
    [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
    {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
    {b : SummandAction (G := G) I T} (p : Seam a b), 
    ∀ c : U → ℝ, Continuous c → (∀ x, c x ∈ Icc (0:ℝ) 1) →
    (∀ x ∈ p.K, c x = 1) → (∀ (g : G) x, c (g • x) = c x) →
    ∃ q : Seam a b, q.K = p.K ∧ ∀ r x, q.s r x = p.s (c x * r) x

def flatten : Prop :=
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {I : ModelWithCorners ℝ L H} {U : Manifold}
    [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
    {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
    {b : SummandAction (G := G) I T} (p : Seam a b) [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G]
    [BoundarylessManifold U.model U] [LocallyCompactSpace U] (cut : cutoffSpec)
    {W : Set U} (hw : IsOpen W) (hs : p.K ⊆ W) (hi : ∀ g : G, ∀ x ∈ W, g • x ∈ W),
    ∃ q : Seam a b, Path p q ∧ Flat q ∧ p.K ⊆ interior q.K ∧ q.K ⊆ W ∧
      ∀ x ∈ p.K, ∀ r, q.s r x = p.s r x

def openBoundary : Prop :=
  ∀ {U M : Manifold} (i : D01_02.Inclusion U M), Closed M → Excision.InverseSmooth i → BoundarylessManifold U.model U

def refl : Prop :=
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {I : ModelWithCorners ℝ L H} {U : Manifold}
    [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
    {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
    {b : SummandAction (G := G) I T} (p : Seam a b), Path p p

def symm : Prop :=
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {I : ModelWithCorners ℝ L H} {U : Manifold}
    [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
    {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
    {b : SummandAction (G := G) I T} {p q : Seam a b}, Path p q → Path q p

def trans : Prop :=
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {I : ModelWithCorners ℝ L H} {U : Manifold}
    [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
    {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
    {b : SummandAction (G := G) I T} {p q r : Seam a b}, Path p q → Path q r → Path p r

def smoothApprox : Prop :=
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {I : ModelWithCorners ℝ L H} {U : Manifold}
    [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
    {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
    {b : SummandAction (G := G) I T} [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G]
    [SecondCountableTopology G] (cut : cutoffSpec) (p : Seam a b)
    {M : Manifold} [MulAction G M] [ContMDiffSMul I M.model ∞ G M]
    (i : D01_02.Inclusion U M), Closed M → (∀ (g : G) x, i.f (g • x) = g • i.f x) →
    ∃ q : Seam a b, Path p q ∧ SmoothFlat q

def closedApprox : Prop :=
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {I : ModelWithCorners ℝ L H} {U : Manifold}
    [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
    {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
    {b : SummandAction (G := G) I T} [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G]
    [SecondCountableTopology G] (cut : cutoffSpec) (p : Seam a b), Closed U →
    ∃ q : Seam a b, Path p q ∧ Psi.HomogeneousSymbol 0 (extendSym (q.s 1))

def smoothHomotopy : Prop :=
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {I : ModelWithCorners ℝ L H} {U : Manifold}
    [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
    {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
    {b : SummandAction (G := G) I T} [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G]
    [SecondCountableTopology G] (cut : cutoffSpec) {p q : Seam a b}, Closed U →
    Psi.HomogeneousSymbol 0 (extendSym (p.s 1)) →
    Psi.HomogeneousSymbol 0 (extendSym (q.s 1)) → Path p q →
    ∃ σ : ℝ → D.Symb T, Psi.SmoothPath 0 (fun t => extendSym (σ t)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, InvariantSymbol a b (σ t)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, SymbolInvertible (σ t)) ∧ σ 0 = p.s 1 ∧ σ 1 = q.s 1

end SmoothingSpec
end IndexGeometry.GEO12.Equivariant.Relative
