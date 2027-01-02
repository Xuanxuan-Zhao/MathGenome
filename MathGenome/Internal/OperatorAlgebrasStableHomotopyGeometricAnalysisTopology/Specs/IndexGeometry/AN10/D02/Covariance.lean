import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Star
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.HaarIntegration

noncomputable section
namespace IndexGeometry.AN10.Covariance.Spec
open MeasureTheory
universe u v w

local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G

def SystemType := ∀ (A : Type u) [NonUnitalCStarAlgebra A]
    (G : Type v) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G], Type (max u v)
abbrev System : SystemType.{u,v} :=
  fun A _ G _ _ _ _ _ =>
    {α : G →* (A ≃⋆ₐ[ℂ] A) // ∀ a : A, Continuous (fun s => α s a)}

def CovariantPairType := ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G], System A G →
    ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    Type (max u v w)
abbrev CovariantPair : CovariantPairType.{u,v,w} :=
  fun {A} [_] {G} [_] [_] [_] [_] [_] α H _ _ _ =>
    {p : Star.Spec.Representation A H × Haar.Spec.Representation G H //
      Star.Spec.Nondegenerate A H p.1 ∧
      ∀ (s : G) (a : A) (ξ : H),
        p.2.val s (p.1 a ((p.2.val s).symm ξ)) = p.1 (α.val s a) ξ}

def integratedType := ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {α : System A G}
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G), Haar.Spec.LeftHaar μ → CovariantPair α H →
    CompactlySupportedContinuousMap G A → H → H
def integrated : integratedType.{u,v,w} :=
  fun μ _ p f ξ => ∫ s, p.val.1 (f s) (p.val.2.val s ξ) ∂μ

def integrable : Prop :=
  ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {α : System A G}
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G), Haar.Spec.LeftHaar μ → ∀ (p : CovariantPair α H)
    (f : CompactlySupportedContinuousMap G A) (ξ : H),
    Integrable (fun s => p.val.1 (f s) (p.val.2.val s ξ)) μ

end IndexGeometry.AN10.Covariance.Spec
