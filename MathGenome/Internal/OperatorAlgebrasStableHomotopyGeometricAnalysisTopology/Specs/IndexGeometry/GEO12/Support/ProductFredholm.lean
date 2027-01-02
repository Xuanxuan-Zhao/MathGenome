import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ProductHomotopy

noncomputable section
namespace IndexGeometry.GEO12.ProductFredholm.Spec
open CompactProduct LiftBundleGeometry Psi ProductSumApproximation ProductHomotopy LinearMap

def product : Prop :=
  ∀ {d : BundleData} {c : Corners d} (p : Grid c), p.Energy →
    ∀ (S : SumBundle d.D.total c.fourth.total) (T : SumBundle d.H.total d.W.total),
    SmoothSum S → SmoothSum T → PathProperties p S T →
    (∃ Q a, Approximation (p.operator S T) (p.path S T 0) Q a) →
    (∃ n : ℤ, p.SymbolIndex n) ∧
    Function.Bijective ((range p.plus.graded).mkQ.comp (ker p.minus.graded).subtype)

def factor : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ} {A : Action D T}
    {σ : Symbol D T}, PrincipalSymbol 1 A σ → Elliptic 1 A →
    ∀ a : AdjointData A σ, Function.Bijective ((range A).mkQ.comp (ker a.op).subtype)

end IndexGeometry.GEO12.ProductFredholm.Spec
