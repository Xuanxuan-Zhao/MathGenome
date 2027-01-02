import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC01_01

noncomputable section
namespace IndexGeometry.GEO12.FirstOrderComplex
open Operators
variable {M : Manifold} {K : Type} [RCLike K] {n : ℕ}
  (C : FirstOrderComplex M K n) (A : C.Adjoints)

abbrev Columns (i : Fin n) := Fin (C.B i).rank → ℂ
abbrev TotalColumns := ∀ i, C.Columns i

def starSymbol (x : M) (ξ : Cotangent M x) (i j : Fin n) :
    C.Columns j →ₗ[ℂ] C.Columns i :=
  if h : i.val + 1 = j.val then Matrix.toLin' ((A.starD i j h).symbolMatrix x ξ) else 0

/-- The first-order block symbol on the finite direct sum, in the same
frames and with the same row formula as parityOperator. -/
def paritySymbol (x : M) (ξ : Cotangent M x) : Module.End ℂ C.TotalColumns :=
  LinearMap.pi fun j =>
    (C.symbolBlock x ξ (prev j) j).comp (LinearMap.proj (prev j)) +
    (C.starSymbol A x ξ j (nextDeg j)).comp (LinearMap.proj (nextDeg j))

def columnParity (p : Fin 2) : Set C.TotalColumns :=
  {v | ∀ j : Fin n, j.val % 2 ≠ p.val → v j = 0}

def parityElliptic : Prop :=
  (∀ p : Fin 2, ∀ s ∈ C.paritySpace p, C.parityOperator A s ∈ C.paritySpace (1-p)) ∧
  ∀ x (ξ : Cotangent M x), ξ ≠ 0 →
    Function.Bijective (C.paritySymbol A x ξ) ∧
    (∀ p : Fin 2, Set.BijOn (C.paritySymbol A x ξ) (C.columnParity p)
      (C.columnParity (1-p))) ∧
    ∀ i j u v, symbolInner (A.metric i) x u (C.starSymbol A x ξ i j v) =
      symbolInner (A.metric j) x (C.symbolBlock x ξ i j u) v

end IndexGeometry.GEO12.FirstOrderComplex

namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12

def resultC01_02 : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {K : Type} [RCLike K] {n : ℕ}
    (C : FirstOrderComplex M K n),
    (∀ (ρ : PositiveDensity M) (h : ∀ i, (C.B i).Metric),
      ∃ A : C.Adjoints, A.density = ρ ∧ A.metric = h) ∧
    ∀ A : C.Adjoints,
      ∃ Δ : ∀ j, DifferentialOperator (C.B j) (C.B j) 2,
        (∀ j, (Δ j).act = C.laplacian A j) ∧
        (C.Elliptic ↔ ∀ j, (Δ j).Elliptic) ∧
        (C.Elliptic → C.parityElliptic A)
end Specs.IndexGeometry.GEO12
