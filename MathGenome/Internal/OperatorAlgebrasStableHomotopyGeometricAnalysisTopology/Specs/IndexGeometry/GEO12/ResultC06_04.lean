import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Parabolic

noncomputable section
open Set
open scoped ENNReal
namespace IndexGeometry.GEO12.Parabolic.C06_04
open Sobolev Systems
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}

/-- Paths are represented by total functions. Only their restriction to I matters. -/
def Solution (G : Background E) (I : Set ℝ) (α : ℝ) (A : LinearData E)
    (f : Path E) (z : Field E) (v : Path E) : Prop :=
  v ∈ Holder G.atlas I 2 α ∧ v 0 = z ∧
    ∀ t ∈ I, timeDerivative I v t - linearOperator G A v t = f t

/-- The spatial trace is measured by constant extension on the same slab.
All time derivatives and pure time increments then vanish. -/
def result : Prop :=
  ∀ {N : Manifold} {V : Type} [RCLike V] {F : SmoothBundle N V}
    (G : Background F) (α l L H T₀ : ℝ), 0 < α → α < 1 → 0 < l → l ≤ L →
    0 ≤ H → 0 < T₀ →
  ∃ C : ℝ, 0 < C ∧ ∀ T ∈ Ioc 0 T₀,
    let I := Icc 0 T
    ∀ A : LinearData F, LinearSystem G I α l L A →
    coefficientNorm G.atlas I α A ≤ ENNReal.ofReal H →
    ∀ f ∈ Holder G.atlas I 0 α, ∀ z : Field F,
    (fun _ => z) ∈ Holder G.atlas I 2 α →
    ∃ v : Path F, Solution G I α A f z v ∧
      (∀ w, Solution G I α A f z w → EqOn w v I) ∧
      holderNorm G.atlas I 2 α v ≤ ENNReal.ofReal C *
        (holderNorm G.atlas I 0 α f + holderNorm G.atlas I 2 α (fun _ => z))

end IndexGeometry.GEO12.Parabolic.C06_04
