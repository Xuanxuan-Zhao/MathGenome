import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomHomology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Chern

noncomputable section
open JointTopology JointTopology.Bundles Projective LineSpaces Characteristic
open P202Specs.CupProduct
namespace IndexGeometry.TOP05.ThomHomologyLineSignSpec
open ComplexProjectiveSpec
set_option backward.isDefEq.respectTransparency false

def first : Prop :=
  ∀ (μ : NaturalCohomologyRing.{0,0} ℤ) (x : H ℤ limitSpace 2),
    ThomHomologySpec.Positive x → ∀ (n : ℕ) (T : VBundle ℂ (Infinite ℂ)),
    LineClass.Taut T → T.rank = 1 →
    let B := Lines ℂ n
    let V := T.pullback (stage n)
    ∀ (W : VBundle ℂ B), W.rank = 1 →
    ∀ (a : ∀ z, V.E z →ₗ[ℂ] (ℕ → ℂ)) (b : ∀ z, W.E z →ₗ[ℂ] (ℕ → ℂ)),
    (∀ z, Function.Injective (a z)) → (∀ z, Function.Injective (b z)) →
    (∀ z, LinearMap.range (a z) = z.space) →
    (∀ z (v : ℕ → ℂ), v ∈ z.space ↔ (fun j => star (v j)) ∈ LinearMap.range (b z)) →
    (∀ (D : Type) [TopologicalSpace D] (p : D → B), Continuous p →
      ∀ u : ∀ d, V.E (p d), Continuous (fun d => (⟨p d,u d⟩ : V.Total)) ↔
        Continuous (fun d => a (p d) (u d))) →
    (∀ (D : Type) [TopologicalSpace D] (p : D → B), Continuous p →
      ∀ u : ∀ d, W.E (p d), Continuous (fun d => (⟨p d,u d⟩ : W.Total)) ↔
        Continuous (fun d => b (p d) (u d))) →
    chern μ W 1 = ComplexProjectiveSpec.restrict n 2 x

end IndexGeometry.TOP05.ThomHomologyLineSignSpec
