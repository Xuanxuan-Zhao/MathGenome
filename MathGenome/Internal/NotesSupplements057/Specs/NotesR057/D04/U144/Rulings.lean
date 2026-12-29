import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C10.RuledAreas
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C14.ChartIndependentTangentSpaces

open Set Real
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C10.RuledAreas.Model
open Specs.D04.C14.EmbeddedManifoldCharts.Model
open Specs.D04.C14.ChartIndependentTangentSpaces.Model

namespace Specs.NotesR057.D04.U144

def coneRulingsType : Prop :=
  ∀ R H : ℝ, 0 < R → 0 < H →
    let M := cone R H '' rectangle 0 (2 * π) 0 1
    let x : E 3 := WithLp.toLp 2 ![0, 0, H]
    let γ := fun s u : ℝ => cone R H (WithLp.toLp 2 ![s, 1 - u])
    let v := fun s : ℝ => (WithLp.toLp 2 ![R * cos s, R * sin s, -H] : E 3)
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![(v 0).ofLp, (v π).ofLp, (v (π/2)).ofLp]
    (∀ s ∈ ({0, π, π/2} : Set ℝ),
      γ s 0 = x ∧ ContDiffOn ℝ 1 (γ s) (Ico 0 1) ∧ MapsTo (γ s) (Ico 0 1) M ∧
      HasDerivWithinAt (γ s) (v s) (Ici 0) 0 ∧ v s ∈ oneSidedVelocities M x) ∧
    |A.det| = 2 * R^2 * H ∧ 0 < 2 * R^2 * H ∧
    Submodule.span ℝ ({v 0, v π, v (π/2)} : Set (E 3)) = ⊤ ∧
    (∀ P : Submodule ℝ (E 3), Module.finrank ℝ P = 2 → ¬ oneSidedVelocities M x ⊆ P) ∧
    (∀ c : EmbeddedChart 1 2 3 M, ∀ u ∈ c.source, c.toFun u ≠ x) ∧
    ¬ IsEmbeddedManifold 1 2 M

end Specs.NotesR057.D04.U144
