import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Linearize
import Mathlib.AlgebraicTopology.MooreComplex

noncomputable section
open CategoryTheory Opposite AlgebraicTopology JointGeometry.Spectra.Specs
open P202.Cellular P202Specs.SingularChains
open scoped Simplicial unitInterval
namespace IndexGeometry.TOP05.SingularMoore
universe u

abbrev Mod := ModuleCat.{u} ℤ
abbrev SM := SimplicialObject Mod.{u}
abbrev M := normalizedMooreComplex Mod.{u}
abbrev Loop (Y : Type u) [TopologicalSpace Y] [Zero Y] (n : ℕ) := GenLoop (Fin n) Y (0 : Y)

structure Model (Y : Type u) [TopologicalSpace Y] [AddCommGroup Y] (V : SM.{u}) where
  add_cont : ∀ (D : CompHaus.{u}) (f g : D → Y), Continuous f → Continuous g →
    Continuous (fun t => f t + g t)
  ev : ∀ n : ℕ, V.obj (op ⦋n⦌) ≃ C(StandardSimplex n, Y)
  zero : ∀ n t, ev n 0 t = 0
  add : ∀ n x y t, ev n (x+y) t = ev n x t + ev n y t
  face : ∀ n (i : Fin (n+2)) x t, ev n (V.δ i x) t = ev (n+1) x (faceInclusion i t)

def comparisonType : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [AddCommGroup Y] [ContinuousNeg Y]
    (V : SM.{u}) (E : Model Y V) (n : ℕ)
    (c : (Fin n → I) ≃ₜ StandardSimplex n),
    (∀ t, c t ∉ standardSimplexInterior n ↔ t ∈ Cube.boundary (Fin n)) →
    ∃ e : Spaces.pi n (based Y 0) ≃ ((M.obj V).homology n : Mod),
      (∀ a b d : Loop Y n, (∀ t, d t = a t + b t) → e ⟦d⟧ = e ⟦a⟧ + e ⟦b⟧) ∧
      ∀ (z : (M.obj V).cycles n) (a : Loop Y n),
        (∀ t, a t = E.ev n ((NormalizedMooreComplex.objX V n).arrow
          ((M.obj V).iCycles n z)) (c t)) →
        e ⟦a⟧ = (M.obj V).homologyπ n z

end IndexGeometry.TOP05.SingularMoore
