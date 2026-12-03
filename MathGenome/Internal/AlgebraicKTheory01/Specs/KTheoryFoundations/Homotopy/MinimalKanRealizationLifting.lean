import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Realization
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-! Relative cube path lifting for the actual realization of a minimal Kan fibration. -/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Simplicial Topology unitInterval
open SSet.modelCategoryQuillen

universe u

namespace KTheoryFoundations.MinimalKanRealizationLiftingSpec

open TopologyModelSpec

/-- Realization preserves the pullback via the two realized projections. -/
def RealizationPullbackComparison : Prop :=
  ∀ {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z),
    ∃ e : realization.obj (pullback f g) ≃ₜ
        {p : compactlyGeneratedProduct (realization.obj X) (realization.obj Y) //
          realization.map f p.1 = realization.map g p.2},
      ∀ z, (e z).val =
        (realization.map (pullback.fst f g) z, realization.map (pullback.snd f g) z)

/-- Compact sets in a realization are contained in finite realized subcomplexes. -/
def RealizationCompactSupport : Prop :=
  ∀ (X : SSet.{u}) (K : Set (realization.obj X)), IsCompact K →
    ∃ A : X.Subcomplex, SSet.Finite A ∧ K ⊆ Set.range (realization.map A.ι)

/-- Cube families with a lift prescribed at time one lift relative to the
stationary boundary for the realization of a fiberwise minimal Kan fibration. -/
def minimalRealizationRelativeCubePathLifting : Prop :=
  RealizationPullbackComparison.{u} → RealizationCompactSupport.{u} →
  ∀ {M B : SSet.{u}} (q : M ⟶ B) [Fibration q],
    (∀ (n : ℕ) (H : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ M),
      H ≫ q = fst Δ[n] Δ[1] ≫ SSet.ι₀ ≫ H ≫ q →
      (∂Δ[n]).ι ▷ Δ[1] ≫ H =
        fst (∂Δ[n] : SSet.{u}) Δ[1] ≫ (∂Δ[n]).ι ≫ SSet.ι₀ ≫ H →
      SSet.ι₀ ≫ H = SSet.ι₁ ≫ H) →
    ∀ (d : ℕ) (a : C((I^Fin d) × I, realization.obj B))
      (b : C(I^Fin d, realization.obj M)),
      (∀ x, realization.map q (b x) = a (x, 1)) →
      (∀ x ∈ Cube.boundary (Fin d), ∀ s : I, a (x, s) = a (x, 1)) →
      ∃ l : C((I^Fin d) × I, realization.obj M),
        (∀ x s, realization.map q (l (x, s)) = a (x, s)) ∧
        (∀ x, l (x, 1) = b x) ∧
        (∀ x ∈ Cube.boundary (Fin d), ∀ s : I, l (x, s) = b x)

end KTheoryFoundations.MinimalKanRealizationLiftingSpec
