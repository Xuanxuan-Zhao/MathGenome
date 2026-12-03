import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.BisimplicialRealization

/-! Descent of the integral simplex-preimage condition to the diagonal. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u

namespace KTheoryFoundations.DiagonalHomologyFibrationSpec

open TopologyModelSpec (BisimplicialSet bisimplicialDiagonal normalizedIntegralHomology)
open TopologyBisimplicialSpec (rows)

/-- Transport of strict preimages along an operator on the base simplex. -/
abbrev simplexTransport {E B : SSet.{u}} (p : E ⟶ B) {m n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ B) (a : (Δ[m] : SSet.{u}) ⟶ Δ[n]) :
    pullback p (a ≫ σ) ⟶ pullback p σ :=
  pullback.map _ _ _ _ (𝟙 E) a (𝟙 B) (by simp) (by simp)

/-- Every operator on a base simplex induces an integral homology isomorphism
on its strict preimage. -/
def SimplexPreimageHomology {E B : SSet.{u}} (p : E ⟶ B) : Prop :=
  ∀ (m n : ℕ) (σ : (Δ[n] : SSet.{u}) ⟶ B)
    (a : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (q : ℕ),
    IsIso ((normalizedIntegralHomology q).map (simplexTransport p σ a))

/-- The strict preimage map uses the given horizontal operator and the identity
on the vertical simplex. -/
abbrev rowTransport {X Y : BisimplicialSet.{u}} (f : X ⟶ Y)
    {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) {n : ℕ}
    (σ : (Δ[n] : SSet.{u}) ⟶ (rows.obj Y).obj k) :
    pullback ((rows.map f).app k) σ ⟶
      pullback ((rows.map f).app l) (σ ≫ (rows.obj Y).map θ) :=
  pullback.map _ _ _ _ ((rows.obj X).map θ) (𝟙 _) ((rows.obj Y).map θ)
    ((rows.map f).naturality θ).symm (by simp)

/-- Rowwise simplex-preimage homology and horizontal transport on the same
preimages imply the simplex-preimage condition for the actual diagonal map. -/
def diagonalHomologyFibration : Prop :=
  ∀ {X Y : BisimplicialSet.{u}} (f : X ⟶ Y),
    (∀ k, SimplexPreimageHomology ((rows.map f).app k)) →
    (∀ {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (n : ℕ)
      (σ : (Δ[n] : SSet.{u}) ⟶ (rows.obj Y).obj k) (q : ℕ),
      IsIso ((normalizedIntegralHomology q).map (rowTransport f θ σ))) →
    SimplexPreimageHomology (bisimplicialDiagonal.map f)

end KTheoryFoundations.DiagonalHomologyFibrationSpec
