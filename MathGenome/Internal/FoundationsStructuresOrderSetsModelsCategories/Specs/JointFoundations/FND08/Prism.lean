import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D01_A01
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplexOne

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial
noncomputable section
universe u
namespace Specs.JointFoundations.FND08.Prism

variable {m : ℕ}

/-- True starts at time one, false at time zero. -/
def position (b : Bool) (j : Fin (m+1)) := if b then j.val else m - j.val
def missing (b : Bool) (j : Fin (m+1)) := if b then j.succ else j.castSucc
def time (b : Bool) : Fin 2 := if b then 1 else 0

/-- Initially the side and specified end. At step k we also allow vertices
on the opposite end at the first k positions in the attachment order. -/
def stage (m : ℕ) (b : Bool) (k : ℕ) : (Δ[m] ⊗ Δ[1] : SSet.{u}).Subcomplex where
  obj n := {x | x.1 ∈ (∂Δ[m]).obj n ∨ ∀ i, stdSimplex.asOrderHom x.2 i ≠ time b →
    position b (stdSimplex.asOrderHom x.1 i) < k}
  map f := by
    intro x h
    rcases h with h|h
    · exact Or.inl ((∂Δ[m]).map f h)
    · exact Or.inr (fun i => h (f.unop.toOrderHom i))

def chain (j : Fin (m+1)) : Δ[m+1] ⟶ (Δ[m] ⊗ Δ[1] : SSet.{u}) :=
  yonedaEquiv.symm (prodStdSimplex₁.nonDegenerateEquiv j).val

def vertical (j : Fin (m+1)) : Δ[1] ⟶ (Δ[m] ⊗ Δ[1] : SSet.{u}) :=
  lift (stdSimplex.map (SimplexCategory.Hom.mk (OrderHom.const _ j) : ⦋1⦌ ⟶ ⦋m⦌)) (𝟙 _)

def Staircases : Prop :=
  ∀ (m : ℕ) (b : Bool), stage.{u} m b (m+1) = ⊤ ∧
    ∀ j : Fin (m+1), Mono (chain.{u} j) ∧
      stage.{u} m b (position b j + 1) =
        stage m b (position b j) ⊔ Subcomplex.range (chain j) ∧
      (stage.{u} m b (position b j)).preimage (chain j) = Λ[m+1, missing b j]

def Extensions : Prop :=
  (∀ {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] (p : X ⟶ Y),
    IsInnerFibration p → ∀ (m : ℕ), 0 < m → ∀ (b : Bool)
      (a : (stage m b 0 : SSet) ⟶ X) (g : Δ[m] ⊗ Δ[1] ⟶ Y),
      a ≫ p = (stage m b 0).ι ≫ g →
      (∃ e : Δ[1] ⟶ (stage m b 0 : SSet),
        e ≫ (stage m b 0).ι = vertical (if b then Fin.last m else (0 : Fin (m+1))) ∧
        InvertibleSegment (e ≫ a)) →
      ∃ z, (stage m b 0).ι ≫ z = a ∧ z ≫ p = g) ∧
  (∀ {X Y : SSet.{u}} (p : X ⟶ Y), IsRightFibration p →
    ∀ m : ℕ, HasLiftingProperty (stage m true 0).ι p)

end Specs.JointFoundations.FND08.Prism
