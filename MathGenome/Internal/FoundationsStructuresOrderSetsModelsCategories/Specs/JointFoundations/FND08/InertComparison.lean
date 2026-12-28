import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.InertSquares

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Opposite Limits
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08.Operadic
universe u
attribute [local instance] uliftCategory

def InertLifts {E : SSet.{u}} (p : E ⟶ Base) : Prop :=
  ∀ (x : E _⦋0⦌) (n : FinStar) (a : arity p x ⟶ n), IsInert a → HasLift p x a

def liftSections : Prop :=
  ∀ {E : SSet.{u}} [Quasicategory E] (p : E ⟶ Base), InertLifts p →
    ∀ {m n : FinStar} (a : m ⟶ n), IsInert a →
    let X := (fiber p m).toSSet
    let q := sourceEval p a
    Quasicategory X ∧ Quasicategory (L p a) ∧ IsInnerFibration q ∧
    Function.Surjective (q.app (op ⦋0⦌)) ∧
    (∀ x y, WeakHomotopyEquivalence (MapRPost x y q)) ∧ IsTrivialKanFibration q ∧
    ∀ c : X _⦋0⦌ → L p a _⦋0⦌, (∀ x, q.app _ (c x) = x) →
      ∃ s : X ⟶ L p a, s ≫ q = 𝟙 X ∧ ∀ x, s.app _ x = c x

def comparison : Prop :=
  ∀ {E : SSet.{u}} [Quasicategory E] (p : E ⟶ Base), InertLifts p →
    ∀ n : FinStar, ∃ F : (fiber p n).toSSet ⟶ powers p n, ∀ j : Fin n.size,
      let G := F ≫ Pi.π (fun _ : Fin n.size => (fiber p ⟨1⟩).toSSet) j ≫ (fiber p ⟨1⟩).ι
      ∃ H : (fiber p n).toSSet ⊗ Δ[1] ⟶ E,
        ι₀ ≫ H = (fiber p n).ι ∧ ι₁ ≫ H = G ∧ H ≫ p = snd _ _ ≫ line (rho (n := n) j) ∧
        ∀ t : (fiber p n).toSSet _⦋0⦌,
          ∃ e : Edge ((fiber p n).ι.app _ t) (G.app _ t),
            yonedaEquiv.symm e.edge = lift (SSet.const t) (𝟙 Δ[1]) ≫ H ∧ CoCartesian p e

/-- The two compositions can be represented by the very same long side. -/
def wideNaturality : Prop :=
  ∀ {X E : SSet.{u}} (f g : X ⟶ E) (H : X ⊗ Δ[1] ⟶ E),
    ι₀ ≫ H = f → ι₁ ≫ H = g →
    ∀ (x y : X _⦋0⦌) (e : Edge (f.app _ x) (g.app _ x)) (d : Edge (f.app _ y) (g.app _ y)),
    yonedaEquiv.symm e.edge = lift (SSet.const x) (𝟙 Δ[1]) ≫ H →
    yonedaEquiv.symm d.edge = lift (SSet.const y) (𝟙 Δ[1]) ≫ H →
    ∃ (l : WideMap x y ⟶ WideMap (f.app _ x) (g.app _ x))
      (r : WideMap x y ⟶ WideMap (f.app _ y) (g.app _ y))
      (k : WideMap x y ⟶ WideMap (f.app _ x) (g.app _ y)),
      fixes e l ∧ fixes d r ∧ composite (WideMapPost x y f) r k ∧ composite l (WideMapPost x y g) k
end Specs.JointFoundations.FND08.Operadic
