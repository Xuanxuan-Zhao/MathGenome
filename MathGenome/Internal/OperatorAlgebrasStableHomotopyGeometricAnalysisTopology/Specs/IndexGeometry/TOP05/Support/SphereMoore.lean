import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Linearize

open CategoryTheory AlgebraicTopology Opposite
open scoped Simplicial
namespace IndexGeometry.TOP05.SphereMooreSpec
open LinearizeSpec
universe u

/-- Write the positive dimension as k+1 so the face maps are well typed. -/
def computation : Prop :=
  ∀ (k : ℕ) (X : SSet.{u}) (p : pt ⟶ X) (x : X.obj (op ⦋k+1⦌)),
    x ≠ star p _ →
    (∀ i : Fin (k+2), X.δ i x = star p _) →
    (∀ m : ℕ, m < k+1 → ∀ y : X.obj (op ⦋m⦌), y = star p _) →
    (∀ y : X.obj (op ⦋k+1⦌), y = star p _ ∨ y = x) →
    (∀ m : ℕ, k+1 < m+1 → ∀ y : X.obj (op ⦋m+1⦌),
      ∃ (i : Fin (m+1)) (a : X.obj (op ⦋m⦌)), X.σ i a = y) →
    ∀ (B : Type u) [AddCommGroup B] (V : SimplicialObject (ModuleCat.{u} ℤ))
      (d : ∀ m, V.obj m ≃+ SumAt B (star p m)),
    (∀ {m n} (f : m ⟶ n) (a : V.obj m),
      d n (V.map f a) = push B _ _ (X.map f) (d m a)) →
    let C := (normalizedMooreComplex _).obj V
    (∀ i : ℕ, i ≠ k+1 → Subsingleton (C.homology i)) ∧
    ∃ z : B → C.cycles (k+1),
      (∀ b, d _ ((NormalizedMooreComplex.objX V (k+1)).arrow
        (C.iCycles (k+1) (z b))) = symbol B (star p _) x b) ∧
      Function.Bijective (fun b => C.homologyπ (k+1) (z b))

end IndexGeometry.TOP05.SphereMooreSpec
