import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesColumnExcision
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesColumnNormal

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.JamesBonds.Charts.Relative.BoundarySpec
open HomologicalComplex
set_option backward.isDefEq.respectTransparency false

def result : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (G : Type) [AddCommGroup G]
    (hs : ∀ k, (dual n k G).ShortExact),
    ∃ B : ∀ k, relative n k G k ≃+ (Shape n k →₀ G),
    ∀ k (b : Shape n k) (d : Shape n (k+1)) (x : G),
      B k ((hs k).δ _ _ (adjacent n k)
        (homologyMap (dual n (k+1) G).f (deg n (k+1))
          ((B (k+1)).symm (Finsupp.single d x)))) b =
        ∑ j : Fin k, ((-1 : ℤ)^j.val) •
          (Nat.card {c : b.Cut // c.j = j ∧ c.refined = d} • x)

def sameOpen : Prop := ∀ {n k : ℕ} [IsEmpty (Shape n k)], U n k 1 ⊆ U n (k+1) 1

def backType := ∀ (n k : ℕ) [IsEmpty (Shape n k)],
    BasedMap (piece n k 1) (piece n (k+1) 1)

variable {n k : ℕ}

lemma same_open [IsEmpty (Shape n k)] : U n k 1 ⊆ U n (k+1) 1 := by
  rw [cover_U n k 1]
  simp

def back (n k : ℕ) [IsEmpty (Shape n k)] :
    BasedMap (piece n k 1) (piece n (k+1) 1) := by
  let g : Aug n k 1 → Aug n (k+1) 1 := Sum.map (Set.inclusion same_open) id
  have eg (x) : value n (k+1) 1 (g x) = value n k 1 x := by cases x <;> rfl
  let f := mk ∘ g
  have hf : ∀ x y, Setoid.ker (value n k 1) x y → f x = f y := by
    intro x y e
    apply mk_eq.mpr
    rw [eg,eg]
    exact e
  have hc : Continuous g := (continuous_inclusion same_open).sumMap continuous_id
  exact ⟨⟨Quot.lift f hf,continuous_quot_lift hf (mk_quotient.continuous.comp hc)⟩,rfl⟩

def emptyLayer : Prop :=
  ∀ (n k : ℕ) [IsEmpty (Shape n k)] (G : Type) [AddCommGroup G] (j : ℕ),
    IsZero (relative n k G j)

def shapeBounds : Prop :=
  ∀ {n k : ℕ}, Shape n k → 0 < n → 0 < k ∧ k ≤ n

def concentratedOfRange : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (G : Type) [AddCommGroup G],
    (∀ k, 0 < k → k ≤ n → ∀ j, k ≠ j → ∀ x : relative n k G j, x = 0) →
      Concentrated n G

end IndexGeometry.TOP05.JamesBonds.Charts.Relative.BoundarySpec
