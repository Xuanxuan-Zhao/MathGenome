import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.CoefficientLift
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.FrobeniusBasis

noncomputable section
namespace JointFoundations.FND03.Valued
open Set Submodule
universe u v
variable {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
  {A : ValuationSubring K} {B : ValuationSubring F}

def ChainBasis (i : IsValuedEmbedding A B (algebraMap K F)) (p : ℕ)
    (S : Set (Residue B)) : Prop :=
  letI := (residueMap i).toAlgebra
  1 ∈ S ∧ LinearIndepOn (Residue A) id S ∧ span (Residue A) S = ⊤ ∧
  (∀ x ∈ S, x ^ p ∈ S) ∧
  (∀ x ∈ S, x ≠ 1 → x ∉ range (residueMap i)) ∧
  BijOn (fun z : Residue B × ℕ => z.1 ^ (p ^ z.2))
    ((S \ ((fun x : Residue B => x ^ p) '' S)) ×ˢ univ) (S \ {1}) ∧
  (span (Residue A) (insert 1 ((fun x : Residue B => x ^ p) '' S)) : Set (Residue B)) =
    range (fun x : Residue B => x ^ p)

def Laws.coordinateChains : Prop :=
  ∀ {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    {A : ValuationSubring K} {B : ValuationSubring F}
    (i : IsValuedEmbedding A B (algebraMap K F)) (p : ℕ) (t : F),
    ResidueCoordinate i p t → ∃ S, ChainBasis i p S

def Laws.coordinateDensity : Prop :=
  ∀ {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    {A : ValuationSubring K} {B : ValuationSubring F}
    (i : IsValuedEmbedding A B (algebraMap K F)) (p : ℕ) (t : F),
    ResidueCoordinate i p t → ∀ S, ChainBasis i p S →
    ∃ (D : Subfield K) (M : Subfield F) (b : Residue B → F),
      residue A '' (D : Set K) = univ ∧
      (∀ x ∈ D, x ≠ 0 → ∃ n : ℤ, A.valuation x = A.valuation ((p : K)^n)) ∧
      (∀ x ∈ D, algebraMap K F x ∈ M) ∧ t ∈ M ∧
      residue B '' (M : Set F) = univ ∧
      (∀ x ∈ M, x ≠ 0 → ∃ n : ℤ, B.valuation x = B.valuation ((p : F)^n)) ∧
      IsHenselization.{v,v,v} (B.comap (algebraMap (IntermediateField.adjoin K (M : Set F)) F)) B ∧
      b 1 = 1 ∧
      (∀ x ∈ S, b x ∈ M ∧ b x ∈ B ∧ residue B (b x) = x ∧ b (x^p) = b x ^ p) ∧
      (∀ (s : Finset S) (c : S → K) (m : S), m ∈ s →
        (∀ j ∈ s, Divides A (c m) (c j)) →
        value B (∑ j ∈ s, c j • b j) = value B (algebraMap K F (c m))) ∧
      (∀ (x : F) (γ : Gamma B), ∃ y ∈ span K (b '' S), ↑γ < value B (x-y)) ∧
      (∀ x ∈ M, x ∈ B → ∃ (s : Finset S) (c : S → K),
        (∀ j, c j ∈ D ∧ c j ∈ A) ∧
        value B (p : F) ≤ value B (x - ∑ j ∈ s, c j • b j))
end JointFoundations.FND03.Valued
