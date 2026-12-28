import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.CoordinateDensity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ValueDensity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.KummerPrecision

namespace JointFoundations.FND03.Valued
universe u v
variable {F : Type v} [Field F]

def PowerTerm (T : Set F) (p : ℕ) (x : F) : Prop := ∃ u ∈ T, u^p = x

/-- T consists of single basis terms including their coefficients. Lists
allow repeated basis elements. The step takes any lower bound m on the
removed powers, in particular their least weight. -/
def LowReduction (B : ValuationSubring F) (p : ℕ) (T : Set F) : Prop :=
  let l := value B (p : F)
  (∀ (δ m : Gamma B), 0 < δ → 0 < m →
    ∀ (U : List F), (∀ u ∈ U, u ∈ T ∧ ↑m ≤ value B (u^p)) →
    ∀ r : F, ↑δ ≤ value B r →
    let P := (U.map (· ^ p)).sum
    let q := (1+P+r)/(1+U.sum)^p - 1
    l < value B (q - r/(1+P)) ∧
    ∃ D : List F, (∀ x ∈ D, x ∈ T ∧ ↑(m+δ) ≤ value B x) ∧
      l < value B (q - (r+D.sum))) ∧
  (∀ C : F, C^(p-1) = -(p : F) →
    ∀ b : F, 0 < value B b →
    ∃ (z : F) (L : List F), z ≠ 0 ∧ 1+b = z^p * (1+L.sum) ∧
      ∀ x ∈ L, x ∈ T ∧ 0 < value B x ∧ (PowerTerm T p x → l < value B x))

def Laws.lowPowers : Prop :=
  ∀ {K : Type u} [Field K] {F : Type v} [Field F] [CharZero F] [Algebra K F]
    {A : ValuationSubring K} {B : ValuationSubring F}
    (i : IsValuedEmbedding A B (algebraMap K F)) (p : ℕ) (t : F),
    (ValueCoordinate i p t →
      LowReduction B p {x | ∃ (n : ℤ) (a : K), algebraMap K F a * t^n = x}) ∧
    (ResidueCoordinate i p t →
      ∃ (S : Set (Residue B)) (b : Residue B → F), ChainBasis i p S ∧ b 1 = 1 ∧
        (∀ x ∈ S, b x ∈ B ∧ residue B (b x) = x ∧ b (x^p) = b x ^ p) ∧
        LowReduction B p {x | ∃ s ∈ S, ∃ a : K, a • b s = x})

end JointFoundations.FND03.Valued
