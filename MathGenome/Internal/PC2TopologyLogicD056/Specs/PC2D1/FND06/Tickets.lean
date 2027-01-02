import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
open MeasureTheory Filter
open scoped Topology symmDiff Classical
namespace PC2D1.FND06.Tickets
universe u
variable {X : Type u} [MeasurableSpace X]

def l1 (p q : X → ℝ) : ℝ := ∑' z, |p z - q z|

/-- Weights extended by zero off the Borel relation, on the already restricted space. -/
def Reiter (E : X → X → Prop) (p : ℕ → X → X → ℝ) : Prop :=
  (∀ j, Measurable (Function.uncurry (p j))) ∧
  (∀ j x z, 0 ≤ p j x z) ∧ (∀ j x z, p j x z ≠ 0 → E x z) ∧
  (∀ j x, HasSum (p j x) 1) ∧
  ∀ x y, E x y → Tendsto (fun j => l1 (p j x) (p j y)) atTop (𝓝 0)

def Enumerates (E : X → X → Prop) (g : ℕ → X → X) : Prop :=
  (∀ i, Measurable (g i)) ∧ ∀ x y, E x y ↔ ∃ i, g i x = y

abbrev Label (L D : ℕ) := (Fin L → Bool) × Fin D
abbrev Order (L D : ℕ) := Label L D ≃ Fin (Fintype.card (Label L D))

def namePrefix (b : X → ℕ → Bool) (L : ℕ) (z : X) : Fin L → Bool := fun i => b z i

def tickets (b : X → ℕ → Bool) (L D : ℕ) (q : X → ℝ) : Finset (Label L D) :=
  Finset.univ.filter fun t => ∃ z, namePrefix b L z = t.1 ∧ (t.2.val : ℝ) + 1 ≤ D * q z

def valid (D : ℕ) (q : X → ℝ) : Prop := ∀ z, ∃ k : ℕ, D * q z = (k : ℝ)

def samples (b : X → ℕ → Bool) (L D : ℕ) (q : X → ℝ) (o : Order L D) (x z : X) : Prop :=
  if Set.InjOn (namePrefix b L) (Function.support q) ∧ valid D q then
    ∃ t ∈ tickets b L D q, namePrefix b L z = t.1 ∧ (t.2.val : ℝ) + 1 ≤ D * q z ∧
      ∀ u ∈ tickets b L D q, o t ≤ o u
  else z = x

def loss (μ : Measure X) (g : ℕ → X → X) (n : ℕ) (s : X → X) : ℝ :=
  ∑ i ∈ Finset.range n, μ.real {x | s x ≠ s (g i x)}

def Stage (μ : Measure X) (E : X → X → Prop) (g : ℕ → X → X)
    (p : ℕ → X → X → ℝ) (b : X → ℕ → Bool) (n : ℕ) (δ : ℝ) : Prop :=
  ∃ (j L D : ℕ) (q : X → X → ℝ) (A B C : Set X) (s : Order L D → X → X),
    0 < D ∧ Measurable (Function.uncurry q) ∧
    (∀ x, (Function.support (q x)).Finite ∧ HasSum (q x) 1 ∧
      (∀ z, 0 ≤ q x z ∧ (q x z ≠ 0 → E x z) ∧ ∃ r : ℚ, q x z = r) ∧
      l1 (p j x) (q x) < δ) ∧
    (∀ U ∈ [A,B,C], MeasurableSet U ∧ μ.real U < δ) ∧
    (∀ x ∉ A, ∀ i < n, l1 (p j x) (p j (g i x)) < δ) ∧
    (∀ x ∉ B, Set.InjOn (namePrefix b L)
      (Function.support (q x) ∪ ⋃ i < n, Function.support (q (g i x)))) ∧
    (∀ x ∉ C, valid D (q x) ∧ ∀ i < n, valid D (q (g i x))) ∧
    (∀ o, Measurable (s o) ∧ ∀ x, E x (s o x) ∧ samples b L D (q x) o x (s o x)) ∧
    (∀ x ∉ A ∪ B ∪ C, ∀ i < n,
      let y := g i x
      let T := fun w => tickets b L D (q w)
      (T x).card = D ∧ (T y).card = D ∧
      ((T x ∆ T y).card : ℝ) / D = l1 (q x) (q y) ∧ l1 (q x) (q y) < 3 * δ) ∧
    (∑ o, loss μ g n (s o)) ≤ Fintype.card (Order L D) * (6 * n * δ)

namespace Expected

def stage : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (E : X → X → Prop), Equivalence E →
    ∀ (g : ℕ → X → X), Enumerates E g →
    ∀ (p : ℕ → X → X → ℝ), Reiter E p →
    ∀ (b : X → ℕ → Bool), Measurable b → Function.Injective b →
    ∀ n : ℕ, 0 < n → Stage μ E g p b n ((2 : ℝ)⁻¹ ^ n / (20 * n))

/-- g 0 denotes the paper's first group element. -/
def selectors : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (E : X → X → Prop), Equivalence E →
    ∀ (g : ℕ → X → X), Enumerates E g →
    ∀ (p : ℕ → X → X → ℝ), Reiter E p →
    ∃ s : ℕ → X → X, (∀ n, Measurable (s n)) ∧ (∀ n x, E x (s n x)) ∧
      ∀ n i, i < n → μ.real {x | s n x ≠ s n (g i x)} < (2 : ℝ)⁻¹ ^ n

end Expected
end PC2D1.FND06.Tickets
