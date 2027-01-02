import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.CompactData

namespace PC2D1.FND05.ImageModulus
open MetricNames CompactData RationalCodes
universe u v
variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

def centers (a : ℕ → X) (f : X → Y) (i : ℕ) : Set.range f :=
  ⟨f (a i), a i, rfl⟩

def Modulus (f : X → Y) (m : ℕ → ℕ) : Prop :=
  ∀ n x y, dist x y < error (m n) → dist (f x) (f y) < error n

/-- The modulus and net procedures take the realizer index, the program
for the encoded lists of net indices, and precision. The point procedure
takes the realizer index, dense index and precision. -/
def uniformSpec : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] [CompleteSpace X]
    (a : ℕ → X) (b : ℕ → Y), Presentation a → Presentation b →
    ∃ (M : ℕ × ℕ × ℕ → Part ℕ) (N : ℕ × ℕ × ℕ → Part (List ℕ))
      (P : ℕ × ℕ × ℕ → Part ℕ), Partrec M ∧ Partrec N ∧ Partrec P ∧
      ∀ (f : X → Y) e r (l : ℕ → List ℕ), Realizes a b ∅ e f →
        Oracle.computes r ∅ (fun n => Encodable.encode (l n)) →
        (∀ n, IsNet a n (l n)) →
        ∃ (m : ℕ → ℕ) (p : ℕ × ℕ → ℕ), Computable m ∧ Computable p ∧
          Modulus f m ∧ (∀ i, Valid b (fun n => p (i,n)) (f (a i))) ∧
          (∀ i n, p (i,n) ∈ P (e,i,n)) ∧
          ∀ n, m n ∈ M (e,r,n) ∧ l (m n) ∈ N (e,r,n) ∧
            IsNet (centers a f) n (l (m n))

def imageSpec : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (a : ℕ → X) (b : ℕ → Y) (f : X → Y), ComputablyCompact a →
    Presentation b → ComputableMap a b ∅ f →
    (∃ m, Computable m ∧ Modulus f m) ∧ ComputablyCompact (centers a f) ∧
      IsCompact (Set.range f)

end PC2D1.FND05.ImageModulus
