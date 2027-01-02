import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ProjectiveScale
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PD

namespace PC2D1.FND06.ScaleOrders
open PC2D1.FND05.SequenceTrees (Baire)
open ProjectiveScale Projective
universe u v

def Enumeration (s : ℕ ≃ List ℕ) : Prop :=
  s 0 = [] ∧ ∀ i j, (s i).IsPrefix (s j) → i ≤ j

def attach (s : List ℕ) (a : Baire) : Baire :=
  fun i => if h : i < s.length then s[i] else a (i - s.length)

/-- A response at digit k may inspect the input through digit k. -/
def Causal (d : ℕ) (f : Baire → Baire) : Prop :=
  ∀ (a b : Baire) (k : ℕ), (∀ j < k + d, a j = b j) → f a k = f b k

variable {X : Type u} (B : Set (X × Baire))
def domain : Set X := {x | ∀ a : Baire, (x,a) ∈ B}

def point (x : domain B) (t : List ℕ) (a : Baire) : B :=
  ⟨(x.val, attach t a), x.property _⟩

def responds (φ : ℕ → B → Ordinal.{v}) (s : ℕ ≃ List ℕ)
    (i : ℕ) (x y : domain B) : Prop :=
  ∃ f, Causal 1 f ∧ ∀ a, φ i (point B x (s i) a) ≤ φ i (point B y (s i) (f a))

def Orders (φ : ℕ → B → Ordinal.{v}) (s : ℕ ≃ List ℕ)
    (ψ : ℕ → domain B → Ordinal.{u}) : Prop :=
  ∀ i, let r := responds B φ s i
       (∀ x, r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧
       (∀ x y, r x y ∨ r y x) ∧ WellFounded (fun x y => ¬ r y x) ∧
       ∀ x y, ψ i x ≤ ψ i y ↔ r x y

def Paired (ψ ρ : ℕ → domain B → Ordinal.{u}) : Prop :=
  ∀ i x y, ρ i x ≤ ρ i y ↔
    ψ 0 x < ψ 0 y ∨ (ψ 0 x ≤ ψ 0 y ∧ ψ i x ≤ ψ i y)

namespace Expected
def enumeration : Prop := ∃ s, Enumeration s

def scaleOrders : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] [PolishSpace Y], PD →
    ∀ (n : ℕ+) (D : Set (Y × Baire)) (φ : ℕ → D → Ordinal.{v})
      (s : ℕ ≃ List ℕ), Enumeration s →
      sigma n (comparison D φ (· ≤ ·)) → sigma n (comparison D φ (· < ·)) →
      ∃ ψ ρ : ℕ → domain D → Ordinal.{u}, Orders D φ s ψ ∧ Paired D ψ ρ ∧
        pi (n+1) (comparison (domain D) ρ (· ≤ ·)) ∧
        pi (n+1) (comparison (domain D) ρ (· < ·))
end Expected
end PC2D1.FND06.ScaleOrders
