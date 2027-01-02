import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.LocalValues
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Infinitary
import Mathlib.SetTheory.Cardinal.Aleph

namespace PC2D1.FND06.GenericTypes
open Filter Set Infinitary Turbulent Ordinal Order
noncomputable section
open scoped Classical
universe u v w z

abbrev Stage := Iio (ω₁ : Ordinal.{0})
def first : Stage := ⟨0, lt_trans omega0_pos omega0_lt_omega_one⟩
def step (i : Stage) : Stage := ⟨succ i.val, (Cardinal.isSuccLimit_omega 1).succ_lt i.property⟩
abbrev Tup := Σ n : ℕ, Fin n → ℕ
def emptyTuple : Tup := ⟨0, Fin.elim0⟩
def add (t : Tup) (k : ℕ) : Tup := ⟨t.1+1, Fin.cons k t.2⟩
def rename (g : Equiv.Perm ℕ) (t : Tup) : Tup := ⟨t.1, g ∘ t.2⟩

variable {R : Type u} {F : Type v} {a : R → ℕ} {b : F → ℕ}
  {X : Type w} {G : Type z}

abbrev Atom (a : R → ℕ) (b : F → ℕ) (n : ℕ) :=
  (Term b n × Term b n) ⊕ (Σ r, Fin (a r) → Term b n)
def test {n} : Atom a b n → Formula a b n
  | .inl p => .eq p.1 p.2
  | .inr p => .rel p.1 p.2

abbrev Code (X : Type w) := Tup → X → ℕ
abbrev Data (a : R → ℕ) (b : F → ℕ) (i : Stage) :=
  ℕ × ((Σ n, Atom a b n) → Bool) × (Iio i → ℕ) × (Iio i → ℕ → Bool)

def raw (M : X → Model a b ℕ) (i : Stage) (c : Iio i → Code X)
    (t : Tup) (x : X) : Data a b i :=
  (if i = first then t.1 else 0,
   fun p => decide (i = first ∧ ∃ h : p.1 = t.1,
     Sat (M x) (test p.2) (h.symm ▸ t.2)),
   fun j => if i = step j.val ∨ (¬ ∃ k, i = step k) then c j t x else 0,
   fun j m => decide (i = step j.val ∧ ∃ k, c j (add t k) x = m))

variable [TopologicalSpace X]
def Valid (M : X → Model a b ℕ) (C : Stage → Code X) : Prop :=
  ∀ i, (∀ t, @Measurable X ℕ (borel X) _ (C i t)) ∧
    (∀ x y g, Iso g (M x) (M y) → ∀ t, C i t x = C i (rename g t) y) ∧
    (∀ᶠ x in residual X, ∀ t, C i t x ≠ 0) ∧
    ∃ r : Data a b i → ℕ, Measurable r ∧
      (∀ d e, r d ≠ 0 → r d = r e → d = e) ∧
      ∀ t x, C i t x = r (raw M i (fun j => C j.val) t x)

def Matches (C : Stage → Code X) (i : Stage) (p : X × X) (s t : Tup) :=
  C i s p.1 = C i t p.2

def Stable (C : Stage → Code X) : Prop :=
  (∀ i j, i ≤ j → ∀ᶠ p in residual (X × X), ∀ s t,
    Matches C j p s t → Matches C i p s t) ∧
  ∃ i, ∀ j, i ≤ j → ∀ᶠ p in residual (X × X),
    Matches C i p emptyTuple emptyTuple ∧
    ∀ s t, Matches C i p s t ↔ Matches C j p s t

def Expected.genericTypes : Prop :=
  ∀ {R : Type u} {F : Type v} {a : R → ℕ} {b : F → ℕ} [Countable R] [Countable F]
    {X : Type w} {G : Type z}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [TopologicalSpace X] [PolishSpace X] [Nonempty X]
    [MulAction G X] [ContinuousSMul G X],
    IsTurbulent G X → ∀ M : X → Model a b ℕ,
    @Measurable X _ (borel X) _ M →
    (∀ x (g : G), ∃ e, Iso e (M x) (M (g • x))) →
    (∃ C, Valid M C ∧ Stable C) ∧
    ∀ᶠ p in residual (X × X), ∃ e, Iso e (M p.1) (M p.2)

end
end PC2D1.FND06.GenericTypes
