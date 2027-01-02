import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BranchTables

open JointFoundations.FND02
namespace PC2D1.FND06.NoDescentRank
open Iteration PadCompression BranchTables Core
universe u
noncomputable section
variable {t : OmegaTree.{u}}

def Anc (t : OmegaTree.{u}) (m n : ℕ) := m < n ∧ ∃ j, Route t m n j
abbrev Through (t : OmegaTree.{u}) (n : ℕ) := {p : Branch t // ∃ i, p.b i = n}
abbrev Node (t : OmegaTree.{u}) (θ : Ordinal.{u}) :=
  Σ n, Through t n → Set.Iio θ

def Before {θ : Ordinal.{u}} (x y : Node t θ) :=
  Anc t y.1 x.1 ∧ ∀ p : Through t x.1,
    ∃ h, x.2 p < y.2 ⟨p.val,h⟩

def foundedExpected : Prop :=
  ∀ (t : OmegaTree.{u}) (θ : Ordinal.{u}), WellFounded (@Before t θ)

def num (i : ℕ) : ZFSet.{u} := (i : Ordinal.{u}).toZFSet
def real (p : Branch t) : ZFSet.{u} := ZFSet.range fun i => ZFSet.pair (num i) (num (p.b i))
def domain (t : OmegaTree.{u}) (n : ℕ) : ZFSet.{u} :=
  ZFSet.range fun p : Through t n => real p.val

/-- The same comparison without a global height cutoff. On ordinal tables
every predecessor stays under any bound on the old values. -/
def Edge (S : Stage.{u}) (R D x y : S.X) :=
  ∃ n f m g d e, kuratowski S.r n f x ∧ kuratowski S.r m g y ∧
    graphValue S.r R m n ∧ graphValue S.r D n d ∧ graphValue S.r D m e ∧
    graphOn S.r f d ∧ graphOn S.r g e ∧
    ∀ b, S.r b d → ∃ a c, graphValue S.r f b a ∧ graphValue S.r g b c ∧ S.r a c

def Ranks (S : Stage.{u}) (R D : S.X) (r : S.X → S.X) :=
  ∀ x, isOrdSet S.r (r x) ∧ ∀ z, S.r z (r x) ↔
    ∃ y, Edge S R D y x ∧ (S.r z (r y) ∨ z = r y)

def result (t : OmegaTree.{u}) (c : Collapse t) (a : ∀ p : Branch t, Row p) :=
  ∃ (R D F X : ∀ n, (t.M n).X) (r : ∀ n, (t.M n).X → (t.M n).X),
    (∀ n, (∀ i j, graphValue (t.M n).r (R n) i j ↔
      ∃ m k, Anc t m k ∧ c n i = num m ∧ c n j = num k) ∧
      (∀ i d, graphValue (t.M n).r (D n) i d ↔
        ∃ k, c n i = num k ∧ c n d = domain t k) ∧
      (∀ z, z ∈ c n (F n) ↔ ∃ (p : Branch t) (i : ℕ), p.b i = n ∧
        z = ZFSet.pair (real p) (c (p.b i) (a p i))) ∧
      c n (X n) = ZFSet.pair (num n) (c n (F n)) ∧
      Ranks (t.M n) (R n) (D n) (r n)) ∧
    (∀ m n j, Route t m n j → j (R m) = R n ∧ j (D m) = D n ∧
      ∀ x, j (r m x) = r n (j x)) ∧
    Descends t (fun n => r n (X n))

def expected : Prop := ∀ (t : OmegaTree.{u}), t.Nice → t.Marked →
  SetTheory.models (t.M 0).r Core.ZFC → WellFounded (t.M 0).r →
  D01_09b1.SmallSets (t.M 0) →
  ∀ (c : Collapse t) (θ : Ordinal.{u}) (a : ∀ p : Branch t, Row p),
    (∀ n, Mostowski.Images (t.M n).r (c n) ∧ Function.Injective (c n)) →
    (∀ p, Decreasing p (a p) ∧ Fits c p (a p) θ) → result t c a

end
end PC2D1.FND06.NoDescentRank
