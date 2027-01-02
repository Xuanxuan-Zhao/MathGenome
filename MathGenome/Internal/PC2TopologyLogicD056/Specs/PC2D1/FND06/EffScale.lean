import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D03_02
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RankMaps
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Order.Prod.Lex.Basic

namespace PC2D1.FND06.EffScale
open FND05 Lightface SequenceTrees C05_01 C05_02 RankMaps Filter
noncomputable section

abbrev CountOrd := {o : Ordinal.{0} // (Set.Iio o).Countable}
abbrev Entry := CountOrd ×ₗ ℕ
abbrev Tuple (n : ℕ) := Lex (Fin (n+1) → Entry)
abbrev Labels := Baire → ℕ → CountOrd
def tuple (r : Labels) (n : ℕ) (x : Baire) : Tuple n :=
  toLex fun i => toLex (r x i.val, x i.val)
def value (r : Labels) (n : ℕ) (x : Baire) : Ordinal.{1} :=
  Ordinal.typein (α := Tuple n) (· < ·) (tuple r n x)

def zip (x y : Baire) := real (![x,y] : Reals 2)
def Minimum (A : Set Baire) (r : Labels) (x : Baire) (n : ℕ) (y : Baire) :=
  zip x y ∈ A ∧ ∀ w, zip x w ∈ A → value r n (zip x y) ≤ value r n (zip x w)

def Regular (z : Base) (A : Set Baire) (T : Baire → Rooted) (r : Labels) : Prop :=
  (∀ x, x ∈ A ↔ WellFounded (Child (T x))) ∧
  (∀ x ∈ A, ∀ i, (r x i).val = nodeRank (T x) (StringCodes.decode i)) ∧
  (∀ x s, ∀ᶠ y in nhds x, s ∈ (T y).val.val ↔ s ∈ (T x).val.val) ∧
  RecursiveTest (m := 1) (r := 1) z
    (fun a x => StringCodes.decode (a 0) ∈ (T (x 0)).val.val)

def Comparisons (z : Base) (A : Set Baire) (r : Labels) : Prop :=
  ∃ L W : Lightface.Relation 1 2, Sigma11 z L ∧ Sigma11 z W ∧
    (∀ a x, x 1 ∈ A →
      (L a x ↔ x 0 ∈ A ∧ value r (a 0) (x 0) < value r (a 0) (x 1)) ∧
      (W a x ↔ x 0 ∈ A ∧ value r (a 0) (x 0) ≤ value r (a 0) (x 1))) ∧
    Pi11 (m := 1) (r := 2) z (fun a x => x 0 ∈ A ∧
      (x 1 ∉ A ∨ value r (a 0) (x 0) < value r (a 0) (x 1))) ∧
    Pi11 (m := 1) (r := 2) z (fun a x => x 0 ∈ A ∧
      (x 1 ∉ A ∨ value r (a 0) (x 0) ≤ value r (a 0) (x 1)))

def Stable (A : Set Baire) (r : Labels) : Prop :=
  ∀ (u : ℕ → Baire) (l : ℕ → Ordinal.{1}), (∀ i, u i ∈ A) →
    (∀ n, ∀ᶠ i in atTop, value r n (u i) = l n) →
    ∃ x ∈ A, Tendsto u atTop (nhds x) ∧ (∀ n, value r n x ≤ l n) ∧
      ∀ n, ∃ b, r x n ≤ b ∧ ∀ᶠ i in atTop, r (u i) n = b ∧ u i n = x n

def Nested (A : Set Baire) (r : Labels) : Prop :=
  ∀ x, (∃ y, zip x y ∈ A) →
    (∀ n, ∃ y, Minimum A r x n y) ∧
    ∀ m n, m ≤ n → ∀ y, Minimum A r x n y → Minimum A r x m y

def Expected.scale : Prop := ∀ z A, Pi11 z (reals A) →
  ∃ T r, Regular z A T r ∧ Comparisons z A r ∧ Stable A r ∧ Nested A r
end
end PC2D1.FND06.EffScale
