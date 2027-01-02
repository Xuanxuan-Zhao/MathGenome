import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_01

namespace PC2D1.FND05.C02_05
open Enumeration FND04.PairData Register

abbrev Table := List (ℕ × ℕ)
def encode (l : Table) := StringCodes.code (l.map fun p => pairT p.1 p.2)
def table (n : ℕ) : Table := (StringCodes.decode n).map fun u => (fstT u, sndT u)
def Valid (l : Table) := l.Pairwise fun a b => a.1 < b.1
def lookup (l : Table) (x : ℕ) : Part ℕ := Part.ofOption (l.lookup x)
def Included (l : Table) (f : ℕ → Part ℕ) := ∀ p ∈ l, p.2 ∈ f p.1
def Witnesses (P : Set (ℕ → Part ℕ)) (D : Set ℕ) :=
  (∀ n ∈ D, Valid (table n)) ∧
  ∀ f, Partrec f → (f ∈ P ↔ ∃ n ∈ D, Included (table n) f)

def meets : Set (ℕ → Part ℕ) := {f | ∃ x, x ∉ K ∧ (f x).Dom}
def seven : Set (ℕ → Part ℕ) := {f | ∃ x, 7 ∈ f x}
def infDom : Set (ℕ → Part ℕ) := {f | {x | (f x).Dom}.Infinite}

namespace Spec
def effectiveLookup : Prop :=
  (∀ l, table (encode l) = l) ∧ (∀ n, encode (table n) = n) ∧
  (∀ l, Valid l → ∀ x y, y ∈ lookup l x ↔ (x,y) ∈ l) ∧
  ∃ t : ℕ → ℕ, Computable t ∧ ∀ n, phi (t n) = lookup (table n)
def riceShapiro : Prop :=
  ∀ P, CE (indexSet P) ↔ ∃ D, CE D ∧ Witnesses P D
def arbitrary : Prop :=
  Witnesses meets {n | ∃ x ∉ K, ∃ y, n = encode [(x,y)]} ∧ ¬ CE (indexSet meets)
def valueSeven : Prop :=
  let D := Set.range (fun x => encode [(x,7)])
  CE D ∧ Witnesses seven D ∧ CE (indexSet seven) ∧ ¬ DecidableSet (indexSet seven)
def infiniteDomain : Prop :=
  (∀ l, Valid l → Partrec (lookup l) ∧ Included l (lookup l) ∧ lookup l ∉ infDom ∧
    ∃ g : ℕ → ℕ, Computable g ∧ Included l (fun x => Part.some (g x)) ∧
      ∀ x, g x = (l.lookup x).getD 0) ∧
  ¬ ∃ D, Witnesses infDom D
end Spec
end PC2D1.FND05.C02_05
