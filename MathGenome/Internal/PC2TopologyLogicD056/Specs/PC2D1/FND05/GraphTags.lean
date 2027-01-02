import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.EffectiveSyntax

namespace PC2D1.FND05.GraphTags
open EffectiveSyntax
universe u
/- A finite signature is its list of arities in symbol order. Both languages
use named variables and the complete basis negation, conjunction, existence. -/
inductive RelF where
  | atom (r : ℕ) (xs : List ℕ)
  | neg (p : RelF)
  | conj (p q : RelF)
  | ex (x : ℕ) (p : RelF)

def RelF.valid (s : List ℕ) (l : List ℕ) : RelF → Prop
  | .atom r xs => s[r]? = some xs.length ∧ ∀ x ∈ xs, x ∈ l
  | .neg p => p.valid s l
  | .conj p q => p.valid s l ∧ q.valid s l
  | .ex x p => p.valid s (x::l)

inductive Name where
  | src (x : ℕ)
  | d | t (r : ℕ) | b (r i : ℕ)
  | tuple | slot
  deriving DecidableEq

inductive GraphF where
  | edge (x y : Name)
  | neg (p : GraphF)
  | conj (p q : GraphF)
  | ex (x : Name) (p : GraphF)

def GraphF.closedIn (l : List Name) : GraphF → Prop
  | .edge x y => x ∈ l ∧ y ∈ l
  | .neg p => p.closedIn l
  | .conj p q => p.closedIn l ∧ q.closedIn l
  | .ex x p => p.closedIn (x::l)

variable {M V : Type u}
abbrev Relations (M : Type u) := ℕ → List M → Prop

def RelF.holds (R : Relations M) (a : ℕ → M) : RelF → Prop
  | .atom r xs => R r (xs.map a)
  | .neg p => ¬ p.holds R a
  | .conj p q => p.holds R a ∧ q.holds R a
  | .ex x p => ∃ m, p.holds R (Function.update a x m)

def GraphF.holds (E : V → V → Prop) (a : Name → V) : GraphF → Prop
  | .edge x y => E (a x) (a y)
  | .neg p => ¬ p.holds E a
  | .conj p q => p.holds E a ∧ q.holds E a
  | .ex x p => ∃ v, p.holds E (Function.update a x v)

def markers (s : List ℕ) : List Name :=
  .d :: (List.range s.length).flatMap fun r =>
    .t r :: (List.range (s[r]?.getD 0)).map (.b r)

-- Number positions from the right, starting at zero.
def slots (r : ℕ) : List ℕ → GraphF
  | [] => .edge (.t r) .tuple
  | x::xs => .conj (.ex .slot (.conj (.edge .tuple .slot)
      (.conj (.edge (.b r xs.length) .slot) (.edge .slot (.src x))))) (slots r xs)

def translate : RelF → GraphF
  | .atom r xs => .ex .tuple (slots r xs)
  | .neg p => .neg (translate p)
  | .conj p q => .conj (translate p) (translate q)
  | .ex x p => .ex (.src x) (.conj (.edge .d (.src x)) (translate p))

def sentence (s : List ℕ) (p : RelF) : GraphF :=
  (markers s).foldr GraphF.ex (.conj (.ex .tuple (.edge .d .tuple)) (translate p))

def RelF.code : RelF → ℕ
  | .atom r xs => node 6 r (pack xs)
  | .neg p => node 4 0 p.code
  | .conj p q => node 7 p.code q.code
  | .ex x p => node 8 x p.code

def Name.code : Name → ℕ
  | .src x => Nat.pair 0 x
  | .d => Nat.pair 1 0
  | .t r => Nat.pair 2 r
  | .b r i => Nat.pair 3 (Nat.pair r i)
  | .tuple => Nat.pair 4 0
  | .slot => Nat.pair 5 0

def GraphF.code : GraphF → ℕ
  | .edge x y => node 6 x.code y.code
  | .neg p => node 4 0 p.code
  | .conj p q => node 7 p.code q.code
  | .ex x p => node 8 x.code p.code

def readTuple (E : V → V → Prop) (a : Name → V) (r : ℕ) (ys : List V) : Prop :=
  ∃ v, E (a (.t r)) v ∧ ∀ i y, ys.reverse[i]? = some y →
    ∃ z, E v z ∧ E (a (.b r i)) z ∧ E z y

def effectiveSpec : Prop :=
  Function.Injective RelF.code ∧ Function.Injective GraphF.code ∧
  ∀ s, ∃ f : ℕ → ℕ, Computable f ∧ ∀ p, f p.code = (sentence s p).code

def closedSpec : Prop := ∀ s p, RelF.valid s [] p → (sentence s p).closedIn []

def transferSpec : Prop :=
  ∀ {M V : Type u} (R : Relations M) (E : V → V → Prop) (a : Name → V)
    (j : M → V) (ρ : ℕ → M) (s : List ℕ) (l : List ℕ) (p : RelF),
    p.valid s l → (∀ x ∈ l, a (.src x) = j (ρ x)) →
    (∀ v, E (a .d) v ↔ ∃ m, j m = v) →
    (∀ r ys, s[r]? = some (List.length ys) → (R r ys ↔ readTuple E a r (ys.map j))) →
    ((translate p).holds E a ↔ p.holds R ρ)

def expansionSpec : Prop :=
  ∀ (M : Type u) (R : Relations M) (s : List ℕ),
    ∃ (V : Type u) (E : V → V → Prop) (a : Name → V) (j : M → V),
      Function.Injective j ∧ Function.Injective a ∧
      (∀ x m, a x ≠ j m) ∧ (∀ v, E (a .d) v ↔ ∃ m, j m = v) ∧
      ∀ r ys, s[r]? = some (List.length ys) → (R r ys ↔ readTuple E a r (ys.map j))

def satSpec : Prop :=
  ∀ s p, RelF.valid s [] p →
    ((∃ (M : Type u) (_ : Nonempty M) (R : Relations M) (ρ : ℕ → M), p.holds R ρ) ↔
     ∃ (V : Type u) (_ : Nonempty V) (E : V → V → Prop) (a : Name → V),
       (sentence s p).holds E a)
end PC2D1.FND05.GraphTags
