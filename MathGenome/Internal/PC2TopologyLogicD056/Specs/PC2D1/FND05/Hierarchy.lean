import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Oracle
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Arithmetic

namespace PC2D1.FND05.Hierarchy
open PC2D1.FND04 Arithmetic PairData

/-- Each move is one number coding a whole nonempty block. A singleton
block already ranges over all numbers. The matrix can ignore any move.
The initial list consists of the free input coordinates in order. -/
def search (D : Set ℕ) : ℕ → Bool → List ℕ → Prop
  | 0, _, xs => tupleT xs ∈ D
  | n+1, true, xs => ∃ y : ℕ, search D n false (xs ++ [y])
  | n+1, false, xs => ∀ y : ℕ, search D n true (xs ++ [y])

/-- One total oracle decision procedure for the entire matrix. -/
def alternating (firstEx : Bool) (n : ℕ) (X : Set ℕ) {k : ℕ}
    (A : Set (Fin k → ℕ)) : Prop :=
  0 < n ∧ ∃ D, Oracle.turingLE D X ∧
    ∀ x, x ∈ A ↔ search D n firstEx (List.ofFn x)

def sigma (n : ℕ) (X : Set ℕ) {k : ℕ} (A : Set (Fin k → ℕ)) : Prop :=
  alternating true n X A

def pi (n : ℕ) (X : Set ℕ) {k : ℕ} (A : Set (Fin k → ℕ)) : Prop :=
  alternating false n X A

def delta (n : ℕ) (X : Set ℕ) {k : ℕ} (A : Set (Fin k → ℕ)) : Prop :=
  sigma n X A ∧ pi n X A

/-- Unary specialization. Use X = ∅ for the unrelativized classes. -/
def unary (A : Set ℕ) : Set (Fin 1 → ℕ) := {x | x 0 ∈ A}

/-- Bounded syntax in the expanded language, including the unary
predicate at arbitrary terms. Boolean connectives expand to neg and imp. -/
inductive Bounded : Fm [1] → Prop where
  | equal (s t : Tm [1]) : Bounded (.equal s t)
  | oracle (t : Tm [1]) : Bounded (Arithmetic.X t)
  | cmp (strict : Bool) (s t : Tm [1]) : Bounded (comparison strict s t)
  | neg {a} : Bounded a → Bounded a.neg
  | imp {a b} : Bounded a → Bounded b → Bounded (a.imp b)
  | all (strict : Bool) (x : ℕ) (t : Tm [1]) {a} :
      x ∉ t.varFinset → Bounded a → Bounded (boundedAll strict x t a)
  | ex (strict : Bool) (x : ℕ) (t : Tm [1]) {a} :
      x ∉ t.varFinset → Bounded a → Bounded (boundedEx strict x t a)
  | alpha {a b} : Bounded a → a.Alpha b → Bounded b

def hasPrefix : ℕ → Bool → Fm [1] → Prop
  | 0, _, a => Bounded a
  | n+1, true, a => ∃ x xs b, hasPrefix n false b ∧ a = exBlock (x :: xs) b
  | n+1, false, a => ∃ x xs b, hasPrefix n true b ∧ a = allBlock (x :: xs) b

@[instance_reducible] def expansion (X : Set ℕ) : (lang [1]).Structure ℕ :=
  standardExpansion [1] (fun {n} r v =>
    v ⟨0, by
      have h : 1 = n := by
        have he : r.val = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ r.val.isLt))
        have hr := r.property
        rw [he] at hr
        exact hr
      exact h ▸ Nat.zero_lt_one⟩ ∈ X)

/-- Variables below k are inputs. Other free variables have fixed
numerical values, of which a finite formula can use only finitely many. -/
def defines (X : Set ℕ) (a : Fm [1]) {k : ℕ} (A : Set (Fin k → ℕ)) : Prop :=
  letI := expansion X
  ∃ p : ℕ → ℕ, ∀ x, x ∈ A ↔
    a.toFOL.Realize (fun i => if h : i < k then x ⟨i,h⟩ else p i)

def arithmetic (firstEx : Bool) (n : ℕ) (X : Set ℕ) {k : ℕ}
    (A : Set (Fin k → ℕ)) : Prop :=
  0 < n ∧ ∃ a, hasPrefix n firstEx a ∧ defines X a A

def arithSigma (n : ℕ) (X : Set ℕ) {k : ℕ} (A : Set (Fin k → ℕ)) : Prop :=
  arithmetic true n X A

def arithPi (n : ℕ) (X : Set ℕ) {k : ℕ} (A : Set (Fin k → ℕ)) : Prop :=
  arithmetic false n X A

def arithDelta (n : ℕ) (X : Set ℕ) {k : ℕ} (A : Set (Fin k → ℕ)) : Prop :=
  arithSigma n X A ∧ arithPi n X A

namespace Expected
def searchType := Set ℕ → ℕ → Bool → List ℕ → Prop
def classType := ℕ → Set ℕ → {k : ℕ} → Set (Fin k → ℕ) → Prop
def alternatingType := Bool → classType
def unaryType := Set ℕ → Set (Fin 1 → ℕ)
def BoundedType := Fm [1] → Prop
def BoundedValue := @PC2D1.FND05.Hierarchy.Bounded
def hasPrefixType := ℕ → Bool → Fm [1] → Prop
def expansionType := Set ℕ → (lang [1]).Structure ℕ
def definesType := Set ℕ → Fm [1] → {k : ℕ} → Set (Fin k → ℕ) → Prop
end Expected
end PC2D1.FND05.Hierarchy
