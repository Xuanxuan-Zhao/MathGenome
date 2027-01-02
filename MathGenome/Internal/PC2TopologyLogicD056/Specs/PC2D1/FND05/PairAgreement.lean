import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PairStages

namespace PC2D1.FND05.PairAgreement
open PairStages Oracle StageApprox
noncomputable section

def LeftOf (b a : Node) : Prop :=
  ∃ p t u : Node, b = p ++ false :: t ∧ a = p ++ true :: u

def Visits (a : Node) (s : ℕ) : Prop :=
  a.length ≤ s ∧ a = (path s).1.take a.length

def height (a : Node) (s : ℕ) := (readBook (state s).1 a).1
def barrier (a : Node) (s : ℕ) := (readBook (state s).1 a).2

def Expands (a : Node) (s : ℕ) : Prop :=
  Visits a s ∧ a.length % 2 = 0 ∧ agreesTo s (state s).2 a.length (height a s) = true

def value (a : Node) (s x : ℕ) (i : Bool) :=
  phiStage (index a.length i) (sets i s) x s

def search (a : Node) (b x : ℕ) : Part ℕ :=
  Nat.rfindOpt fun s =>
    if b ≤ s ∧ height a s < height a (s+1) ∧ x < height a (s+1)
    then value a s x false else none

def Quiet (a : Node) (b : ℕ) : Prop :=
  ∀ s ≥ b, a.length ≤ s ∧ ¬ LeftOf (path s).1 a ∧
    ∀ n x, action s = some (n,x) → a.length < n

def Common (a : Node) (f : ℕ → ℕ) : Prop :=
  ∀ x i, f x ∈ phi (index a.length i) (finalSet i) x

namespace Expected

def expansions : Prop := ∀ (a : Node) f, a.length % 2 = 0 →
  (∀ b : ℕ, ∃ s ≥ b, Visits a s) → Common a f →
  ∀ b x : ℕ, ∃ s ≥ b, Expands a s ∧ x < height a (s+1)

def survival : Prop := ∀ a b, Quiet a b → ∀ s ≥ b, Expands a s →
  ∀ t > s, Expands a t → (∀ r, s < r → r < t → ¬ Expands a r) →
  ∃ i, ∀ x < height a (s+1), ∃ y u, u ≤ barrier a (s+1) ∧
    (∀ r, s ≤ r → r ≤ t → Seen (sets i r) (index a.length i) x r y u) ∧
    ∀ j, value a s x j = some y ∧ value a t x j = some y

def computes : Prop := ∀ (a : Node) f, a.length % 2 = 0 →
  (∀ b : ℕ, ∃ s ≥ b, Visits a s) →
  (∃ b : ℕ, ∀ s ≥ b, ¬ LeftOf (path s).1 a) → Common a f →
  (∃ b, Quiet a b ∧
    (∀ s ≥ b, Expands a s → ∀ x < height a (s+1), ∀ i, value a s x i = some (f x)) ∧
    search a b = fun x => Part.some (f x)) ∧ Computable f

end Expected
end
end PC2D1.FND05.PairAgreement
