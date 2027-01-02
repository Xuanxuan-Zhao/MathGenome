import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GameRules

namespace PC2D1.FND06.C06_01
open GameRules
open PC2D1.FND05.SequenceTrees (Word Baire body initial)
open PC2D1.FND05.SequenceTrees renaming Tree → PlayTree, Stream → Run
open scoped List
universe u
variable {M : Type u}

def HasWin (G : Game M) (p : Player) := ∃ S, Winning G p S

def other : Player → Player
  | .I => .II
  | .II => .I

def full (A : Set Baire) : Game ℕ where
  tree := ⟨Set.univ, fun _ _ _ _ => trivial⟩
  root := trivial
  pruned := fun _ _ => ⟨0, trivial⟩
  payoff := A
  legal := fun _ _ _ => trivial

def legalWords (G : Game M) (e : M ↪ ℕ) := List.map e '' G.tree.val

def legalRuns (G : Game M) (e : M ↪ ℕ) : Set Baire :=
  {y | ∀ n, initial y n ∈ legalWords G e}

def firstError (G : Game M) (e : M ↪ ℕ) (y : Baire) (n : ℕ) :=
  initial y n ∈ legalWords G e ∧ initial y (n+1) ∉ legalWords G e

def errorsII (G : Game M) (e : M ↪ ℕ) : Set Baire :=
  {y | ∃ n, firstError G e y n ∧ (n+1) % 2 = 0}

def coded (G : Game M) (e : M ↪ ℕ) : Set Baire :=
  (fun x => e ∘ x) '' G.payoff ∪ errorsII G e

def prepend (d : M) (T : PlayTree M) : PlayTree M :=
  ⟨{s | s = [] ∨ ∃ t ∈ T.val, s = d :: t}, by
    rintro s t h (rfl | ⟨t, ht, rfl⟩)
    · exact Or.inl (by simpa using h)
    · rcases List.prefix_cons_iff.mp h with h | ⟨a,rfl,ha⟩
      · exact Or.inl h
      · exact Or.inr ⟨a,T.property ha ht,rfl⟩⟩

def dummy (G : Game M) (d : M) : Game M where
  tree := prepend d G.tree
  root := Or.inl rfl
  pruned := by
    rintro s (rfl | ⟨s,hs,rfl⟩)
    · exact ⟨d,Or.inr ⟨[],G.root,rfl⟩⟩
    obtain ⟨a,ha⟩ := G.pruned s hs
    exact ⟨a,Or.inr ⟨_,ha,rfl⟩⟩
  payoff := {x | x ∈ body (prepend d G.tree) ∧ (fun n => x (n+1)) ∉ G.payoff}
  legal := fun _ h => h.1

namespace Expected
def interaction : Prop :=
  ∀ {M : Type u} (G : Game M) (S T : PlayTree M),
    Strategy G .I S → Strategy G .II T → ∃! x, x ∈ body S ∩ body T

def exclusive : Prop :=
  ∀ {M : Type u} (G : Game M), ¬ (HasWin G .I ∧ HasWin G .II)

def restriction : Prop :=
  ∀ {M : Type u} (G : Game M) (p : Player) (S : PlayTree M), Strategy G p S →
    ∀ m (s : Word M), (s ∈ (through S m).val ↔
      s.length ≤ m ∧ ∃ x ∈ body S, initial x s.length = s) ∧
      (s.length < m → ∀ a, s ++ [a] ∈ (through S m).val ↔ s ++ [a] ∈ S.val)

def codingTopology : Prop :=
  ∀ {M : Type u} (G : Game M) (e : M ↪ ℕ),
    legalRuns G e = (fun x => e ∘ x) '' body G.tree ∧
    IsClosed (legalRuns G e) ∧ IsOpen (errorsII G e)

def reachable : Prop :=
  ∀ {M : Type u} (G : Game M) (e : M ↪ ℕ) (p : Player) (S : PlayTree ℕ),
    Winning (full (coded G e)) p S →
    ∀ s ∈ S.val, s ∈ legalWords G e → turn s = p →
      ∀ a, s ++ [a] ∈ S.val → s ++ [a] ∈ legalWords G e

def transfer : Prop :=
  ∀ {M : Type u} (G : Game M) (e : M ↪ ℕ) (p : Player),
    HasWin (full (coded G e)) p ↔ HasWin G p

def reduction : Prop :=
  ∀ {M : Type u} [Countable M] (G : Game M) (Γ : Set (Set Baire)),
    (∀ A ∈ Γ, Determined (full A)) → (∀ e : M ↪ ℕ, coded G e ∈ Γ) → Determined G

def interchange : Prop :=
  ∀ {M : Type u} (G : Game M) (d : M),
    (∀ p, HasWin (dummy G d) (other p) ↔ HasWin G p) ∧
    (Determined (dummy G d) ↔ Determined G)

def realCodes : Prop :=
  ∀ {M : Type u} [Countable M], Nonempty (Run M ↪ Baire) ∧
    Nonempty ((Player × PlayTree M) ↪ Baire)
end Expected
end PC2D1.FND06.C06_01
