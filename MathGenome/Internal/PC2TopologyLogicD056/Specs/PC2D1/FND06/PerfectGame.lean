import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GameRules
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Analysis.SpecificLimits.Basic

namespace PC2D1.FND06.PerfectGame
open PC2D1.FND05.SequenceTrees (initial body Baire Cantor)
open GameRules Set TopologicalSpace
universe u
variable {X : Type u} [MetricSpace X] (B : ℕ → Set X)

noncomputable def mesh (n : ℕ) : ℝ := (1/2 : ℝ)^n

def digit (a : ℕ) := (Nat.unpair (a-1)).1

def pick (a b : ℕ) : Set X :=
  if a = 0 then ∅ else
    let p := Nat.unpair (Nat.unpair (a-1)).2
    B (if b = 0 then p.1 else p.2)

def current (s : List ℕ) : Set X :=
  match s.reverse with
  | b :: a :: _ => pick B a b
  | _ => univ

def Refines (U V : Set X) (n : ℕ) : Prop :=
  V.Nonempty ∧ closure V ⊆ U ∧
    ∀ x ∈ closure V, ∀ y ∈ closure V, dist x y ≤ mesh n

def Split (s : List ℕ) (a : ℕ) : Prop :=
  a ≠ 0 ∧ (∀ b, Refines (current B s) (pick B a b) (s.length / 2)) ∧
    Disjoint (closure (pick B a 0)) (closure (pick B a 1))

def Allowed (s : List ℕ) (a : ℕ) : Prop :=
  if s.length % 2 = 0 then Split B s a ∨ (a = 0 ∧ ¬ ∃ c, Split B s c)
  else a = 0 ∨ (a = 1 ∧ s.getLast? ≠ some 0)

def Legal (t : List ℕ) : Prop :=
  ∀ s a, List.IsPrefix (s ++ [a]) t → Allowed B s a

def Live (G : Game ℕ) : Set Baire :=
  {r | r ∈ body G.tree ∧ ∀ n, r (2*n) ≠ 0}

def selected (r : Baire) (n : ℕ) := pick B (r (2*n)) (r (2*n+1))

def witness (r : Baire) : Baire := fun n => digit (r (2*n))

def Reads (r : Baire) (p : X × Baire) : Prop :=
  (∀ n, p.1 ∈ selected B r n) ∧ p.2 = witness r

def Models (F : Set (X × Baire)) (G : Game ℕ) : Prop :=
  (∀ s, s ∈ G.tree.val ↔ Legal B s) ∧
  ∀ r, r ∈ G.payoff ↔ r ∈ Live G ∧ ∃ p ∈ F, Reads B r p

def stuck (S : FND05.SequenceTrees.Tree ℕ) (s : List ℕ) (d : ℕ) : Set X :=
  {x | s ∈ S.val ∧ s.length % 2 = 0 ∧ x ∈ current B s ∧
    ∀ a b, a ≠ 0 → digit a = d → s ++ [a,b] ∈ S.val → x ∉ pick B a b}

namespace Expected
def exists_game : Prop :=
  ∀ {X : Type u} [MetricSpace X] (B : ℕ → Set X) (F : Set (X × Baire)),
    ∃ G, Models B F G

variable [CompleteSpace X]
def reading : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] (B : ℕ → Set X),
    IsTopologicalBasis (range B) → ∀ {F : Set (X × Baire)} {G}, Models B F G →
    ∃ f : Live G → X × Baire, Continuous f ∧
      ∀ r : Live G, ∀ p, Reads B r.val p ↔ p = f r

def winI : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] (B : ℕ → Set X),
    IsTopologicalBasis (range B) → ∀ {F : Set (X × Baire)} {G}, Models B F G →
    ∀ {S}, Winning G .I S →
      ∃ f : Cantor → X, Topology.IsEmbedding f ∧ range f ⊆ Prod.fst '' F

def winII : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] (B : ℕ → Set X),
    IsTopologicalBasis (range B) → ∀ {F : Set (X × Baire)} {G}, Models B F G →
    ∀ {S}, Winning G .II S →
      (∀ s d, (stuck B S s d).Subsingleton) ∧
      Prod.fst '' F ⊆ ⋃ s, ⋃ d, stuck B S s d ∧ (Prod.fst '' F).Countable

def polish_game : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X],
    ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X› ∧
    @CompleteSpace X m.toUniformSpace ∧
    ∃ B : ℕ → Set X, IsTopologicalBasis (range B) ∧
      ∀ F : Set (X × Baire), ∃ G, @Models X m B F G
end Expected
end PC2D1.FND06.PerfectGame
