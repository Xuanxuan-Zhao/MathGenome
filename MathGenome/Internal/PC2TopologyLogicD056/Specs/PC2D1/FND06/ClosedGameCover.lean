import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Cover

namespace PC2D1.FND06.ClosedGameCover
open GameRules Cover
open PC2D1.FND05.SequenceTrees (body initial)
open PC2D1.FND05.SequenceTrees renaming Tree → PT
open scoped List
universe u
variable {M : Type u}

inductive Tag (M : Type u)
  | plain
  | offer (P : PT M)
  | exit (w : List M)
  | safe (Q : PT M)

abbrev Move (M : Type u) := M × Tag M
def plain (a : M) : Move M := (a, .plain)
def R (F : Set (ℕ → M)) (s : List M) := ∃ x ∈ F, initial x s.length = s

def Offer (G : Game M) (s : List M) (P : PT M) :=
  ∃ h : s ∈ G.tree.val, QuasistrategyAt G ⟨s,h⟩ .I P

/-- Full histories include the forced past. -/
inductive Reply (F : Set (ℕ → M)) (P : PT M) (t : List M) : Tag M → Prop
  | exit (w : List M) (even : w.length % 2 = 0) (mem : t ++ w ∈ P.val)
      (out : ¬ R F (t ++ w)) : Reply F P t (.exit w)
  | safe (Q : PT M) (root : t ∈ Q.val) (sub : Q.val ⊆ P.val)
      (past : ∀ s ∈ Q.val, s <+: t ∨ t <+: s)
      (pruned : Pruned Q) (inside : ∀ s ∈ Q.val, R F s)
      (keep : ∀ s ∈ Q.val, t <+: s → turn s = .I →
        ∀ a, s ++ [a] ∈ P.val → s ++ [a] ∈ Q.val) : Reply F P t (.safe Q)

def Follows (t v : List M) : Tag M → Prop
  | .exit w => v <+: w ∨ w <+: v
  | .safe Q => t ++ v ∈ Q.val
  | _ => False

inductive Legal (G : Game M) (F : Set (ℕ → M)) (k : ℕ) : List (Move M) → Prop
  | early (s : List M) (mem : s ∈ G.tree.val) (len : s.length ≤ 2*k) :
      Legal G F k (s.map plain)
  | offered (s : List M) (a : M) (P : PT M) (len : s.length = 2*k)
      (ok : Offer G (s ++ [a]) P) :
      Legal G F k (s.map plain ++ [(a,.offer P)])
  | later (s : List M) (a b : M) (P : PT M) (r : Tag M) (v : List M)
      (len : s.length = 2*k) (ok : Offer G (s ++ [a]) P)
      (reply : Reply F P (s ++ [a,b]) r)
      (mem : (s ++ [a,b]) ++ v ∈ G.tree.val)
      (play : Follows (s ++ [a,b]) v r) :
      Legal G F k (s.map plain ++ [(a,.offer P),(b,r)] ++ v.map plain)

def Safe : Tag M → Prop
  | .safe _ => True
  | _ => False

namespace Expected
def replies : Prop := ∀ {M : Type u} (G : Game M) (F : Set (ℕ → M))
    (s : List M) (P : PT M) (b : M), Offer G s P → turn s = .II →
    s ++ [b] ∈ G.tree.val → ∃ r, Reply F P (s ++ [b]) r

def construction : Prop := ∀ {M : Type u} [TopologicalSpace M] [DiscreteTopology M]
    (G : Game M) (F : Set (ℕ → M)) (k : ℕ), F ⊆ body G.tree →
    IsClosed ((Subtype.val : body G.tree → ℕ → M) ⁻¹' F) →
    ∃ (S : Game (Move M)) (π : Projection k S G),
      S.tree.val = {s | Legal G F k s} ∧
      (∀ s, (π.project s).val = s.val.map Prod.fst) ∧
      (∀ x ∈ body S.tree, (fun i => (x i).1) ∈ F ↔ Safe (x (2*k+1)).2) ∧
      (letI : TopologicalSpace (Move M) := ⊥
       IsClopen {x : body S.tree | (fun i => (x.val i).1) ∈ F})
end Expected
end PC2D1.FND06.ClosedGameCover
