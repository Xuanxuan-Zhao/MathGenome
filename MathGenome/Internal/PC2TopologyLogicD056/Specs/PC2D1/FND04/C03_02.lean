import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.LeastGraph
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Graph

namespace PC2D1.FND04.C03_02
open Arithmetic HilbertSyntax PABase PACollect Graph Function

def args {α : Type} (n : Nat) (a : Nat → α) := fun i : Fin n => a (i.val+1)

def Represents (n : Nat) (p : (Fin n → Nat) → Nat → Prop) (g : F) : Prop :=
  Sigma1 g ∧ (∀ i ∈ g.fv, i ≤ n) ∧
  (∀ a, TrueInNat g a ↔ p (args n a) (a 0)) ∧
  ∀ a c, p (args n a) c → Derives (Q []) (LeastGraph.instanceAt g 0 a c)

def Decides (n : Nat) (p : (Fin n → Nat) → Prop) (r : F) : Prop :=
  Sigma1 r ∧ (∀ i ∈ r.fv, 0 < i ∧ i ≤ n) ∧
  (∀ a, TrueInNat r a ↔ p (args n a)) ∧
  ∀ a, (p (args n a) → Derives (Q []) (r.subst (numeral ∘ a))) ∧
    (¬ p (args n a) → Derives (Q []) (r.subst (numeral ∘ a)).neg)

def search {n k : Nat} (s : PRScheme (n+1+k)) (x : Fin n → Nat) (y : Nat) :=
  ∃ w : Fin k → Nat, s.eval (Fin.append (Fin.snoc x y) w) = 1

namespace Expected
def partialGraph : Prop := LeastGraph.Expected.represent

/-- Single-valuedness in all PA models suffices, even without totality. -/
def bridge : Prop :=
  ∀ (b : F) ws y, Delta0 b →
    (∀ (M : Type) [(lang []).Structure M] [Nonempty M], Hilbert.Models PA M →
      ∀ (a : Nat → M) c d, (exBlock ws b).toFOL.Realize (update a y c) →
        (exBlock ws b).toFOL.Realize (update a y d) → c = d) →
    valid (equivalent (LeastGraph.F b ws y) (exBlock ws b))

def primitive : Prop :=
  ∃ G : Family, Equations G ∧ Eliminates G ∧
    ∀ {n} (s : PRScheme n), Sigma1 (G s) ∧ valid (totalUnique G s) ∧
      ∃ g r : F, Represents n (fun x y => y = s.eval x) g ∧
        valid (equivalent g (G s)) ∧ Decides n (fun x => s.eval x = 1) r ∧
        valid (equivalent r ((G s).inst 0 (numeral 1)))

def certificates : Prop :=
  ∀ (n k : Nat) (s : PRScheme (n+1+k)),
    (∀ x y z, search (n := n) (k := k) s x y → search s x z → y = z) →
    ∃ g, Represents n (search (n := n) (k := k) s) g
end Expected
end PC2D1.FND04.C03_02
