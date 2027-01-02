import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Presented

namespace PC2D1.FND06.ProgramFamily
open FND05 Lightface SequenceTrees TreeNormalForm C05_01 FND04.PairData
universe u

/-- Both witness columns are chosen before any number challenge. -/
def U {m r} (z : Base) (e : ℕ) : Lightface.Relation m r :=
  fun a x => ∃ y W, accepts e (num a) (oracle z) (data x y) W

def family {m r} (z : Base) : Lightface.Relation (m+1) r :=
  fun a x => U z (a 0) (Fin.tail a) x

def sectionSet {X : Type u} [TopologicalSpace X] (z : Base) (D : Presented.Data X)
    (e : ℕ) : Set X :=
  {x | U (m := 0) (r := 1) z e Fin.elim0 (fun _ => Presented.canonical D x)}

namespace Expected

def universalFamily : Prop :=
  ∀ m r (z : Base),
    Sigma11 z (family (m := m) (r := r) z) ∧
    Pi11 (m := m+1) (r := r) z (fun a x => ¬ family z a x) ∧
    ∀ P : Lightface.Relation m r,
      (Sigma11 z P ↔ ∃ e, ∀ a x, P a x ↔ U z e a x) ∧
      (Pi11 z P ↔ ∃ e, ∀ a x, P a x ↔ ¬ U z e a x)

def presented : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (z : Base) (D : Presented.Data X) (A : Set X),
    (Presented.Sigma11 z D A ↔ ∃ e, A = sectionSet z D e) ∧
    (Presented.Pi11 z D A ↔ ∃ e, A = (sectionSet z D e)ᶜ)

def invariant : Prop :=
  ∀ {m r} (z : Base) (e d : ℕ) (a : Numbers m) (x : Reals r),
    (∀ y W i, let X := combined (oracle z) (data x y) W
              Oracle.phi e X (pairT (num a) i) = Oracle.phi d X (pairT (num a) i)) →
    (U z e a x ↔ U z d a x)

def specialization : Prop :=
  ∃ k : ℕ → ℕ → ℕ → ℕ, Primrec (fun p : ℕ × ℕ × ℕ => k p.1 p.2.1 p.2.2) ∧
    ∀ m e b, (∀ X (a : Numbers m) i,
      Oracle.phi (k m e b) X (pairT (num a) i) =
      Oracle.phi e X (pairT (num (m := m+1) (Fin.cons b a)) i)) ∧
      ∀ {r} (z : Base) (a : Numbers m) (x : Reals r),
        U z (k m e b) a x ↔ U z e (Fin.cons b a) x

end Expected
end PC2D1.FND06.ProgramFamily
