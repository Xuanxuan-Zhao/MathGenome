import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.BoxSystem
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D04_14

namespace PC2D1.FND04.Guarded
open Modal Formula
open BoxSystem (replaceAtom solve)

def guarded (p : Atom) : Formula → Prop
  | atom a => a ≠ p
  | bot | top | box _ => True
  | neg A => guarded p A
  | conj A B | disj A B | imp A B | iff A B => guarded p A ∧ guarded p B

def bound : Formula → Nat
  | atom a => a + 1
  | bot | top => 0
  | neg A | box A => bound A
  | conj A B | disj A B | imp A B | iff A B => max (bound A) (bound B)

def bodies : Formula → List Formula
  | atom _ | bot | top => []
  | box A => [A]
  | neg A => bodies A
  | conj A B | disj A B | imp A B | iff A B => bodies A ++ bodies B

/-- Equal outer boxes share the first index of their body. -/
def key (A B : Formula) : Atom := bound A + (bodies A).idxOf B

def skeleton (A : Formula) : Formula → Formula
  | atom a => atom a
  | bot => bot
  | top => top
  | neg C => neg (skeleton A C)
  | conj C D => conj (skeleton A C) (skeleton A D)
  | disj C D => disj (skeleton A C) (skeleton A D)
  | imp C D => imp (skeleton A C) (skeleton A D)
  | iff C D => iff (skeleton A C) (skeleton A D)
  | box B => atom (key A B)

def names (A : Formula) := List.range' (bound A) (bodies A).length

def equation (p : Atom) (A : Formula) (i : Atom) : Formula :=
  BoxSystem.subst (replaceAtom p (skeleton A A)) ((bodies A)[i - bound A]?.getD bot)

def compute (p : Atom) (A : Formula) : Formula :=
  BoxSystem.subst (solve (names A) (equation p A)) (skeleton A A)

def solution (p : Atom) (A H : Formula) : Prop :=
  TheoremProof GL (iff H (A.subst (replaceAtom p H)))

namespace Expected
def algorithmType := Atom → Formula → Formula
def algorithmValue : algorithmType := compute

def correct : Prop := ∀ (p : Atom) (A : Formula), guarded p A →
  (∀ a ∈ (compute p A).atoms, a ≠ p ∧ a ∈ A.atoms) ∧ solution p A (compute p A)

def unique : Prop := ∀ (p : Atom) (A : Formula), guarded p A →
  ∀ H K : Formula, p ∉ H.atoms → p ∉ K.atoms →
    solution p A H → solution p A K → TheoremProof GL (iff H K)

end Expected
end PC2D1.FND04.Guarded
